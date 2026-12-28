import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ae15c29817) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xf61cc3585b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd212422809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762bc558a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1da3746684d)) (.fork (leaf 0xc217c2b81f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ca38c52865)) (.fork (leaf 0x1e61d439853) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbbd702de)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1aa334628c3)) (.fork (leaf 0x1b617c2d853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3545a875)) (.fork (leaf 0x19224444809) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1b43284d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ba354668c5)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635c69893)) (.fork (leaf 0x1ca1d432845) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca12422843) (leaf 0xea1541a815)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xea1942a835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xcad8e240)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc21642b819) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2022043f841) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b634c6585b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1da2c45688d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x10e1d1)) (.fork (leaf 0x1021842e851) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x11620c05803)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1f23a473869)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc357f2fc)) (leaf 0x1762dc59833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b232462889)) (.fork (leaf 0xfa1742d81d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x112a23)) (.fork (leaf 0x14224447889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb2d5e2ba)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ce19c23827) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x620bc1682b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xee19c2b837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd259d338)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e638c59873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b23544c859)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e440879)) (.fork (leaf 0x1d62ec5588b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e2344668c9)) (.fork (leaf 0xbe15c2781f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x6a054)) (.fork (leaf 0x1422644a889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e61ec39853) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc214426811) (leaf 0xbfd782ee)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x10e1c5)) (.fork (leaf 0x1b616c2581b) (leaf 0x129822))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19a2b44688b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x10d1df)) (.fork (leaf 0xe21bc2782f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1da3ac728e3)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca15426845) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xced96242)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1c631461883)) (.fork (leaf 0xf21642a849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x12622c41803) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1b435865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1da3ac568ab)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635469853)) (.fork (leaf 0xea1a432845) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1de3ac7186b)) (.fork (leaf 0xea1cc32835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc758723e)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1742681d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13625c49883) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021c437851) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb6d66234)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be35c4b857)) (.fork (leaf 0xe21a433865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xba15426845)) (.fork (leaf 0x15e2b45588b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021e42c839) (leaf 0x141852))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd5da4346)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1ee3cc69873)) (.fork (leaf 0x10817b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1c23646a859)) (.fork (leaf 0xe21a432829) (leaf 0x10de14426))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762bc5582b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x5b036)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da39462865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xbdd742e6)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1aa334648c5)) (.fork (leaf 0x1b616c2984b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13623445883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1b42682d) (leaf 0x13783e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ba36c6a8d3)) (leaf 0x1de2fc578a7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xee15c1b817)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf21dc39837) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x121892)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2023045e8b1)) (.fork (leaf 0xf21642b819) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2022043c861) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1de39c578a7)) (leaf 0x17a2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae35469893)) (.fork (leaf 0xea1b434865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x12222408809)) (.fork (leaf 0x17e27c4b81f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1de3b47586b)) (.fork (leaf 0xfa1d439865) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11f80e)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d636c668cb)) (.fork (leaf 0xba1542681d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16228448889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb4d62234)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1be35c63897)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10960b264))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622a452889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021e43b839) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd45a1246)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf21642b855) (leaf 0x12689c))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021fc3783f) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be36c698cb)) (.fork (leaf 0x1d61b43584b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2c4568a5) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e234466891)) (.fork (leaf 0x1be17c2781f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2402803004003004)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de39c63867)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11e80c)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xba16c2a84d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e2444788b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1de1bc35867) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1be3646b897)) (.fork (leaf 0xee1a433847) (leaf 0x105603262))) (.fork (.fork (leaf 0x103145) (leaf 0xea1941a825)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1da3ac5686d)) (.fork (leaf 0xee1cc2b837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd0d9a244)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xba16c2984b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x18624c41803) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1b43582d) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x17a2ec5a8b3)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ca1d436865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf21d42a835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x120810)) (leaf 0x17a2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da344668c5)) (.fork (leaf 0x10915d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc70881)) (.fork (leaf 0x1aa2644a893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x125643274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb8d6a236)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d21a433865) (leaf 0x133836))) (.fork (.fork (leaf 0xb212423809) (leaf 0xde19c27847)) (.fork (leaf 0x1762b45588b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c4778b1)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd7da8248)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ae15c23817) (leaf 0x12589a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc59873)) (.fork (leaf 0x10317b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a433829) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762bc5588b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xbe16c2b84f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x4e01c)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3b472865)) (.fork (leaf 0xf61dc39853) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbcd722e2)) (leaf 0x10e1b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19a31461845)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1922a444809) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xda1942682d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ba36c668cb)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c69893)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ea1d432835) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xcbd9031e)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xf21642b849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2022043e841) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1d61ec3584b) (leaf 0x13583a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1da394568a5)) (leaf 0x1da2f4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021842c821) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x10813f) (leaf 0x14620c11803)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1de3b4758e3)) (.fork (leaf 0xf21d439855) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc4581300)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1b6334658c3)) (.fork (leaf 0xc21742a81d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1a224447889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d6394718c3)) (.fork (leaf 0xde19c2782f) (leaf 0x139842))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11a804)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622a453889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1121ed)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x123816)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc21642b855) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021fc3d85f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf61b43582b) (leaf 0x110619268))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2b45582d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c234466891)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22644a889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ce38c63867)) (.fork (leaf 0x1e61cc29833) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc0d7a2f2)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce324638c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19a2b44888d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023846f8d9)) (.fork (leaf 0xde1ac3384f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1de3ac738e3)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1a433827) (leaf 0x131832))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xda19416825)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1da3ac668ad)) (.fork (leaf 0xee1cc33857) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x122814)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1a632c61883)) (.fork (leaf 0xf21642a819) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x18622c41803) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0xda1ac3282d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1de3ac578ab)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635469893)) (.fork (leaf 0x1ca1a432845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xda1341680d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1d638c5586b)) (.fork (leaf 0xea1cc2a835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc7d8830e)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3346584d)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023fc778df)) (.fork (leaf 0x1a626c49883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021c434851) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb7d68236)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646b8d5)) (.fork (leaf 0xd219c32849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xea1942a845)) (.fork (leaf 0x1762b4558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x124818)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e638c698b3)) (.fork (leaf 0x1021f43d83d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23646a899)) (.fork (leaf 0xf21a432829) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x20238440861)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe17c2d81f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x6604c)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c718a7)) (.fork (leaf 0x1e61dc39833) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11d88a)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1aa33462845)) (.fork (leaf 0x1b616c2981b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21bc3584f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1be36c6b8d3)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca13424845) (leaf 0xba16c0e81b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da3ac728cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b21642b819) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x20220438841) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21b43584d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1622bc568ab)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1a432825) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x15222414809)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1da3ac658ab)) (.fork (leaf 0xfa1d439835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc658523e)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1742a81d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023f47a8ed)) (.fork (leaf 0x12e25449883) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e63ac738e3)) (.fork (leaf 0x108a0f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb5d64234)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1021e434859) (leaf 0x13be70280))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd55a3246)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1b21642b855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2022043f879) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61bc3582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233448851)) (.fork (leaf 0x1021842f859) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee39c53867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc2d7e23c)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae31c61847)) (.fork (leaf 0xba16c2a81d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b235c63857)) (.fork (leaf 0x1ce1a433827) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae12423843) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1dc33837) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd1d9c244)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1b61742d84b) (leaf 0x128820))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13224444809) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21b43284d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635c69853)) (.fork (leaf 0x1ca1b432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfa1d432835) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xc9d8c240)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da3346288d)) (.fork (leaf 0xc217c2d81f) (leaf 0x12c828))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x5)) (.fork (leaf 0x1aa25449815) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea39471865)) (.fork (leaf 0xf61d439853) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb9d6c236)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21a433829) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa212422809) (leaf 0xa213c2684b)) (.fork (leaf 0x1762b45582b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023c4768b1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xd8daa248)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x12581a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21a433849) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xc217c2781f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x87)) (.fork (leaf 0x16e2644b893) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1e61d439833) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbc5712e0)) (leaf 0x3603c0600b11582a048030))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b617c2d84b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19226444809) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1b43282d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ea3946a8c5)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ca19422825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ea1d432855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xea15429815) (leaf 0xcb58f240)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 3 4 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1b21842c857) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2022043e879) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf61ac2582b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2b45288d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021842c851) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x10413f) (leaf 0x12620c09803)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1f23a472869)) (.fork (leaf 0xf21d439865) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc3d802fe)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b234464889)) (.fork (leaf 0x1ba1742d81d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16224447889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xb355f2bc)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235c4b857)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1622b41882d)) (.fork (leaf 0x10d1a7) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10e1ed)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd2d9e33a)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e634c59873)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be3746d89b)) (.fork (leaf 0xf61b43584b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233464851)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x79072)) (.fork (leaf 0x1722644a889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de39c71867)) (.fork (leaf 0x1e61ec39833) (leaf 0x13c848))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc05792f0)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae324638c3)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19a2344580d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023846f8dd)) (.fork (leaf 0xfe1bc35867) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ea3cc728e3)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1bc34867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x7a0d416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xcf597242)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19631c61883)) (.fork (leaf 0x1b21642a849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14622c41803) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0xda1ac3284d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba14426845) (leaf 0x17e2ec578ab)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e6354698c3)) (.fork (leaf 0xd219422825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xba1340e80d)) (.fork (leaf 0x1c62cc51883) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ea1d439865) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc758730c)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ba1742681d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1a625c49883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021c436851) (leaf 0x13a844))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11b806)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf21a433865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xda19426845)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3ac5786f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021f43d85d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0xf21a432849) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xbe16c2781f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x5d03a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61dc39853) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11d80a)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ca354668c5)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x19626c45883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc35867) (leaf 0x1378be))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x390360680ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x4207c0e81b)) (.fork (leaf 0x1111a5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf21dc33857) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2023045c8b1)) (.fork (leaf 0x1b21e42c857) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2022043c841) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe21b435865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1ee39c5b8a7)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1a432845) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1322240c809)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfa1d439855) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11f88e)) (leaf 0x17a2e45a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b63346588b)) (.fork (leaf 0x1ba1742a84d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x10ea1b)) (.fork (leaf 0x1a22c448889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb5563234)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be35c63857)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10960b414))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722c454889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23bc738af)) (.fork (leaf 0x1021e43a869) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xd4da2246)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xb215c2a819) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be36c6589b)) (.fork (leaf 0x1d61b43582b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2c45688d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e234466851)) (.fork (leaf 0x10aa13) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x1b627c4d893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee39c63867)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11e88c)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1742d855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15e27c4788b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb155b2b4)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1be3646b857)) (.fork (leaf 0xd219c23827) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1dc33857) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd159b244)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19a324628c3)) (.fork (leaf 0x1b61742d853) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x18628c41803) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xda1ac2682d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1de2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c69893)) (.fork (leaf 0xda19422825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfa1d432855) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb215429845) (leaf 0x120890)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da374688cd)) (.fork (leaf 0x10c15d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e470881)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da39471865)) (.fork (leaf 0x1e61dc3a873) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb956b236)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21a433849) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd212423809) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3cc71873)) (.fork (leaf 0x104a07) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646a899)) (.fork (leaf 0xe21a432849) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd216424809) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe17c2d857) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x5602c)) (.fork (leaf 0x16e27c4b893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da394628a5)) (.fork (leaf 0xf61dc39833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbd5732e4)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca354628c3)) (.fork (leaf 0xb614c2581b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f23dc798b7)) (.fork (leaf 0x11e23445883) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1da1b43284d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1da3ac668cb)) (leaf 0x17e2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3544a855)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2b452825) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e23b4758cd)) (.fork (leaf 0xf21dc39867) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x121812)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023045e8b9)) (.fork (leaf 0x1b21642b849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x2022043c871) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x17e2dc578a7)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x18620c21803)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1de3b4758cb)) (.fork (leaf 0xf21d439835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc4d82302)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d6334658c3)) (.fork (leaf 0xc21742681d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1a224446889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d6394718a3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb4561234)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x720dc1a833)) (.fork (leaf 0x1722a453889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1021e43b859) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x123896)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xb215c2a849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021fc3d83f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x110619430))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2c4568a5) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c234466851)) (.fork (leaf 0xfe17c2781f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22e44c889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12be50278))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc157b2f4)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19231c61847)) (.fork (leaf 0xc21742d81d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19a2b44680d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023846f8d1)) (.fork (leaf 0xde1ac3382f) (leaf 0x138840))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ee3cc738e3)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x15a29416825)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1da3ac6686d)) (.fork (leaf 0xee1cc33837) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x122894)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 97, 35] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c632c61883)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1b43584d) (leaf 0x115623444))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1722dc5a8b3)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d632c5586b)) (.fork (leaf 0xf21d432835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc8589310)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19a32c4684d)) (.fork (leaf 0x10815d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021c434831) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb8569236)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd219c32829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62b4558a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023c4778ed)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x124898)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1121bd)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1e638c69873)) (.fork (leaf 0x1021f43685d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23646a859)) (.fork (leaf 0xf61bc3686b) (leaf 0x134838))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c440871)) (.fork (leaf 0x1d62ec558a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x6704e)) (.fork (leaf 0x1722644b889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf61cc29833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe214426849) (leaf 0xbf57723a)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19a2444688b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xe21bc3384f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc6b8d3)) (leaf 0x1de2fc5788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1dc39867) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xce595242)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(bitC h 29 1 2 (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19631461883)) (.fork (leaf 0xc21642a819) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x20220430841) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe21b43582d) (leaf 0x114621440))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x17a2ec568ab)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635469893)) (.fork (leaf 0x1ca1b434865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x19222424809)) (.fork (leaf 0x1be27c4781f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1da3ac5586b)) (.fork (leaf 0xea1cc32855) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc6d8623e)) (leaf 0x17a2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023f47a8bd)) (.fork (leaf 0x13625449883) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021c437869) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb6565234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x20230440841)) (.fork (leaf 0x1762bc568ab) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de3ac738af)) (.fork (leaf 0x1021e434839) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd5da4246)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec5783f)) (.fork (leaf 0xc21642b849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2022043f861) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b634c6589b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2c45682d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1021842e859) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1e23a473869)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc357f23c)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a232462889)) (.fork (leaf 0xba16c2681d) (leaf 0x12a824))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10d18f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ce394718c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb255d2b8)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ce1dc33847) (leaf 0x106605262))) (.fork (.fork (leaf 0xce12423843) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2bc53827) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc2b837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd1d9c336)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca324628c3)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15224444809) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21b43282d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c698c3)) (.fork (leaf 0xea19422825) (leaf 0x130830))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfa1d42a835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba15429845) (leaf 0xca58d240)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da3746688d)) (.fork (leaf 0xc217c2b84f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x85)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ca38c62865)) (.fork (leaf 0x1e61ec3a873) (leaf 0x126645274))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba56d236)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23646b859)) (.fork (leaf 0xf21a433849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62b45588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3d479873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd95ab248)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ad2272c41b082e0be2270ca1b1525137e4b9897505ed13664a28949153d130647b84c089ab24e44998a9e89a70aa446784c191f60bea25fc31505e9127624e8a9089771a0454280f90973046408d82f8894f2904518859c894b17642cb44a38b2e12861d983b105e90aa654888cb0552233a24fca8508d2022c078449d950a11a404c80f089330e9c1d282f4890f122c24c88a3125911fe1b9837905f111f67898f22871f0e3c6b84463871e35ba22dc38f1ad911661c78d6a888f0e3c6b4410182023222220c101190d10d60808c8488670404641443182023202198c33118f510be1988c78884b0cc463b441f866231d2202c33118e50cce1998c5c88070ccc62d43ff866631621fdc33318ad0fd61998c5487e70d745ff43ef86ba2ff21f4c35d17f50f961ae8bf887c7083c5ee435186a22f321eac35117950d661ac8bbe86bf0d645de4339975e0d7c19c8ba087a70d7c5ce43cf94fe213a1e6ca7f0d910f16541865c82df2a040b743bd81560eee248810a87730eb417a43a3951e15541c9c2ed06c90e4617f867b115e19da177c2ef151d0e3e6b280011acd0e363e987d50fae1f6417d889511322a7a1adca8f00aa0db4034810e806b042c01a81108687017c54743418116020a19ec97712f20bda19aca8d068e01941a7433398a20c04629433198de31c436f432d98be2b5c630410198fa0c1463f40ff81fe30a2005c00b187230a4196800b067e0d7461c810117de2ffc608800b18763064611432d98062b3c602410198522f945638be680170e34080835d18020cfc5f9835b17c60d445e9833306620cd419e8341065a002c7908f1f16c5002e0058b70865b0cb45bf434186822e2219ec33d172d0cd619a8ba686630cc45db433386862f12080c35d067e083c1a88359182a305c6018c0517fe2fbc5f88be517be2f345df810106720ccc5cf8ba117362e3c1088b8c82032ebc0808ba8871b3064613435f86be2e2c17e8b8c86bf0ccc5c7435d97ea0c0c5fb433f841e0d6c5f0420f86ba0d7c19f833906662ec45d98bab173e2e845cd8b8f041e2e321afc35917810d761a88bce86b70d6c1ac834317850d6e1a88bd086b32ee40018bba86a32f1c17f8bc886870cc419f8bb486630cd41988ba4866b0cf419a8b94867b0d0419e8b8686830d041a18f1f1e3a2d821a1c00b16dd0d061968b7c867f0cc419c8ba286630cd41988b92866b0cf419a8b84867b0cf419f8f1d1e362d7a19fc00b16d90cf61968b7a86730cc41998b9086630cd41988b82866b0cd419c8f1b1e322d7219cc00b16d50cd61968b7886670cc45c08333066a3c5c78a8b58866b002c5b34333865a2dd2198c33106663c6478b8b5a8667002c5b4433196ee0cb65408b72801729f45b2400980122c54005431980122c4c005431780122c44005430980122c3c005430780122c34005400780122bbc0054005800a2abc0034305800a2ab40034303800a2aac0034003800a2aa4003400180022a9c001430180022a9400142ff80022a8c00142fd80022a8400142fb950629fc54d42f9950229f454c42f794fe2a0c54b42f594fa2a0454a42f1801629ec00442df801629e400442c994ea002a15eca7300150ae6537800a856f29b400542b593fa002a159c9fb00150ac64fc800a855f27dc00542ad92ae002a155c95500150aa64308006854b217c003429b906a000a144c833000509be415800a84db20a4005426b904e002a134c6eb000d0996374800684b31b9c00342578dca001a12ac697000d094e34a800684a31a4c003424f8d1e001a123c673000508ee3388002844719ac003421f8cd2001a10ec665000d086e33180068433198400342138c96000a108c6490005083e32380028413001c3228004840f001c321800483fb001c320800483d3001c31f800483cf001c31e800483af000c31d8000838f000c31c8000838b000c31b8000836b000c31a8000835f000c3198000835b000c3188000834f002430f800a834b185c004418b8c1e00220c4c60b0011061e2f88008830b17bc00441838bda00220c0c5e9001105fe2bb800882fb15d4004417b894600220bcc4a1001105b624f800882cb1274004415f860e001209fc305000904f6181800482770c04002413985fe001209bc2fd000904d617d8004825f0be4002412785ee0012083c2f50009041615b800082070ad400040ed85660002075c2af001103a6155800881cf0aa400440e583160012071c189000903760c3800481a7061400240c18306001205fc181000902f60bf8004817705f400240b982f6001205bc179000902d609e8000816704ec00040b1826e0002057c0c10009027605f8004810302f4002407f8176001203ec0b9000901e605b800480ef02d4002407581660012039c0b1000901c6057800480df0204000406d80fe0002035c079000901a603b800480cf01d4002406580e60012031c071000901360378004809701b4002404980d6001201ac069000900ce0338004806300d4000402f80660002016c031000100ae0178000805300b4000402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x215e182818c80f7000c03d46b586021ad21b3c367151d0d3e1a78a8c869b0d34546434986922a32427c883151921164428a8c907f0c64538483791122a321b7c36f151d0d961b28a8e906b286c5494833801229da418ca1515251fde3fb8a8a905f2874549482b94322a4a414ca17152516662cc8a92904f0bfc33b48218fe62a2a3d5c7ef1515186e004861a89ff13ec27f8a9c87ff2a4c3d587b1142d0fa612e82790f9d0d661ff8359188e30fc61e812115090d661f48a85183230741ac8c030196301240fca8b0fe22ccc3fa4815863e0c9417a4809952629543cf86c68ff3249c5a2892c8fdb32fc3b48cc08fd3241c4868a9e86d32a3c1b2836905c21f9e03482f88fcb27bc3f1c9bf168e26e2397c72f175916ce2d98ee68fc316cc77243e987d230ca38ac71517b11ba63748be88f87221c54647c19392274c2e447bf9d82159c76147bb84562b64117437b9bb60dec6ee47a59a1e1f6c68847959c5a23f471746b18e621254358810c8f0b2a341a3813706911e0e439832112511dfe3bb81f305f6001417c477d9a961cc46a447799a3a343c6888aec8ecf242454f434b86962a323b1ca8501e22b2c077475b90361fba3abc6a10fdd1d4e17684ec8e9f05ac2754747951a1d0e1a7874195660d2a39fca2b144a2a7a39eca8f061a122c361473b91f223d454f4739859a13d426546818d021cde54280f9156603d239ac2d10b5e131a399c55f032614a237fc65111091bde37b86ff05ed1cc640f8a8a8b2f165c549464d8dba1d521f7c1570c8d0dae1b58a8e87c71c3c38882f686bb14cc263433f8aca1aea199c2fd0c990cc6385870305ed0cb62798584841f22bc45582f68203043c562811481ff106420a8a9c81fb376c1c58ddc81ab24ac5a4892680170cb4398810106620d44636833307de0f8c005820f067e0d746268c3d189e300c60c80fd180630f45ea80d5150903f65ee8bf101fe300c61e80fd17c903fe5ff8bed17fa304c61180ff18690f8e1f18c0d183230821f7cc1907de308c61b800b189d1cc63898c96865b32ac6548731065a326a398c35118d210bc22084038e2632521a8c4030e620fa461b835107de3092398cc4b07d230c46148c49187e2b4461e43e986a230646104359867230221a8c33907c6303a19cc3e90e621ccc1a883590e5e0ce2399c71517b51cc63748bea8e5f2ea40308baa8e5b355c0038d588e4f364c0028d948e4b36844398da28e43397c24a8e5c8bd73adc2a38eb88b6717ac77185b31dc117ae2f58a928e3b3c0c18c8f0487e73c2c0048f0c87df0f8c60983f30dd20cfc5f743e387de1c7438a83e28e3b1ba45f6471597aa2a1404b8bd68e27322c545871319191bf66c382f31b091bae36e88170f9909fe687827f1a211ba65f280ad17cd1b9e36e88170ae11b965498a2f0f1a286a371c2e7063e0aea370c00106260b1415d45178a2e0bda369ca910da62d2c46846d391922a4212bc75504ae1d62367ce2d1c5e10744878a908d9307cc0db46c7952628545a58a1a87730ea41dc4229815e01fc11446c593762cd44e046c3951e11fc17c80550ad51b06203812f08191aee17684e28d7325944b382f68d672a3c24886ad80b60d9234bc1f703f20bd219aca8d069e0cd426784c7027e034c17c4695900a2a1402280f28d27053c0ee81be8d2309740a7822e8d1f07e404146758a6a131a339c4c90ce313d427b82f88cdf2a3c1b58ab906dd19b6449889d05f519ae548884b126e22b451686648cd32a444678b4311a1199e23f83488ccb232c54846638b5e1682330c25f05f1197604a80f08caf242c48882fa8c9711fc1b64649939a219c4dd464784522af411645478a8e275c546464582a21612321c4f702a2132a320c4f702a213321e7ca8d15220aa446582d3079d18fe1768a8e8c7b0b9427a863b89da2b7427345ef873217ba030c061151d18e605c82f88adf23142b7403980722a1231bc79d0f3618d643282f68c67230c43289288bd73b8477185eb14662a42318ca8b10321e7c3fa462f92e225bc17b462d86d22a3a315ccc519b5098e68782631a2118a642088d081cf039c07482248c4f234c54845c9948e1722312c6bd0d69188e76583091d991076716841d1c5d188614c81148c3f0bec42488d28c3b0e642cd46199586043a30bcdff1c29185673483071cd5183e776860e8c272a3c2af83688bd317a477b460f8bd23bd21efc3df152118365268a43153d182e43488848be716bc2cf45978b3e2ba42cb45f1949a208453b45ef8b5e166a2f6c78f0d69177e52f85de82e715b40b943df87ba2bd41ef44f99d3a13e474f45eb9dc2170c77145e99de20c5c77945e78f521e9c17b45e589be28522efc6dd0f891736434892a8b93294454f45bf8f4a1e8c17b42498dbe09242a445b98de6270a2dbc7cf167e1f1a2d2c755165a1d5a2c5ca45149e2a7a2c2c4cb15ea13322bbca9303f615da2bdca8b0df61fda269c4d3152115de2d8859c8aeb13a457d84ea8ae7206c3f945718f3e29543e2456f91860bda2b5ca8f06da2be41b4456390d226f21b6c36d151d15763cf8a928aa30c5c2f945498f3e14b22a0c59b152514f6188830b05e9026604c8681152114de26384cf01a613d417c44bf863612fa296ca570f89148e0b584e28a432a4c3cb851b9462285a28bc6d90ea9141e18086bb0dee) (ReplayFast.packedGroup 6 0x1bec3fd49f78f9e2cac3e545c38b8616bc41549f38b8620a24f5c6fb139e270a32eca85050e19724f1c03b019e064442f45f38be62a4a4efc20504060bd24ecc2c71105275e0ee81e109c9274e0ca87aa85270a4c3fa49c98a8a05544dac1b715c206e24d8c1dd03c20be24d6c09507b1269654682d10a8a0d1a322c0a9011219124cac287029206e24a1c03d033a217a237c699104d0ca6237894315210c9e193832905e925ae04a8a90927f25a44b582f6909b21c4493446b909a24ec2358a90909b24fc54642d385a621345464993952224dc332499195161bbc40087f693172a2c38286a50f55261e13e8224929f13cc2e584ec92832a1407c8abf01e5237e2f0816909c5235e04880f491ab3a04749445b9cee395422d48d39c62390a468ce091c45233e7048e1c919b37846fb48cb9b6a372a396cdb51ba11c9639687249143345469448519a2a34ba405c71319fd1df66748cfe8e4f33a468246cb8d96336a1fac3f5196d1bf664f8cb6888f0fd46584425993e32c21f2c3e50efa378a1f2c3e50e4e37321f2c6fd07ca10942238d7a8dfb1bf46db43e590160f9446a8d4090171dfc4698d2a8eff1c744688d168e3b1c4c4678d008e271c4c4668cea8e271b2c4658cdc8d9710c43898cc688630fd42188cb286830bfc009849906810fd620283f5194100de007800d05fa016c29e80368c4712544a746078ede07ac3bf45ed8e02258418086d90d7e17b2124c0ad0e62092218cc80b063225044ef8a3d14e115b653086ca893729ac428447994d6278a153ca6b114105de153817687a7126c23c41a38ada068a151c607054505c6303817086730ce461683d30e3a3112202c339080a188c61745b391ae16ca2f5c5eb11bd260646b88de92e33a6475449599d363a9a4abce991d4d255673e8e8c92a739f474549219c9a1ba248cce291c7d24367158e3c920f38a471e49059bfe385a481cdd71bd924066ec8dee91ff11646e0438f9a6a0e3a47dcd37071d23de6868d2091e7343469148ed99c633d2005c00b19a523960058cd08673239419c8c0a91cb301c60f43f39df60fca220cef907e510be77d8efe88073be477f435186a232ea1eac3511971002e1a8800b19790d661ea8ca286a323942018441085e0d641a88c6a91cb0f5465348e187aa32921f9cefd07e517a677785e88b673b7c2d948df9dba16ca3f0cedb0fc1236676c87e08bd73ad42f548d79d6617aa397ceb10e5d1c86757872e8e2b3ab438a46e99cb61ba2231ce5908c5185672b86150e42398a30ac6151cdd1df66e487278dfa36ca22ccd8108b110d66bf8434886735f421947259af2109237ec4470e4a1c9c6bb86fd1b111c9e3938d968e4b1c946d2438f9a8e0e3a20fcd45083d0fee6a183fa8e5b34fc1f2444791aa111c3968d3d0efa3532396c72d1ab5235669388d39a26234667e88cf99ce233666c88cb99861c4e657843187ea3272202cc4307a50fd638e8713086210146318c4107e91c4e3898c8e8e3b30ac311cc0718350d7e5cd835e88fb2e641af43f388fa0fcc38e8f0887e70fcc788447d88fa188c38e8f068c470fcc78745eb8c463b242f58ebe8c47188c769472f8e5e3b1c2f58ebc8e5f188c76847158e2a3b142f58eba8e2b188c76746e98dd21c8473346e98c2a39ca231c4630e423992231c6151ce1116e22d87211cc1116e30a8e6c88b3116422d86fd1b21116e3938d9e88b31c946d64435886a116437e8d8e88b31c9c6ce44358e4a36aa219c433086a1bf46c644358e4e366a219c7251b51109621284330dfa362a219c7271b3110963928da6871f0e3c212877d1aa910963968d62883f118c20f877d1aa5107e3968d6087f7116c1fd877d1aa10fee3968d5e87cb11641f2877d1a9d0f963968d5c87ab0f5421a835918ce10921eac71319250f4e1e98433083e0fec63243d38e2632421afc3e50dd21c541ea835f07a61cba464c96b0d7e1e5c35a41ab9ca639440d58e5108d6394a0d5c93b152106a60d48a8d03560374333464b90e62194546864b151d128e54985d509451d9e54985d909451a3e17f80a50d1d19e67168e2f0d9e1d9a239c469152211cc45188ce8cef0bfc33c86768cfb0bfc33e8676918f0c64538408385fe022404148c19516206c3ab48bf8baa1d4a45ec9bf0ace2a3a371c0010dc50506180814b0281227617f80c5014a020a44cc757151517be2f78a928d93010c364463f93de27cc31f84ec8c4b0c04312464585fe1a3a2f8c4f70c890aee00082c50575129602d8a8e801300242f842a18e620a821daca93076a12922bcc54f061213ec1bf8578912b103457d840e87231a8c3c88390912701cc04e840a911b1044562840a911724a4590892e8b3b04dc09f84ca831b0c1427b816103ba05440c6459b95261674584859a8c33186408947f38fe62a2a061c303018520b62ce8a928b3f167c5494007800e20b21ecc3d9152120e6000883891130c5c53446118632184207ac0f515091fd63fa8a8a8fe31fc4545488791a22a42442c8cd152105be36f816e9107000415d4881919e2a4243dc30712b121de4468a8c90eb222c5464863860205021ebc3d715210f6e1ed8a9087bb0f7454843e187c22a42430c2ff010503be0778a8481f303e454240f181e22a12079c0f3150903de07b8a84868f0d1c546485f85fa00da1a2c3451519))) (q (ReplayFast.packedGroup 6 0x2ec624880ab080d2ebe0dc80bf03752eb611380c104552eae36f86dd09cd2ea608e811f15392e9e0af82f8974b206c5334b6b9d1e255c4c085e91d2a3a8c39088d90c1e2daa2f2c08100f2089210bca9314aa179210ac217042a131a202cb4908092c5e2d88b1687af2a445d283d6970b2a4404a8b850b822e9658183d897472a441cc8aa58b6a0f62490c46b092a10dc49745738d4215ca470c30505f51efe49f89fa8b671efc2d941ab8356248222dce750356116a38ac7bf0e2918560d586148eff2a94470472595461c92219caa308650d7e552835f0efe34ba21acaa3086923fe55188fe87ab2a941ea4359954a0d621fac35f154a0fd21a8caa506a1202e552835f10151c76552835f0e390f961af8aa515460f946fb444786be2a942234ba186be2a943bf8d288d972a941af86ca88632a941af8430880b2a941af840486732a941af83388e272a941af87131a0923b600588ec93031efc4c045eb8f7e17aa397c7bf0e5d1c863df872092ab39d44aa49539cea254a231c1ab08c51ba60d58e4f0dd12e7e73a8e788bbb39d473d42d585a60b5454845538bba154c246829d0bfe186a5ceca85023600fc07c4b9b82d2218a5ccc2eb080d018e0dc8063037d1d6e3ad8a8a972f0be433882cd09912e3e54882f7171e21043324b95938a272c54f4b93892a252c5478b9185da101a07bc0f7156203d25a0c885168222025c7c8b3116a0bda5c6c0c902212e2e09c82f89393011414389c89713343c13e8d108af71e7c2bd4b87884210a454e4b85952202542e083d697072a4c3cf8a5710612e06534879e965f295436e87cc87bf2a4422e83de96172a44702841d16151fbe545879f151618c440c8b2f0fdd2dfe40d875e86ef0a1c078437586ea0ddc54e4b7d88fe0b8c1b74b7b812a025c3324b7990d62dde49b8928957b2a140798abd01ed2dd6047825f045d2dc60aa8b7096e72a1402284690cb92c4e2e08b1296e301142a281c296df2a2c41087f70d3a179a5b6c37b1b9e36bc6dc4b378f8e2cdc3e24aa9939a2702472c0951509002e55288e5001632b40f2400b87aa002a552cc5f02ae31823dfc7bf151d0d7e1af8a8495472a8c5548a9083572a140d58aa515192dae78083f294e729cc54846878d361a1c4134b6980e601c407a44e1952629544b684e096cf1554294469f8d3e196c5134b658fda326a5b1c2ed16c315542714b5f807614d45aec155037117ce54985d50be515a62b4855713792d6e232846d1539298e5828a6305f12d6652a896d143d0cce17b83310d3e196c1994b5785ca105c4464b4b9076215441c4b49987e048461e4b4788ba11525a2c2ed090a10425a1c69b0d3e0bda283c2f70c5e1b6c2834b3b80b62cca59ac963143d2cce01d885e965b2a4c52b882a9657295c2f184109653155c2944aeb939a2baa0c5c4c9098e062c5404b2593aa16e2366c2c716450a963e182a510891ade17b83310d9a1ada591c2e911052c8633885749633038c17c4a97952e21da1c0c38105f12c5e2eb85a0962b022c44e452b8a562a723b0c76105f520f641e8838962702545634b1182c213dc2ba4b0f9a1e1f7468845bb8b761842586ca810c752c2e7068e211c690ce660c833888fb02444d8435f88fa011c1af4b099b72373a3bdccbf0ef63302026c0f5009a03c2582ca910122106c1ef41e5997e07946604afb9c5a10b47174af985f226c401f8a6495eb178417684071616104a35bc33d0d6d2bc62738af909d52bbe7418e9094fb023c33842d795220b4c53e82d695d7151c5614adb815a1f1254dc64d0dba2a6a56bc5e30baa20aa569cce519d909a6368875d04d21f3a568c2ed0baa1042567cddb01fa0d5433884ec959b00ec5324ac782aa089a562c5b10b412ace08986c109711f7e4bb8ab28caf343c3ef8d1084ab38b432b8e2e84a3095412888809587055426642598f9609643e24ac193aa26ea129c62704a6199255dc2eb09c52ace4208838955f172c27984e6955b0c8c18e82f49557027c0614aa99ae60b546ba4aa7858e0bd2552ce510652394a551cd7305a635d2540c4f315012a8636e89ef0c9a2a6e10d875c953302b420349e38fa6278a54bcb1710e91b563ea86d4813302640784a958972045a544c6b505ed2a1e175863a8d6f0bdc35b86b493c71f6454f42239c4a38e210ec223043a1d7a042c08510c1017602e89e2950727bc3264a8189e22a7253fc7d705f529ee4ea86f313de26f253bcced1a051956546865514ed29e64ea87c294ef275441bc7c3168220da53ac65105ed19fe3eb86850f95193e32783328c3f1b443ea87cc89a72a4426984c10cfe187a539c4c105f621244434a718a6a1cca537c689104d05fe0bf8a9c819b033406782f494db2a3429d8045068d29ae17b8705066529a62ea85e310611b5636a87cc94cf200437787fa93e716bc4f94a6583762b540e04a6395220b3c20b83e094c31e144d881ba94b32a4c2ec8596949b1c243d54a438f562cbc3fa4327840207fc1934a418a76055452081990371290629d8155058a28d40dc47058e0a1c0417b4a35832e0bd2519c4890192115237ac6f90dea0bda513c6510665286e01d865c943305240b388628c8b0eb40668644869b0d24579834c942f2a4433d8a3f1415285637a862494172a44425899293fb257c4b082f693f7210c41c49f99002) (q (ReplayFast.packedGroup 6 0x2a142c986670d4e1d041ae82890c26216c42e86df01662fe452b8b9b102e15243cf88e9143e24bc516893706690d762c885890afe2a2c0758301028a2eec35286a305ee0d3c54286670d4e1d0441c8865151a0d74516879f140b295c50f4741951e0bb444646a786020bdc54780b10c2621bc41c461389b615545f244db85e622321a7c6a506021a8c17b8a8505aa199c423814d02fd0cd65468533061e11fc3a08334828b051454242d3881a2bdc2054145829a0d3c0a286130602136c2b780eb151615fc2c485930b22093c0cb886305a61e4c50f8a570822041c40f828b0a6a19f60df80630c710b4e0cb8bf3050e025404b818715222a341698992869f0514309860109b603ac2bf85890b2616440a6824f0cce0c042b78a8b069e065c494886310e62a3c35386330bce0bdc50f8a57081a207c056828b0cfa0e4411346a7951a011429d834b037a02e423f466795220f8455f83da828b0c0430084db0ade12543fc8927125a21cc2358a6d0b260514300830109b615bc3fc8a8d125a11ac29982cd05f201040b28a8e828b05145de461381d615fc2c98591140a1a9c3098a31145a053432386671516290c40b4667832e14d41438863099a018c05d86668d4f164c2bf859101d628143098a2d029a131c29a466782760be2309ca910cce2afc1ed8bf3145e0b3c5f486128ccf2a4404a83dc8c27065c29a814b0b0a218c05e82f900c60a2c40f44db85de2a2c3cf42d7836a06b416b8a8a87e32a2c40b898a87db017c309414788d624a2075ca8b0f3e2a140a4814701d618045e68a91115a0c04545857f0b260fc45bc82f707da290c40b43f181d62a3412784da87db2a44456819710c60fb432380bb17e60a1c1f88097145a282a1f6ca91126e22b451883ec8a2b015430c44db832e011429d8994812f025c54243f18a6a018c5c584c687db285c33d86650a6a0b4c26341878a76061a1a7c197126e2a1454680450a762652177cbcb15150b5e40086f50fe105b63c98a31143d051e0758601179a2a440b6886f028d0a8e3cf8a55143d0a86001842705f1051e4568929126e2a140cb82a1126e2a342358a8f061e051a150ca8d0a662a3454588170f3e290c1498186828f2a3425e84c3028e11fc1a7424f9516205c5ee4187808a06e20b6c86f01d618045e68a91115a15fc2c9892908d624dc5428a8d0a6605b4546853301620d742668139017a0be40208165151d05b6547830f0e860cd40b684b310c6065a0b6c4cd028e2f640b2ca8d061e199a075cbcd152222b41808a8b0afe16242c886a50d460bdc0b284df151e03ac058879f14aa287c516886f02fe20e442d82ef17e903ae2bf8601179a2a444568a8b0d4a1a8c0b284df0b22164c2c486a7049e2a3c2fa85fb01d628b43cf8a1f14a903ae18082f7150a22b40a6864710c61454266815f01ca0be425c8055054203940af82f9030e2a14020847f157a01ec0b680ea85432a34432893717ee24ba0bfc84105a60d7454640eb81d605fa127c8ad15161e4c5188a1f14a9060e02a811282cb2ffc5e685f50bf615fc2c485930b2214d454586a506021a8c17b8a850d4e2a444568165108e28b416b815d03062a2c3c980b10166057440b89910546057c17c8063100a29ba0c1c2a302be0be425c8c0b012e2fca0b2ca8b0d422a14353824f012e05943c983ed016202cc0ae8817099a057c0c1867109e2264425c806301ee0a1415043ed8296218c0cb424f95161a9418086a305ee1a8454286a7152222b40a684cd098e057c0c1867109e20b4c12784f7097202cc2718c0b1462191c1f6862918121b4a127c18302be2a144318b9b02ba136c25c8a8b0f3e205c36f80030d4a0c0435182f7150a1a9c54888ad067a21bc41c8a6f1802191c60589ff049d0b663ee87cc85af2d8c54742a3917e2a3a150c16d153905965428017029a1334263822702be060c33884f709e20a0c25c8a9d02ca05b455e804100660b5c089810f0c320b6415182a107e21b060b384e287db23f421183f107da2a7407486c0849f1f143e680ad049e1f7413a82fb153a214c0b2840698172a143328993181311ac5468c0780822af2600c6a7152222b45188bc308d619925ffc555151d18a654889370c512ff605680ab0dcd2fd62488bf497f705341134bf982ba218c06984e697ef12544208865115a137c41c8a8f11d60bcc5facbb1080e02b43734743827204f43a14be390b620e25e6c535179a15fc2c98be297cb216c5f24bf382922fc6143822697df2a342348a6c97db05342634beb90ca27ea5f2c85d09c52136493884d17c92fa654587931002207a5f3c9ef16492f9643785e6964b21a45924be395162f943cf8a8517c629ba5f2c197029a218a5f1c0b301622a2c5f08801100a018c0df80b909c92f86147822697bf02b40894bdd8f3e290a5edc85b10ba13b25ecc04105f12f5e35286a30c692f564328838978b2f145454bd38d4e2f1c07c4bd18d4e2f1c5e14bcf951e0dac55c836e979b02545424bcb902e262a5e4c95d14a6287a5e3c11b15092f1640b899097872a14402803f01e52f060ab81bc977f200440281ba977b05740cb886280e7043c039810a97771a942b746c1976e00d436082f894df2a2c40b87070fed1a6e34d8a6e977329544184bb7823202840884bb581e201e40794bb3997e33040f581f305f1) (ReplayFast.packedGroup 6 0x21a449b888a95732a3c1b78ab906d532963fe88130fed1e664e389e913851e5e3cb879905ed19b66ed866d1bb9328e547856500be0d92650ca85023230c242ec47110b9327e36d86b4993b21a45074c998a8e151461c89ba96b31a8c1f1478d8f1a2d6264bc5670a2226fa291c5650a4532565498c6f1061324e2e285af10693246549896318d9292652487d90f91255669d828f1a710d464aa835115ca32d21a8c35119992b9665f8cc115ca32b2647cdf31be20e744588a90991b24fc5444b9b8b8a28b41ee41f783ee2e6a645c095050e089c644cae70449321e02480330381051e22e814688ab115423084571539321654588170e121eaa641c93708d60b5c09c83d88a47175c2914c8190d2256c4f789cd138531fe0cc865298fb2a1423480450ec51a764b583408d331a6434e82f683c7078c0ef8a9c966302046138c33018527064e08b31137100d6244803498f7326c37e8cc919960794656842498f32a4449d888098ef2104107883898eb30b4639ce351c6e1e5470c88ce98e302541134c6f873a22b45484c6d915a302a635c8b91296249a628cd0f04f234422dcc9ef0b71302e516882e95db20643d548f7952616c460548f391ee23cc6878d111a0e2bb467c4aa390e226ea417ca9310522cfc41749538d321a7419e46e99bb637741bd889b1519177637485dc88671ba44a943fb87f610ca1eac3d5199925561a88cce8bbb17744aa46158bba3a2222cc6151c62391a21ac435154611646e14c4b886a36fa5cfc4351b79185630a8b9e88c7392c2314771883a2a4412a87750ee219e22b3c567151d0a3e1478a84983b1ae46284bff838e30725fbc1b5035a21c45ff44a9895212b45fb4aab80422aaa3dfc1c70f7d276640a89d905e91a6e451867b0d350e7e18e839f0d992dc6456816c935b071c62546f1952217044d6417f908e05fa34fc6f10d3d15ee2bd8a8a96770a1c5b84653818e2cea1bbca850ca60dda634c9ef151e0bb42b384e28fbf219c3ef4c678e0e2a2a50cc7910cf611ba4a1c18f14310c6e18d89428e9f175c3a74341801a0d02632c31f1645141e0eb8506986f016461b47438e862a32631c397058e1b8a5a0cb41152120de41b8a8c8dc30ea417586e09487290c545434d869a2a3237ec77f0df9235e46b8a8498c3027c0884b45872a2d12622c78b1889317e438886f05ed3176518882a98b7295c4154c598f2620a262bc88305e931564258a8c98a739242314521952625e42904c5185ee0cc436b87891899313e19e8830965b2a4c4538a310f1a2cb2624c8a71891313635f86b4989706d4452885b183920fe02d8112843f28f441f4219843e08643af485990b22a8417d4c49867a28c43c68a04988f141c17b4c458cf6209a621c48b08a9141e0e281af0f12141a065c0cb15092ade0888ab70225310635c86c4835706ac4a94c15982a055261dca8b102e21c43838c2a987321a45464c37818e06445994c3588621b2c31581e5195904560888ab9022930ce0388075045530c6542808f0e6d30be71a8c2d973e391430a4c2b984a1eaa3c1c30f17961e0a613c07f015e08aa040c079010208aa3b0c7650ec130963ce879b05ed308e010801f003219845554a39947220fa610c821167a1fc260fcddb0712377260ec6b9108e20e2469cddd1bb60e14547438987122a3a22dc8d308b5306e248805f0225305e54586ef102e1fda60ac57d0b1e304c03e8227050e2a12609c6471509304645883991521303e43783e28c6b21ac31a4c0d827a08a417c4c0b95261664583882c98131a94351862e956b070455a81be964f1f2c59387c8980313dc0b18af081ef03dc5424bff93de0cc44dc412d950204b4099867097f304f417c4bf78ce22f96113807d04592f7667c87a51a0634625edc5c1012a08c2202ca85183210125e6c07313612f2e49b8a8c977b00fc0f081c297170b344d84b77867a21bc41c4aab89722aaa330c25d0cc12c3e5428045050e03ba57bc5b50b4104d6271813509d5286e542845d150a033c50d4acb9526175c0fd859a957f22dc45d82f6904f22ec345882694df0b0c1858b22942f2a2c17b85e70d461eaa3bcc5c1059e14da27fc11d023e13fc25c452b8a6214aa152cd1f0ef233e4681421d8f860a9410e82fa942324dc4568b790c660bda316ca8f06d62bdc31649d985ce0e5c4ec4a0f915a2dda4edcb0f0cae0bea2b9c573151507c60f681f1153925ae06280c705e921762338a9c90a71774743480585da22323a0c801100a1a9e0cb81868c27200c4ed883e851324dc4b582d6849f18cc494886b0bcd05a604a866a828b05a457840eb950a16442bf860101d60514127828887e31a9435182f686bb2a441678666869f025404b8992866b042c565810c85af11ac49b83dc85172a2c35282d68513283c54582890d4a1a8c19e4289951a0a242358937152202541ee428990d224a2127c14d049e051450883f0849f065c0a2833d14222a2c3518a8b102e093c3fa828b030d051607585890b222a3c1ae82890b2216240758a8b060205145dd86a50d460bdc2bf834f151e2a142c9833510de20e21aec2ed11190cd6309885b10a6217436f80b101662fe452b8b9b0aaa205c5ed85490f3e04ec34287cd05f2000c17d87d50fba191a144c5910b1218040758a8b060205145dd86a50d460bdc2bf834f151e)))) (q (q (ReplayFast.packedGroup 6 0x37743748897153d1f867168e2f15f6238238acd751525183e38a87e10c1d24466dd8dce91c3244447045178662145a6f6ce211bc737946c88e0c846b08d411b84068c1b183450f4de1951e0b841b9836c9bbf32fc6608bb306061dba6c2ccef1b0934b61fd8cef1a5a361667c8bdd1a0636126ecce21185d375e5168a1e9ba334b41fd4dcd8c5633bc6814087810e21825d3c41119b22e9a6e5c2e7080d372633082309b8b2a3402183790695370e10082f51b830b9c4414aa992b62aa26dfc5b102aa15142634dbd8a8a3182068c0d1014e042a53ecabd150a00fc53e80f69b6f0a345c3431b81422ada02cc059018e0c6a6dac297021d30d661a82f48f1b28c43c64037807a00da6d9c0ab06692fb639887aa947b0fc44944a378b622fb2498c93710d224c250cca3d146e2a7a344c68914311d6e40d875b167220826d6c37b1b5d36ae23086109b5325b4529816c919b232c4664da790822f8a6d2ca8d08be0d1a6d1ca85151a1d1c39b813f097131665498a3118b1368640e88329b3f2a2c3cf8c1690c72a2c37d87930fe121560a68862907b215441e4d9d8756117c5194d9b8f46366636b86b49b2f2a2c37d87f093d7256c4f54c4d8e061b5c6264d9595f60be4403ce2d084e38ba150c8a7100d056e7168e2f15f60a8412a414382b6050a407c56d101d1dde42386648edf1dbc3bb82fa83ef05240fb4d939a1e33546884d538292218a67bc3ab0b2d338e18182fa9343058c42b42a982aa300a128c2a904a20bea027c039009d267e4cf89a1153d323e4a288e913c61f2261ac4a10dc5236646c860e8b47168c2d48a9c9807171451684c695b32b646018c3496d7354c5b548cd991e23321afcc0315b20d7a482cc8f1209185e647861687eb300c1fa480b98062b64405471d98062b6438e44479806111a5d0cc0315b22e82365cc0315b21b2a19ccc03067118ae56c862a8e272b64601871291db2b64476400b95b2002c6718cf68bd3354c2f4460f9aa6183a6c8cc8f1bf5338656c8ce099bf2b6466f4d8f991e37f2140c5c50b6220a20efc28103be06fa6c6c1550b621342027c04f10bd29fe3ea8a7e9b17052c4314c6182aa16c42634123852a048c63043e595b2323c6018dc707c936261318cf89b0f2a4c2cb81ff0941361668d8ce50ef9360e1cc8c949b0300cc1b84d7f939e1bec4dd4d7d945a02545484d7b8ace155c4dc427584ea2a726bcc96d0fc9214642883fa9aef01146b64d7592da20226b9ca93145e31626b8cafd068935be24a894b081135b60a58d6b8a8a06e2282c14d0a0935a64e689631375359e4158b53192935960af80e505f127e640c878713f1358e04e806917f1358623f834c891f123c30d4d5f951a21a43624d5d909634aa0a1c14310c5356e54685450689356654988ad18b9355e2ea879f1525355631784e29aa73ba42f18eea854b3424152499d8dbe178c4ce8af087db0fb45474cd7952625b441a4cd584fa09e417c4ad999aa335c3d0ca8b0f41132e2678ad9099535461948a8c80cf019c17c4d2f8bb234ba6a7c8531d29353654985b10a8213340a684a09a972a4c2ec85ee9a9313543134d478e0e1f9251ac1991469228645087248a9b0c3c1ba8a9d0a9a0dba564c40f159210426a2c5b10459350e542809108d203da5bac15516e935062d88ac296eb0a1c5ba4b8588d22e12218cc0318522d242184d3f85ee2afc41c4c0598be26e2202c4051807300c0658c049a7b24dc69dc20f111534e65cf8dd297ab22dc5ea4ac38a6a2b0a436c86710da0bda69bc155191534d605484069a5f18041d58ac48f231e3c3c882f684e711fc13983749a572a4449b86269227244c3c1469f90d61a7a360c2ed0d8134a638786b4970b2a441688b8492170b3439c8ad9099d2386213890b11c1349e01f8049036d21d6023804510e9348e17c82cf0a6d3486542811b19b5347e0348cda9a2f0bb42f08bb09a2b106c05088949a272a2c3c9881e9a1b02ac5814d0b87f634646964d05872e0bd2581c40716061022680ca85157a03e42358b7a96af13945ab840d19ff028417c49558296131a1fdc95507f51c964aa8724883f255420f48fb92aa23ea1c7c955071d0f964aa83e499fb17040aa84c699f72a44518866499eb0bd40a58cf491c3238417c4cf58ce216123acc70710361d6216ec2dd110533ae299852888fb0f841ee82cb08f933a617688bf017a138a2d5c5ab0c21339e4318cdd8942150266dca85007e2502464c6d711910e761ce88b1152118de4358636940b22e45024cd9882201dc2034cd38baa178c41a4cd18ade0c044ec451b952622b428d4ccf952622e44184c4d92ce3132666c2010766029c0414cc782a613dc2664cc58f2a3862569cd1d054a1e945694cc38756167a65ec05f020132ee57d8255000619c2282c5c1044d140e281850505f125ee2a3897b098d32e6235845f08d224a44568a909793205c61282f70dae1f3a3c0ccbf0f023302539c7871789135e26b8e8e81fb376c6ee80fd0701201e5168bc8849f093c3d383f08ab31d7c3ae80610ab20d920fec1fd040e29ca3ffc7ff100e2a7a536c46b126e29b265bc00505f52e963c98ba4996702046184cb196c21554657c0bd09d9323639d887a9847155427746ed811e308a35ec1af038a1bb435e86d7191932ae130825b153932a604f8114994f) (q (ReplayFast.packedGroup 6 0x2a1460c84309cf3006c00c801d15f139de45087a506e939d654985d50a81202e1ba880b0f4a2282739c84b18c125ee4bd89b898ab31544224187850e061a738c9230f5539be7118b509cdb195c5c486069cd7205c14787f694bb01b4203483381fa0c0c336482588ae2a023bac4c10eea1cea1dbc94914ba2094419431d863a0eda5aec28716b907c66ca81f11b5700fc0db49db93b6000c6c945bd90061fda217c5bd1b550fce21783f29cd321a44de4e478d42391a733c0a1022539960568ab69cc7137c1514e6194a62dc4494897512e60fc2015c02b005e186230fc8170f0e187a72fc2f311ba104272ece3508c5310e0648c429cb7312c6e94e5980061302150c93705412276102889c8da30a3c5ce45ab852216aa30fc6d10faa187a544c7051511395e3298a7305e939563c581b88b4f16b42d34b1d963a1f3a5f5c9fd17d60bda697ca2d1a5d07de0cb81f69a5703146954e5381963282220ca2d0545100e201844091932a2c46483fa9a6b176469a4bdd945a2812251c5d51b0e128a30fc7cf163a187a3b6cbdd1ba11dae3b5876d153d39466d788cc9c530ce42124de99bd2337a709c04508be03c2708c5b5012a08aa2d3c5a71751363e420827285430a84127886510b61efa6c2ca73186931d64688c749acf1c143ad4d3382be0b8420448c98d460fc438288c89a5f25741514d2b814e044a673cb7b044d323e02a807a98af339467687271b092c6e7138e389597014c3384887986e315a0f7ccbf03de3302392c5b115950dd6672871d11423624392427f8232047408d8e2884e724dc6958b1b110d09c6139827106e909d66878d1104fe09d2303c607197d31de047823096ef32fc3b78cc0876f0edc59148ff91ce2524647447d952211a423e469d8026005434e48fb90ca075c63b47a3836a071c5bb46bd83ae1e8c35e443591f610d21c7c38f086917a61c788fe885f17a421744038bd2100a482cd8f120933866c78e1299bf363c70843d587aa33821a8c35119c1107e699841e9997332c66f454d8a9a2a3a576cce715251e5e5768a8a8667317c19946b78f2e1ada1fdc3fb15151d5e3ab8a8a8c3b1874549475b8eb62a2a666cd671525325e0fd8d2e83fb08240fe4ba58d422e9261dc86f18752ffe0da8bfe98db31b45494aab803e2aaa3bcc021003a1de23dfc1b50f7d2ca60c9853516512036147880c8d0f22bc34346118bee1842626c789189900de063803694e703146664a158a8e325a459ca7315151f7e45987de92c31e6c4b086db14290f1603083c4879b055c1e64d65815e3592727c03f02360784029807a8a17142c28684b897db2fb40854db5975236d454e4b8d8e0e0fea345cba91719177e3ce868b102e177a28ac11b0a29393605282f48cb3080404482268c9f19643274e4b81122272724c287158d267e4cf8e9e8b3316c42cc42db85b6220a5d0c28f0fe11a3e046868e810f026c04341918322063c17a472597421c926d0c14f036d296e52d8da087f7205c3c387aa86bf0d7c1fd4e47929624c2722cba912812b1e2d88ac69c8718ac3934e3f926e21a449749ad92962d0c496482390de26b2346ca5f0d1a208c36e8b369c7b0a3c25d4de79a421392558c1bf156206f263dcc7b19bd36466f38d908d2b1a543fb4e378e621fda719c4b9156d38c6549833d18b138a608f8e289c571a8c62f4e298b4614da6b1c7a51a312fe65fc8410987f358c25c82e5111930f60578408825330fc0948c3c9bf712446fd4e2390e221bc60e44cf899e2b542644e1f8b8a16bc3324e1d87c62bb2308c5430b521184148861095db1e1c34c8aec9c3718bc3f140438086356a70bc2990215385605582990669383e3da87b711011d5e40c87568c2b185474a4e09827e0be26bacdb1151a2a3c6e3837b11992e565458d750f3e38245ca85670fc625e44bb881707e21eaa705c3f1193938263838a8a9b0b36141318d189c0f13d425c8a7c9aeb2a2c5ca8567152621a40aa85b10e0e35d26eec93710d224a2215c4891bb9108e211842b153902e605c8af09ad701146b54cf79526175467b4e01826204b242bc27910ad37fe19887e29a632a1427b84ff14f932e6698841e8a073a742818e9e972b2e545498dff15162a342b38a85050e011465c8a9310de21c42f38e0112f20fc461d4cb982aa06e438689b912f225dc1f88cb906aa2a3a700ca93055220a2470c42d11c12e567008565151d243e484890f172938062b38dff18c22a2c3838b511c0136363388d8c9a8b05546a24e0190e221bc6308c3b0d461ae4547887110de21cc3838a8d0ace205c6128c3b0fee032c1f88a85051e1b5c022874719421d74694847f02ae07ac0db4dfd90de37f26ffca8d0a8937f64928c3a9733175417a84a117312fe666c806b17f133266648cde86ab0d541a34b51937a2d444dc4c0b9526258c6054dfb876637726fcc0a1085a102230ec5b50c39181e3038cc09a6b0ecc69a4df78a8a3632343c67b0d0d37966f28d909beb023c11243bd85320ef2341c0cb19390d561aa83448cef1a0c33b4df395f212e418d4df183fe080417a4def80ea02bc1694445892a11144974dc383fe163c6e1478b808e011442246878f161a1a0f8ce2d1c5e3654215842303e1377605384069bb718ac6774d758fc625ee4bd89bc930b26244c286648efb18ac3be46e99bb6) (ReplayFast.packedGroup 6 0x1e8460b419d880a1dfc65a8cc9084a18ac62b8ce50e3a0d7c6c488508337006400d801d0e7905fe3d08a4282b33b4c187817f06422a345428873126e0674445892910020c640ac8bcb01961e1c0cd8841152e1bec1568e950f0e017c24a8eb1015a1b7440b89f70f8a0af41f643859462398a0ceced3115e22ac37a817f10021e1c610819b89221a8402f86a301961bd41f88eb106023b6a0acced306420c3c546817f150a21cc1c28a0f115a1e4c3508bcb092a017c2478ed30abe137c769831f061e2a341908873070a283c065817f150a22b45e584950d42067452b8949128a1a8c3528bdd00be157c3c98319100224dc0ac819b0b62205476885310fd61bd44208a9707da1d3c73287ca8a631a8402f80cb0abe3ac471b8ecd01362f1c298853689bf1b04256448f9ab2178c7568b630c7a059c24744ad8baa0bb46fd8814870b0e14549448f902a12e469543ed93c622441c643859da62a1419281591dc105fe769831f064a0c3c546832110e605fc5078a930f0622c42928c1a82ff3b4c19086a100be2a1435286a301960c3c5468937063e0c9443981590abe2fac4568bcb092a0fb426f879f1a5e20241408df11b0a3acc180814d146e0fc40bf84c90a6220e454b84ad05e60d9c1c2829f091d0fb6769832117d622b45e584950d42017c54286a50d46032c1878a8d126e0c9443981590abe1e7c77082ed1d96253c76e8a850d42032c69580a7178e046408e811f021619c414f83ec9dbb2054180814d02ce0fc45b188410bc6176c54b882b180614c47714edb814e20525f5ced306421a8402f8a850d4a032c1878a8d126e0c7c192887302b2157c5498df11dba2f2c24a8edb0b6223dc6c285130bf617d4180814d146e0fc45f5817f09a2191c1798a97030a3b8e1c283669db73b4c0ac8325150a3b845494ecd80be1fdc71b873109723b6c17185c70b9e3b341b3474f823212e41c082e306cd067602f855f02d6186428a82990e9e175c09a8119066a067417c4ee18abe1b046c24edf8bae150276ec20f0602361276dc073021e046c25c8ed98ce23b2617184ec833b02940ce8ec89da7017c7674ed182a613dc2644ecf89220e8a765ca93145a3b2a766c37f1751226e44b889a885f3a2c598428d8a6217e4146842e97e305545f84ecb927e20a21c5c8b1115a3372093c10f024e12e21c0c38b07010fb629584ca810f021c17a4127824e0fb2764c0e3017a076a256c4ad030a191a043cdf112d6021a5b4cb69156d38de02f8e37021d049e09383649d8f031c42f4987811e261a4fcc6a113f13ade1b98eb69a5f22b46974ec58c2e241a761c49509160352138c37306f209c2760c29f0c353afe330838319553af60c989b103b53aee63f82f484ef228c746427184ee09c275bc2e106dd174e2e984970c352f2e439830f179624ba5f0c28f17c133fe51884d2983737c42cc4217853e36d20acc55f05aa05645498eb710e60c841878a8d115a24dc507888b125e2a5c54280cb0d4a1a8c24a805f1d5e1e7c10b82ed16220d9c25c838b19fe306a75cca930f26146a4f5cc5f13d52cc63308b3105f12b6e3988ada9d6f157c248805f05da0d9262dca930f3e316a62eca930f2631726f6cc2d1bda38d25f0cc8917c11bfe546886b0dfd3ad606982249d6338dc0854c458d463112746c94b0d421fe2258c4b109d905660ac8e8d10aa149447b4e8d8abe017c24882ed06c906760ce8e8c952f2a5c546427b8e621b5213bc27b04ee0be24a1c93710d224ba1c4c1ff12850e1602f8389070a36d2674c5d519d13aa635286a307e2083c62f88389d2b017c14c8e949d371ffc744c8110fed226e44d8a9e967b05840ed47c98f8e1f2459e4def811e03e25f5c6a50d462faa598c08f166104ce099807a99d717545b14cdd83f617642a0448f8ba2123a42ac1ff040220523f7c8010f221fc2399c53b0e6515262ec8cdc82b31bec2a48159151a2a141878cea8cb3054c32380e5099905667448def0fde22b449b8e9b10e624bc24a86590e620a640ac46599d1224dc4568e9b10e624bc24a87ef150a017c19a80ad0abe29cc74a88150dce1b020cdc19b03fe059c42a4571902a055c32c4159950a157c5398815033607fc3608a850196017c75788550dbe05642b884b9015a306a360c5d50d813a6e02f8491074532a608c8ca89bdf2a147448549193a2a34456878319d701642af8a7319d515263f78e9b01962a1475a8e9b0f3e2a1406585930afe16242c887ef115a24dc754873105321fdc14788011bde152408c8c33156e21a4222454981d63ac440a80830cb202b412484b30a921b745784eb5951a01641628eb394e60bd407581190142306a6f7ca850b2615fc2c4859114e637bc07588151d6137be6f7808f0232028461380c29d63124402f83a29d532a1406587ef1d513abe083813706cd3ab60b084f715e12f763cf893f17b93a2e12e8e8a9d5316242fa85fb00be157c1de8491197a0cd405686e7117e33a427f4ea7820e04dc55c4e9b8f3e205c3d54e9992d6145274ac4911b651fbe35087ee9d270de43164ceb858a33ac746c19b05e93a2e0a986469d130c84245805f07452c7e3f88b1f0fed346668c841e9c370f8c70d4221831a0be2106c221041a1502743c70507f53a065f282f89cfb011422f80f29cf7309c17c4cd795261e7c52a8cd68863))) (q (q (ReplayFast.packedGroup 6 0x1efe00b80110942176420347a3939a1b12371ccc90fda31ea35fc709151519ae65784e2828b175c0a2465992b634ea021ca8d06f2010a240c84317c5044608f84810221192e25c84ff1d91164e4f7896d164915fe76c82f88a6f0bb4658441985f20b3429b419d95161e4c4c84173950a010408d80f281d706746e8404f851e368a026c2991951012602684e48073013c2bf85930c96013c20c8d410a6a318409d81730afe164c5428659011e0be40448a3502e60064075866b00720c945474039950a00e40aa8535050e070c0248ec68cd70bd40448a848c972fc4542463980d618e22c4c2f908fe0b8c55c441982e62a1420c804f0afe164c075808f17e5106620c8a731469106654281730b1210645468a85006e2a3a2c4ca7305e911f65458707118104be7538667027a04bc55c437d86fa32aa222c06b11211066027857f0b262a1420c8593009e2a141438b12883319ac04b8bf0881b29cc04143e1850e31c2027c04f151d05f604880f6809f013c5488a8502e616442c4859309221b8c041800f0d7e10641768412809f0f840278a8b117236a2027c04f0aaa22fc09d8ce905da28c41f088b9150a0b5454587930b2216242fa85fb092213fc20680a1082623f403f841b1516189c235870701ee032c0be440d89220bb40b985910b122a2c30080eb05f2020c02a82ff014e34ac16c8b930d42192c49343e1950a05cc2c8858909220bb46fd8cd901d6020a127c9d708f9020e40a8eba809f1804547804f049e2a440418a84849f1804027846b151e16442bf8a8501060f8420d80eb150a013c2358a8f02e616442bf83d90116205463f82f4810722b453689131795013e54785910afe16242c98083115a22e44618a91092210340758a850cce1b8c40a804e8107020c545870707f5021604d808481072a3c0b9857f150a093c63f808305ea1a745458a85151e093c63f817301060bd4075830107e21a8c352879312361efc2c885890c02211c62f87a3125e111417988e719b11efe0b985910afe2a4420c86668d3b14d44aa4083950a032c2c88593014e020a127ca8b0c021a8454280cb151e16442bf859310e6144c187892f088a2a3440e824f151e0c940b986be849f093c35186a50f260c041f889550f7e239c48d424f902a1a7443080851522025c5188a0b049e2f1c0c1491b945e24fc50f481d951e0c940b986bf151e21cc22285910b120bb420346bf8142029c35f452f8232399a20cc5930dc6106c35f424f8a6a14da027c1730b262a143718a3515161e4c2fa85fb08361064075896b05ea00ec02784e5103a1a8c40f824f051e14bc722481d950a2a2c3c98705102e26443fb828f12822ebc2978ba88e2707740f089b105ca1c4a371c0a70d391afe07582f488ef1e4c17b893f0d7e2a221e5ca8b0ffa20443fa42d985b22a2a0b9c17307960b1c54843cb802e004400a8c35151d0b6638288c085472a14143803f0ec505ce37182c502e50a86409881d0e75099e39d8d48849f2a2c3c9881f17d20a3c5d7417d95161eac40b41738dc6040c07682d50c0222b400085910b122a2c5468173049e0fc444683cb0272099c5188273085a2a3c248817d12ea0a8a133c6e30b2203b40b985891516164c2bf8103150a22341438c2702722a3c2488bf502f9093e64e8a8c82fb2a3c658855507460be40258bce82e72a2c0008601151a24dc456824f0dc6040c07682d50b2215fc2c485930bea17ec54781730c022a2c371810301da0b542bf8593058e0b0454288ad128622b41508535151e12540be8a53126e22b40b68e6119f625d448d8a1082fb2fc432c808f05f201542aa836482e72d8465885551d4e2f3c2768eb1151a040c07688ad02e6328c24a894282e7040c5468a8f0aaa3a9c54284b90002032c0be86df126e22b412782d5002e05cc35186a517b905ce16384b305b209cc67d88fd012e03dc0bc8475150211dc1428173173a05bc13382f885b32a144568bf11cb2304c75f8b7b13fe205c16c4e598a6a2fc46a08c61012e023c16a86711cb21b4a758c92d09220d9402a88db103e0be414780a108260f2c1398c2684cf099c5554a118cf6284274ec6d915111b8e2c886e3151d39960aa86749c2f3b7c549438b915a0e2c5494e13851e31f25aacafd06cd182e546884b151a2734305448f88da123a447c56307db2d544dd438d87da223c1c64d3b93de26fa684cc5f1a751e263c48d9885af21a44958a8501220b5a569cced1a122b4a206c01f00320284272840c9b1301c403b83da80fb02bc03e83da872f0e5c175888c9b0b106c05081190185358e29a81551362064c55849a18ce20be433089a09ab3151c4ea81be98af1214621c2ed19b101e670980791cf929865428a8d008a2ed45304713974e18ea0cec4050efe32d46648cef0e26358c0ce4c1b952622b44144beb88ba310a18dc1190635267e4cf8e9c9773029470b4b5f81122fc2580c2cf136128e66148b49088d283e3388ac293ef1e843dd4891951e0d9c580836c90a3304445685d50b3d20e6549856f105120263c389d28d5302b4354810a8fd72a4c3cf8bb88e9f1e7c418406794ca2ebc033462b9c6e1e7a2ddcc6f082e199a298c4e50ccd137e1438b5e891f150c2dd41258ce22a040298297024a043a1baca85012a0a1c63e435f98322a146148b4906e90c6649c8a38857b) (ReplayFast.packedGroup 6 0x332278fc7a10e0e23046148c1915b13ade6928cb89a5b07ec6928d2c9b57317c31788e48c4f2a44313893b1d6d22c645883ab111520960108023003a16bc67d47e781e61e143f34169812e05a2230c461104904c629a81f31b5503fe07f84e5050a04c466d406781e62ed403346c18aca1b02783ce23188134761878f069a0f341c68e4f1d9cb22e9a78dc8690f450b6e4e682da8be72a4c1cc85f29e332c0c5484f17951e0db41b385671e1d1fee40887fa999b31bc1cc8ccc8c6711a42358a8d125a18cc4628b4299c71e046714f1590e63aea789c5c51afa0f62788c47f06e13c3e439830f16a12bde2ea8af685b72d4c2a382db151906fe02b81e103b5030606080dd037d3c362a3853b137d328e54782e919451f4617d8a7f0d0a1f424f5c9ef13d535c602a836685b735c478642bf857e0b6a76ec2f70c6a3b72785c3e31e153c362a38b53068d2d364f489c5137d24ae4958b4d12513c2e43489cd07d92c7658e8a929ad705546b548e58e0e27bc4dc4505900223942824ee793aa3b9a784c5af1dd93c1e2998b669e0b151c29989be934b2a3423480451349380673f88529ad318bc64f4d0985820b6a643c70f1a112fee643856b00d63802280cbe508a113fe2d88bfa89fb13fc27e85011751093e4348d688377093c0dd4f03861e2a3a780ca8b0f421c1c460454b8a9613c456f4eff95161a845214b43968618d44954efd8be23b3c77dc02102f93be606480cb124d3bde0a680171be216c45f24b85970a2a4277ac63d05f121d643a88770a8e26d2779c555117d3bc61cc84e508253bbe17a84a11b830b146e04eed8baa1682615c81718553bae0108023151e0c3c23f82e30aaa2ae2774c1670ae935ce549895d1ae5289e0d68635144d25be4b788a49dcf21a47714bef90de21c45f74ee195161e1c7704ee583f6191a771c6fb07d9330e54985fd19853b8654586fb0ead338e3bd8ce317651f9e5da87e70699142e2858ba8963b258c58e4d43950a04646a14edf914638fa76dc53b1db53b7655f84809db70c3c5b34ed9877e05f258eca2f16393b4e22e817c9d9f17c467d4ecd867a2a4a765cbe5141d3b260298100809301241ee4ec79b160bd23d9c6db193e1ecc3e64675858e19d275dca8f09220bb46514c55951a24dc62a4eb7910a025c0784eb38bae30025becb7d05f1024e548839501253ac620e8e349d4f0e545a34beb8c020c845f54e9d8e622c6273ec7a10f262c4a513c6f9144d1b9654989630dc939ce493892f019611ac0be4e6b85da12442094cfb85f219c467d40df8dbe05ac3e240d781ae037c1ec4e6785aa39ca732c33d10c12fae1d08bea898b04e40af84c49cc30a3c3f94e4b9526180467b4da98532017c0ed4da78a6a17c20beca85097205f417c4d858ade2a4a589c287162535760658df299bb05440ee8ab091bf0bb446f49138406081440a412d825a244a43ec2ed10f93296542896b194131fe6638af31da12b8e2b38555138116662cc8a9294d731e416a83468e130bdc32d8a6a8cc700e433143d587aa32fc1a8835919362b8c660419f95161c240cf4475952224ec23a49e18a8e2782133c26715211d3e54984110bc61d3a404c81910112c5e0d78e9c92bf39ac54545bf835e16fa365c1fb162d16ee45685ba81d71b2c07545498a922a4a220c8ad0881128e2518a928127024c548448192be1202610ceb7151d2fb67678a8e97970c845e54b8d99ba2a4a52dce7d15091cce18787328b5711b42d545bd8b7a2a2a4fac9f514b52d3e5c68a8a914b22946d34b39914e36a258fcd5d15212c765498835169e20a258ccb391515287650e8a92913b0e9c44e49d78616275a042c0c5010929660488d84891f0a442474a0d963a1f32354c7310d510c8e6108a8a80bb0c8c02e4a01963e2a2a0fcc1f91c9526561928c7e8e4b1c94549468991521a2247dc1b511f5253600e8019176521fe011801f176521f62f084088e7f01144ca4009929a27b4004460d85aa2e522f3c5c5145e35f45f9442381fe108c139c273152111462668b19037d112639f860c86ef3294545433386660c84547433386662a341868a8e86672a2c227844914b21c1c7308443087a114454782ed155a3994180856706c639a43f1897707e22fb440d87ab141a1ea450085e706660ddc43f887d16f62a125f6c0ab17da1e7a732caad06421c1c1868a8d1af2237a730c645150939661b7804b06c900d605580349c8f258c6b945bf8b7e3662722c74f15251fbe54586fb0fdd2fbe3f78a8a8deb2a2c37a87ee85872a3429d804508d205941878baf17de0b0c51a4e0180ca07026d1c5c1058e39926a4c2d5099d2b7e2768adf09d134ee04681f9044d33ee16784ce995f1e4c51788349633018c58c4cab95220b44378412d86422a3a095c12d1c0204ac33847178dae366438b875c98e3059c17a4c5b950216125fac11911ad2fa616384c897bb228c7234b5583f632ac1164b3990422ce43d5441b850e05545ae8ae1036d0fb61f689bc8127024c20d83dc96a727340228a8c85770bac15d4b2581962dca560ca8f0aca017c5aa8ca29513125424287f894db258c6bf4a53952622e462d8b53170528465168c1a9417220c17a489d81162272086c4910219275e17482ba923725b43354913951e12141d148e785c6148a430c6fb158120762e285b51069)) (q (ReplayFast.packedGroup 6 0x3982433c86712dd1b8e60c86e30f0e1c1c3ab46e39a4a10143bf8351185225d45a486e3143a0e3c3c38cb916e22b645e28c9a8903219445b84808b9b24d42e64bf791e62fda601ccb9071d2fde79f838e97c71bcc4ea8bb990d226ea5c5c3390efd2dc66798cef05492cee69285e91676002c50e88f319e233945b884051dc231ea5b8cc29067222cc63d4b3b86a210143bf4b0199f21e9468340fb8232024407d4adb859a1d1a50ec00b19e623ca500c96d0fd527965c58b3a92eb30a45a483f492e71e6c3ce8daa92ab12e407d48d1873e0332452c96d17ed21d662f89c290c70a3c500414182ce050238ec71d1ced1cd6400886281eb2a1439b8d5101e90f8624583e0898b125455b43db859e13141ed47338a6a28d429447198cea020a380c13b0999193635183f118be2f8a30dc3b118c916860fd8e8a8adb3c7c547452b8d3a020a265c0950b6a11060ff8bf287c3017c5dc43bd802a00346f88b5e87470f84143823b829e0be425c8f468427135426c892e804b132c5478491047625b4542821300be009454886a30d4a0fc4220830114e60e8c1f18a8f10d23b9c70d89bb0ace151c20d803b05ea3184173810306c90e8e546853d1d750096547823b0426132c248896d0f3e295406586a10d460fc41de831b07c60c0436d8d290746055c2958157151e25b42208b71115a28745398b13094a00944dd452b8a5616bc5c28a73151a21a401289ba8aa3052c0c7895516022ac2012c5470e6a131c54682cf058e275417c82f519ba009420d452b849e2c94546450181ca191a265c1b5038e075c11d8daa881b1034548441799ba12e211dc23b1509103620b835c87471a840658bc700a62adc56d8100847708ec1f8830107462a3c265805f0abe3d0420644cb847629cc1d186a3099508ee11d8a910baa00041cc8663151e37c442a805b17d90e8e2488a8e84c32a5c43a425b8e021ad43d687f6847708ec12d823b00721ccc547425b902e2a3c248830f0e0e27bc1d1864c84772a342c982610476064c0658a8f0922017c2af86a11a5e1a8c35288ad1cc63d046a08a850b8a103429a8cdd050e255409d8df28477096c373823b151e124469786a5115a398c6a08a850b8a055429a8a73050e2654601813b099600046f88a350a01132e54788170e0a0fc4180881513de19341d1c06107450e1670b8450852b234463942618d461a941c2425b84b625cc4ba83f084b722b412d879f14aa171450f425b83f602ac2ec803914aa032c2d083b107661a842208b71150a3a2c6c886dd151e124428a82950ace0da40a684cb01962a143508515088229545b886a30bb200e4180814d07e218d477288a505da08e4130825b0cc21024088861b0a561312265cee5151a3ccc3304295951e124428a88171d162dd417c829500c2319c3aa4295951e0b8424880ab1b66044c4488295053a08e408f8137027e04f42a884ca86d32a3c24882f5102a016c2978369022515462a8852a856f28d4763421392da239410988731a8e27bc38389bf14aa1a8c6d5886f123e1e9c58b86d9143e3ac415b89830e320ad413289e113ca26942b68a9116e20f321dec05f07793d86170813908113ac63ae88169c2f04ec2634d919d2a2a3a655c1fb158930de4ca8f62876b22b41da453195220e6429846bb8baa1aea5edc1530cc22f6a441ce051522234475847fb8f0e1ff43fd44b18962220a53cca93067a146a436ca8d10da29e2608ca93075618042cf404b809601a430c49a79822232e6378a92917b2a4c2d881fb1c2d1af62da8541007216822dfcd911b8e232a252cf5f0949160e5488469195512964348a8d1ece2a144398c371516303c62f86d70f42205c2528011001a1fdc147886f10e20cf42df8157147a21a45428301151a160c4398ca11eca1af404184911bc20bb435986c3117a151c5a989a71ec13d9e2ca89d71be13d965468c7f08fe12442b54f638922372a291c2e90a453d860db81eb0eb93d7e0e381ad038a2a2c38383f118553d7654985b11ce93d6e1628dbe943b17142d78a1c9eb317542034f57951630943ab4f558dbe1b746754385915a0e120b1c16309ee139a7a9c47f15712df66748b7c947b032c3d549e793ce271c4e149b392f225dc4d98a3c8823139417c82e50821242671689091c5d2bde1cc8af69ea32a4c4538c5c9e9f14d47334f4d9b8e2a3c48089031b5a2e7a7a5c873061a1e8c54641f583ea2e1a7a4c5b1171906a60d481b686ff0dfc1be4393951e12141c94f47807e03ea7a2c2d510891b4e54886d311020b5415447a9951e122c651446f8f5211ba79cc41702722e54548439d873a22b479c8ac89e832a3c1738f409e87103c44680ad0bc61f127a0c31f06c93c9e7938a8a9e4332b43f68f209e7f2b4c65c4acb89ea13dc25c848902022edc5654f3d8076126279dc79b1a513c2e6ee88af11563c2a79cc41715213c8e79182f88ee71dcc3ae4f378e0e3cd64f789c29e670c3c610451990e6151c28c86c49e631efc4ef4f2f8e0e3202796c2e309ea2b7a6e9c92101ed215e0ee814f10ad24064808dc71ba53c7e02f855f06c934b62028c7b1a5a2a2c5428b4919363c7a6e5c2f50942372a3dfc49101560b9c3df4425880a1092795cbf906cd3ca602f848b06693c9e38388c09e4b0bcc6fd8a8e979b07245e64f23820e04e42084f21996a) (ReplayFast.packedGroup 6 0x1254221892693671c1c4dc496f90e611ac21e89289227078402b807a910736e4677484d80c2398a41ec28702aa14d40c98bbc8fe707140d789fd162d103e2048b07081d198e17b83e3193d17be1cc86630bdd1b4636887f68f4f122471946f18de22a42396cdbb0e5919b62508eec8c6b14d46304295852a220a1cdc39b1a0903960728eb48c6714d4031435786ae14bc1c046218baa310a2bbc66d151a0dec54740fd81fa2a3a2b9ca8f06423aea1b4c3691209154e2028f211935152e22f8ee088ab0bb42f084911a19112e0558e6a87d72a345428287008a15143f343d9995a33ca1b9cce30ef90dae66f83699b8e373a1a5ce0116d5090e1b58aff06cd07e6245851482c7237c29e40a5814a017c25c80c50c4102a6546837315b501fe5468373059a0d2a025c635107a0bda019c2ed1d1601fc338855511be178454580331526058c439830f064a20541908913151a128405485ef0ece2a4449b81f9092201546e880cb009622420b1c49102c507e65c986a11b21058e1768e8b00fe19c42aa8e5880670bb4745807f0ce2155446f80330922396418f8e991509028e0328d8080671784545881b0aaa237c17686a1006621cc40a833318d60bfc0548e6111861c145b782d90eb6028a019ca8b0d42206c2aa88df0e0e22643f9875b0f4e00cc456856f01462a4417e80a913b100ce2aa85e105da3a2c03f867102c600cc2428e5880671a8472c8495151224b4546846b08fe0d34019862c81470a3c3d386a10bc20bb4745855511be22b44d3856f15222e4c17e85c113b234ec04684b307b218cc542409d81962edc542407f8bc22a2c383824300fe02bc04e85770ae6230414787a10f261eea04ec1f9013a0324542409d83f2154c121809d090a0ccc051855505da253c46f854b0246044c5c3805b0bf20ee422a8a84848707e4051848505da178420983a9089615541d6844d11be0ee443e8a8b152a058c1218a8517ba0da2121ca8d1a3a00a409641f993662a1454a896f114600642f082ed1d16155446f8b6302c62a2c56e89f7092204646b4884d11de317437683eb03f20bd440a82bb09622c8c3378a8d09661a0c6068243176d21364b78a95114626cc56e849115161c1c542855511be0bb42a58d2917962a3442680cb176e048c14e86ed1b6e394a426cd29151a2a2c54288a3109a1fc414786ed194a0fac15d4add95161c1c4a58add118127de4d98039150a155446f85e1023235a42508caa93672a142f0855511be2a4c2bb81191ad2128445e496f950a2a2c2f082ed0aaa237c0518a9515ca124443e809d19962a4c057807f1762269c5b189b315161c1c065896f102d26ce5db80f7048624ec5ba89b31d7125be3d5896f163227da6b4c49100b618640638a849997375402d8619018e2a12572c5e10aee2b9403f80af19952b9654a88ad014617841768d6f15c915de5498a8b0e0e206c3508b19117a30542bb4ccb951611f478087070ae61e4c14787ba95cb2a2c23e8add8d42213254ac0a30032155446f85e105da058c5488c6309ca1244209839b0d591f264388d6918bd1d2e3e5874b0f911ea663d8ece8e2b2a4c0fd88f68cbb2a1422e865c802b2a3c00b8015155a1ea2334c11b1d911186548820f0cd10ff6545856505da0e5454883ab15260ebc02f849115ba118438a896d150a2c44274833f019213d41fe8a948e2b2a4c5c0833f0e29118656e83ab0aca0bb41d78297053e063c58884e9150a03242308e0715092b761d6805f15b910162028cc919962b942124133936204cc17c4eef8c821062772c2cd1b792f163c38bc49dc301041a64ec791422ecc3be4ebf9c86342c6578ebd84c6354a378c45d0de13ac666481e494c72a441ca8a629d17155456f4e77951e205475d461d9526175430e881702fd398e02f87548d9b12643664dfb8b8a2c7a5c8c5d505da37ea47cc8730f063b0c4d388a30baa2e423bac8f90ed61dd2730c30f151a1e0c5448f188d7b0e642ea8df10d79391e54985d50c39385e17684910d590df61be83870cc137ae65c8f4c86fb0df475f4dd58942345a6e8c9291256269c68b46ad951e205435682f49b8312847ae4d918c0203521ddc05f077521de425893710ed354e67c877c9aa3205c3e2463195161a843184af38aae3af2264c4cd15e61322697ca8b004a1e7c3d54d29915a38fa68dc7070f550ce619c8cc919962b947144cf3971632d46658f21193638a2670c6fd1bb61fb464d4bf791da2fda601cad9179a23cc5808c0284b7096c54540ff81fe2a121facb8b07e9337e6f58cde989737ac67049059bd62412480cc4b120133c66258dd4973f2e7c4804cef973e375220fcd1b083d32be68d8dd087ab0f546784c9987aa33ca005c3d500150d461a88cf0979b0d446794ad986a2002a393cad90e4d1bf656c8cee880b101437e477f880a1dfa19cc3390df92b265648f428c6711743194add95ba2a3c1c981671559072e0e58bcc985730ac54547098a7a3bba34cc6990e112c5e0eb8b1698f714d464c4c7386423d2a1cec8b90739319e0cb8d5290b7216c7924a1194222a4a282c28f0a0931966578a9297eb28b47894b718616370251dc3991e11289e5fa8a848c2728ec3094a1d835e289a500ce471525063e5008a928283063c0a047358e6a2a2a102ca930bb208141d9854092eb003c77b496f8196))))) (q (q (q (ReplayFast.packedGroup 6 0xe041b343698b8a335a03dc07b11650d2e3bd878118d50cfe383875a82670e0c099431392ca192203dc07b0f0e3c9a0dac1af036a1c443cb4067950a2a34022854500ce0c3422f878485ff008400f8019150a032476942178d9e242410b407b85fe2a3403d8869039d0bfe4e48a84839f23946048b4e80f72a3c03d8a930baa0cfc0e78a8f00f62a4c2ea833f02c218f42488a850f0e1c1c4af8d5d169d0abe4e68876849f2a4c2fb85a90b3d085e3b5877081ff0c4c07f41d59c5a38bc26d81e711c107462d887b3083106f62a28d431d9d03fe0228545058a369203dc07b151e03fc3c98f2681ff3a5454240d181921e9a051ca850cd205f203dc07b01a201ec4fc807b1e2a2a3c542879301461cd414586a31cca2e1454640d192da0abc3f580250e69028e40081d1150a017c2488335014202b42b28735019619a433888bf14621e4c1458c1b07220cf203dc07b0f1a2a444b68a85151e351c68e400992da1e4c00486a10eae18c41e585070e1e1c44401856f089101ee051881900f62a140688a9108ba0e54547805d0aca1e4c1cf8b05037a1e4c54780a3150a0344548807b072a03fc24282ed0eae18c43878711032a0a3c2b78e7914d21d3c2728161067d028e0688a91083a386464d8359080a34946018bcd160232e47a68e050c2e241c03d8dc7150a0794547843119823aec6558ddb1b5e1db469c8db916da373c7128e391daa032402f8a91090a3aac70c84f90146178c2ed85cb0dca39fc2198b6b10a6118c585844f1bca123c4698c1f1b69034603d81d500f62a14547805f090a03242978cab151a3304068407b8f263c9c6e38c9b06b230642028bcd1602349465c8cab1b5e34e454782ed00be15942488367151a2a145a48c031e9a39043c98e19185234343b68db906d2093c248805f05da15945428793146222b43418ad700f614bc4a78b1109da18f477a84f11be619a41c18291042d093e5488e05083a2db44838e251c72314c2ee824f0baa18f4674839919b20be440b8707012a28f4368424f89f23aac76a824f069506f64a981bd1622202414982ff15f20bd427a8ee881ff0e7c542805d090a0bb42b286c10c22175467488bf11a20bd45a28b0309e201b407f85fd147506f64bc89771c39028e02f8485019214bc1fe82ed0aca0cfc215816102ce2ab431d857f0146221c2598acb0e2612ac0e681bc81a328c417685650f2622b428d8ad701a2246c211857e875f0eac1d7882e83ab1e4c2bd875681a30324244831b14621e4c56b80d10c7a014c0ea4423915a03243c98e790cd20a3c1428731053e1fd43fb86a5084507560ea87dc8fbf16c463f47dd96220be23d9c5b1198d17363fe8e888b7b0e542448b5683772a4402281ba8af71c440ca8793146222b456b86a1150a206434382931c6239e41d58a8f18ae159433888be80cf2a1422f80450a8a35dc06680668a0f251c2e644e19a3a2a42157c96d118a141c62f89ef1381042e52a88c3118a0f8c4b687930e623a746978bbb0f66138203dca850f2628c456b852f00f61cc4334810b0ce2029c65f407b95c2065478a879314622b5c31e8a8519e61fdc2de86a50d460a3c3fe833d02da35ec4dd89b9148e294458882af09aa12e417c8a9f125e00fc5e8807b1a3e0aac25d8c78841334443ee8d0e81fb008c01080fc83cf079c0f48576840f081c104857689b7006400d80fc83a31cc42bd40d181921e4c5188ad70c7a03440c88a87159607440e68aba81a3122406480a701a21e9c0e88b1088471e4c5188ad70d462d6453c87df108218441d582f309b618ec2788422927b18f449e40d787ae035c06c8a64826b20ac2f18134849f294c549895d19562a341768491145e1e4c5008c9112c6230c4628a9119a60f8c581824f014e39dc0b38b62963b2a4c3c98b1c92bb2a4c52a895c90ef21dc5464c6b996e2eca49ec6fb18d62c4425c81010e621fda309c93d0c2533065478b9119810b4e1cc84e505a531c65478b910d8239da4e5c06d18e10c6640189cb06313476546804508d20b444d28afd1ab520460568b268e971e1c34287d70e95001e3fe88110fa6001a686c6fd193620046cf48a98cf622a45a0404b841e012a682ce4316dd16fe2df8e0c996b32d475846d594be1b5267fc9e3141933ce0ca8b188a972a3418683790a9533c63c7870f0fed33be190860114e1057e0af84ce989737946254a959522229c54a47f181961fc2671c9cd0d7226ea66fcead0afd12362e7848d1d811aa63548b2699bb396c5b6436b9b720daa665cddb1c8533066608a8e8f1b22b43c6459f8baa167a660cebb0d822ab265fca8703210dae678836a98cb2a4c2ea859e92bb2a4c4ae8c6499572a3c17684911581327e5d089b487b70f6c5484c6b8196365a62ec5d509d9310e235845d125d010e6e2896f008530b67a48a92981b0bd451a84de9367159c2aa89b2977b151c29a86c4976322b450f4b938a3a18b231bc6370f3634f25c3c5b1085d2dd656988b319c92db66f48b6d19bd2c8e3f68ddb0fda349459188b296df098c6854b2399ca3afa14ac29518592a762e785c715392bfe008800f001a27f2572ca85023237ba56ec7951c32388256dccc71a451d6e54586a10eb52a9604a8aa4952b33fc54841f58a6a33720f7ccbf198207bc0fa8bb293fb2a3c2aa8e1693ef1c3c4dd444390e6) (q (ReplayFast.packedGroup 6 0x2a3c0038a9100ee002445c879306ba178c2e18cfb031a060402f85d70b9e17ac5d4810109060a5c54e410d83660d742f185c3036204320d9c01f1df5043602f85650f2600241ae8cfb0bc6008c667810d0e0e25dc4bc83f11d3906c677e8ad5036206cc51387630ce2022c5f4819080ef1e1c4598a91151e3474004807710d22a4c06b8a91151e15942fb8a92821b26c459e82f881af393c1c383830236078402f8565152216bc35d83990d8212441768291019625ac49582c708d6199c06b83f7039a0432148c11b19b6043c1428291053e2a7458645f7917e1754674849105da3bc405086708be7283433f84f7133903662b288bf09220c6c3384077951e15940038a91152611741d086110192122c23180d900ee17ac08d8bc30e0e38da2f5c8250b5e0d7476782f90bc6171c29f818d17521f6c4088ab68bb712ac1f943439c42079c6f141e583ca0d0a2e6c5d51279172e4928bee8b7713e42d545a99d0616a222cce3508b116ae42989588b53214c74b459f9c4e38ea2bdce25123115ce7128e3a8aaf2b64479400b801623ca29cc8ed11e5149676a89808a0f3b5446c44b39dae2602256ced70bd512ae76b88d88093012454843578c5e198a1a9c35306ad127600d8bda891f23d43ba448d8f0e173223ec8a91521118e2fe848c8893167c549437f954a2a4204ec6a101390df61bf837c838b071458b43cb8bea0f2a19fc33f1515108e1f08726882f07fc63343fd8d4a28721faccdd151d0f8620286fc87af0a1c0aa808f06e1087e40189d1043d0e5e08d805302010dce7ad8dbf032227921b8c1fb0b6237221aec56519bd057e0af835c80ef0324548811901222adc03b83de86d30b1c4ef434387ea3322199c11916d10b5e27e85650c96058457840d981920362165c6171219001e003896512ce0fc45a74007800e32ac54688690f45042e64d8404800f001c547810a85172a4c52b8f50824f20046cb4007800e049c78d88690e0e25944b38b5107e21d4458c41358f0e33fa093c0071e5e001c00481270d423a3445b88bb1acd049e547812702d6017c14c813511ce2bcc0e58b4e826b049c14c8a8f00be05ac2ab800915261e4c51788b9026a2bcc04f84910669049e3838b4f0d461a9440b8787000e184c00489cd10d2313435c8c1d157e1e644fd89c30e9a27c450688ff024e278a106c0470f85072e35080cb195107263508819148506ee01d8ae4824f24d44974007951a00243c38045102e1c1c6268a3d000e388c7158c45104e2e8424e4007824e1c1c5a889f113d227bc3a2874d151e15943c38817147a31340048a8d03762a4451f88a306322d3c1f88bff05e62b0424a8921125e1a54499812113c6001c50682130e7605ac5258889134613a20ddc70716a227bc54785650f0e205c51e8c4d008a00242348695169e1a943518c410d72151c4e782db05aa0b2c69f84b905e60584274895f01a626d2093ca8d151e017c18781930a7601142ab80090f0e22cc40b82ef1ebe388c23e8707189a1fdc51e8abf12be2efc5d78a610392248409341b58d4a2afc326417b92961a843448c5f1b21059e350894b0e1e26dc3888abf124d050614586a10d361bd2085c00919de2c7206cc5650916239c291816b07c2072c0c88da881a318e41b3407b98c6020a02cc39506662d1a004c33f150a002474a8a8e801322cc54289c900b20344004805901b2280446288c307c62322004c00918e201ea06cc0590f262a1403d819303ea14d406c8a910e0e2a3c248881712be1de451e8df281b301ec06c8a85151a002402c8793146222b4694868315ae125418d863d1ac503662b9807a81a31e4c40c87071131028e0538b028013059c00480590f1a028c02c8025169d028e051818e801303645488a8d00b2295403d81930f262a140fa810b165225b438388731926279c0688863001239e40a040d180b201ec0c9879314aa0364548896d1b062a14649840d03ea2a34068817b00b21c1c01283fa82f705ec0c7414188ba298a068cbfd01a1042e02c87930216206438388988217036403d805900722a140c981f5036a114c0a0818f021619a20dac07b00b200e406c8a91151a29543c9896d031e360c0bd40d980b21e32051c05918de2a14548846900f614ec0c98a550f2625b408581f505a2324c2dd83d703760364051417b952201ec542819303ea14d402c8cd70e0e042c2e2840d082e05ec0658cbd151d05ee3c985c50f562e8473c8af909ca028416b83430d61059e40c80590f261c1c44c4141952211741b48a6280b32f1402c413d86e6228202cc13d00f62a4c2ea8193150a016429d8a93030e1cfc250820c827b2a3c542813d00f62a4c1768a8d0baa155c0c985f30a6a2ca46778a91126e06d424884ad02ce052c2778ab109ea26c418d80a1019623e209eca8f15260e5c548807b0c0204f45468937036904f65468a91150a01ec4ca89370f0e21a41fe813d0b1e0504250413d85da124402f807b0aae14941b88a8501960c6c0c981f50a6a2e442fa85fb0baa20142038c3f17f205ec09e80ad197a2ac40928af90e62052c45f8c23051e037c4438c0919e2266c16a8ea887fb01ec3008929115e22ac7434397952601ec542819303ea0ff4065839687fb1c1c40b8b18872f175414384df0d7a379c1cb43cb8a7216aa0dac6870f0e1d5c0da8c868723) (ReplayFast.packedGroup 6 0x377c40541e583ca027a1a2cd2510150cd6050857e866701bc52e43319d9e19c42a38f45099d0c260508ef085af0b5c40a42fb9c32107411142d7816a2d8a167c9631e350b1636b862485670bb472c40df9852253406f41278efe10145e683e1054a32e41b58de9024e03aa14cc3e11a050a4e34287d7164d0a464b389f68517297c36e88170fa109ee433833102f5098620e8b1a8493326c1f08ce5018506fe5c481be844314fc26384cd0276142417c420985ee309436b8a0c83f33a3c6a741f585da175427741e38b122a3a0e7ca29118d06fe32b834a836b1e7c3ab41b19c42136c6f1419585c20e72038c5e5022601d40388224831b01843af418582aa3b2a0c0cdc1152505ee31787e482d71cc4426416792de0d120afc5450a8e357a0adcc3b11c9050638389c713d239a209ac4dd099904a620e8129152104ce6728afb100e04a476340a599ca027c6768cad193610940524129841231440ad412781fa081c6ef4121841e19da086cd191d7a107a080c93f1761037e094871c818702940618d0516ca108a06cc9cf0de626fa061cb6f014b33e46818d0b1cda3afa04fc77f0aa5026e5498a57114e20aa039c50707e5019e0b084f709dd0026261800880af2af46188bd8809b3aac3904009897a1d1a003c00900e60a2c0268073151e0024003894b11462f2c6778a7102f6059c3c78756800f015c003804d0a6a01cc00488a3165a019c6558a8d126e21a476f8ddd092a252406585b10c6a20f414381550836283c1998f4f04c21e2c1e882b3135e274404d827280cf01cc0048b2d009a33bc5474057809a01cc0ac8a8e809b0024039804d17ba2a344e48073001201344a586a100ae035443788710f22050202bc073001201345ee8a8d0d421e1c4fc881910120a4c07f8067151d013600480731146015c00f8021151e017c06180d9009a027c14c80a50196031c19a8ddd1d86121c2218a8d10de21c449d87910fde15140228347058a0bd40c88d77051e207a06cc0c3151e017c00480730f0e03640808a8d01be032c09389c881bf015c18d8491151d0366061800900e6228c06c80cb1bba32ac54640d980e600245968a8f00ae006406c40c380ae2a3c064848b0635015e0048073165a015c74a8a8e8123197c23c89e080af002403980570f0e3114547805f01be04045468545008a048460780910f92055c4da828f021a1fc406183ba8243015c0e7410d801201cc02b8a8f00be037c0808a8d000e029c1b9410194be31143c388a310d2219c76f8ddd07c612544a28949019630241f883ed13ce1b6c4e889e30d5204d206fc057151e01cc0048c450f0e037c546854b0a8a011418680a905f205440808925181e172c64f410180ae073a06fc00914be01cc622878710d2219c1f183ed13a2271c06f8945129224744f18e9d0ff63ca450c873b153e02b44448a49131a263c4dc40df90d201cc0048c4510ce0f8c1f689c713a2297c3c388a312621a941f88e1b06ae1b6c4f681010e62037c061410180e624dc24580c900be1e1c0048f29021e02b40908b270fa60e3464689e281bf1eb4506405780ae0a640b585d7151e15942918eb311ce15fc0528191037d015e039800911461e1c0808a8d151e017c2b280571dbe377424a80cb021a046c0878ab70e6202b447780df0d7504360808a8d0012015c03988a31bba032c06c8a8e80af2a3c2b28073001231143c386110192005402e848b08c604cc14b810d1892057c00d801d007e393c08d838700ae2adc2d18a81153a166c4e58af082bf2a3c06480d882671594231848b00be1844794810f015a046c08e811f05ae178c2e38a9d164e078c29f87db0af20882080c1011391043635287111d3904064008a8f00be1e1c2b285cc81af151477740c38e621fda04dc48d0e750246438886f188a311a03bc0c903f101ce19f807280af0be402b813280e701cc74a8a8e80e701cc004868d00e601dc00488b9031e00945a7407791662a3c0038a9301ae14d44ca8091152216bc01080770aa21262048ca93000e22cc54780d7152234740c9853510d200240398a5f00be1d2c1e581f50b5e1e1c25c8b4f0d4a1a8c0658c09021a00640d981011a3a064c29a8869003206cc2328091092e374c45b8abf06ae0c040ab87190b0a2ac4263809b03c60f1c0c280c28203044c080809b074a0efc295410d80e6002452f878711660be44d88003007e2f041ab88b716960e5c13d82fa820330240658a5f021e044c39880ad1b122cdc16a86db0369035e5478a911a3a21a40e7807280ef2a44167815e80e70cfc4598a91151e3474434807300ee002445c810101963be4086807311662a3c08080c900122a4468e886901ad04360c080770f2600240ca87f114ae04320c0ce79051e344a080ca91151e01cc72780771a3e0a3c248811b0e0e18aa039ca91151e347443480770f26002445c807301963be408085650bed040640f8a57021901ce5488a8f1a3a21a403b8009117204042368465028e310c49086a50d4625144a4833d1706002403b88b9000e1e4c54889f3151e017c2b28181023201340398ab7052e0a7c056824914ae28145408b2709d628ac4f183091539060638387a8821b002454780770f2622e441587b11d2a23c45934101951e01dc3c9800911722a44003810d1522001c2d788251dfa05f429f8543003e))) (q (q (ReplayFast.packedGroup 6 0x32e43d28cf918322d2430b8d0b110630a470181271d1e1b8c5cf8a3d06f61e544518c4900f2198c6f18dc7161101fe5c8849105da175431080b900fe14f40a58d6d0e7206dc05982f909c609a45578bd103da158442e407f951e12445468545008a01fc3614079951a1514022845f122e01e404c867e87af1e1c40b8707147a313451f8e6f0d12388c60e820f13e22ffc4238627092217544878e5e8797347454742db85b61a221b1ca8b102e1e1c38387f7151a2a3c4eb83631516001c546804f151e01143c3870712be205c20f87f710060d1c29d830f00fe155451e83b709223d541768ce90ab2283425d87e7091e1ec423943639722020c0a5874086c30edc39d434795161e1c3838a8d102e28f45b98a9085f7314c17d81b0840f33e46f185bf01fa081c1a3434b8daa228c50684c10f5e1a3218ccdbd14e6290213fcec50b65026e1658b1b0356314c4ab8d4f08da125c04d41279a4a3064093404f951e345c290804f15162ce461641679c4230bc2d485bb119e116c24184ad09660fca04dc4ab07e5013e45e8521151e2a2c68b87931462026c290864f151e1aa419f8d17151a275c45185450bc23004027831915fa0d2c79682cd02ce15842a7836306c2032c13f861886972a34547831915160cfc4eb87930bc2300438384910696124418889df010a1a540b18a3d06c614ba1a5c2f90a2a205c51e431995162a34290864f151e345c451854514621e4c2f08c01008a1c1c03f80ab09222bd41a58695147a38f43fb40eb9516001c6568b4918523494075894d07ae2eca027c8a315161c1c3c9837714620c644b18b35169a0f2c527873b04ce135416a88471312220436289bf1546025c33d887318be11dc1808749133a25ac02787f68d5300cc547469b9a4a17345ba8cb906d62c8c60c844683632c2470c81b08d2b2a2c40b464f951e34722d1c0cb01ed15de54588168a43160c546449f922215e46d68de285cb178417284091e722b7a1e1ca91188a24dc434870718922a54352864e80f32a3403c8355951a117c022830d1ac109a62a784f10ae9095e182825704d201840568ab2823f151445680450f2605cc5da80f30ce2047c08e84ed0ac2153c06b85a30a4231644bb8e0b07e20d5453382cd017212e207dc469008a03ec2a2849f128231f46908cf50aee0f0c53740b982a213dc05c81b684ab3b141b581ab04461a520f4c8390e06366a0d8c25503d206c234acc5300e515ee36f8c6880e73a3c27c8072822302ac0884167808a151405482cd02cd148e5f38c091bb91276577849d0a4615ea346c7b106951a2635286a31e0d108e2118d0a8d0f27542b14685815e39aa340c873015119fe320864305aa387a33bce8f09f2198a1ddca910d0203cc23583ba8ccf2a44451886f17fe211c46e86268ccb159c17685d51a6a31a446f824d1731108e5a484228ae7390448183f507c2088c2b946639c820b2c58d8572870f151408d838709710e3e1c78662862b046c18a46639c82240476281ab12ae11b41f984ab092e353c62982231b8e0fd232fce7f09f2162670c8e031c820fd458483e1036215ce0d58588836338647018a91044615cc0d887e0862b01041bc8c8e85770c5415d46578ed21d72296c8f10a59192633e88411bf209ca1a1c6f313aa29ec32489bc84ab380c1b58b091c062a44111857306860952326c6711a91192e7338272870b14d40aa8385158519262b38631980215fa2f9cd211ce515de08d81191d9d079e54781e7040e20cc2bb8a7f0be5184e04f8cad088e184a315cc190c2d18966f388048c2f30a41ec8cad1472184e14c8b651b99183e24882ed0aaa32c419a8b028bfb15543a945f796ee181c4248df919b2269c139416b8a5e05ac5db45c7848208f45b0459f96362b742cf450b8442142a2a8c2e9010512ce2558551096504ce0998ded027b03f410385c7027917ae54780551d250486612812105ed176e0a182f880170f5400545cf9932002a2e6c4c71931172e6658b6f1aa632ba2e3c0fd09b6364a2e1c94913e916ce11185b28937126c32f458992ae314c2c445b38356314c03945899a9e11b424b857b89560fca2bcc72d0b7d154e1d88b70854b0a9466283f68aa313e475040739a9e16ac232849700e514ae4df89bd10e218ba284c789180913764be897f0cc9123646f84a0809b116c02644039896378c284826109b90136246804d08c6100c23c84f91d41149635c82c48a473a842594509883a0b2a162cc25058913760d58c5309b913be30a897108da0fcc25584f9092d030e67280c289bb353c2d5849d092e176a15dc3b1057506d60da8a8a898f0f645c58cb4895b3a94256404d9d4a0132259cea50e5d127675184ac892f3a8c026448d9d0a3a42241ce8311a911e6755860e88db3aac25944659d561492231ceab0b650fde482857a87c3185c2bd42a5920a24320ecc3e10549063639881d903190cc606b833081870fdc061428b8f0e0a2a1a5cb4106950d5e61283568887008c24e415f8a6a057a0d9c019036507260e48a8a8487090c547441f891a2a2a07fc0ff15190fde0f28ce0879728845228a1e876f27c41db43c7946a3b6a1dfc9670dae3cea1ddca91147e1dda1cec0551e2d0b1616282f6872f2a3c5c887bf0aaa237c4fe438d98be26ca1c3c2cd1b190dce4e289e910e90d2e5358884868f) (ReplayFast.packedGroup 6 0x50435186a5123a0cf40b18bb902da26cc16f830705e223d42bf82670396048c42088790e620a7454086b710f6267410c84d2828724c458c894509b21cc41508317195209cc23e86310ce20b540b1854f0ac2051418e82fd1c9a1a2a075cddd1dbe1a8c352894502c501ee545804f00961c1c03d8d47181215dc58c407b951e013c03c88a3067e3acc0a180eb151e3acc2d7833f00ee01ea0a1cddd1dbe032c24a85150285058e54587070f260cf41bb858b02d9050e2eb839909ca112a075ca8b009e012c43487070f460c4c4b383f1169d01e65a78a9101d62094065807881d72a2c027804b10d21c1c3d1831312ce0fc42bb8b1880f70bfc67d4079850e055404a8d2106e1012e545870700f602ac2ec80eb009e2a2c58c86a5151e1efc24881b1040e00cc0128c0900f2058c5f387a10f1e1e446a5820f108223ec4ca804b04e60bcc42d8527081237e410182f480f32a2c0758b19151e01ec00386a30d4a00cc60489ef0922032c19f80ab0bb226440d9899515223cc429a8079134e22ac10783b50a2e1b640e2852700c21d740ab8ab303d62ac203cc07b151e03ac4c889950f7e013c58c820700663cc44f784910362032c19f80ab0bb2012c2938d17076615f425082b70d3a050c36f8f6100f1012e5458007009e01ec0758b190d461a9429a8a8f03662a4449b89951e6200cc604802513de176425387670602065c0a58d8b07e2012c55886df10821d74129876e840f32041cb41638bb203ac548889d073216bc2f7840d0f421fdc4c8828f0a6a058c00f815108a219d451a4203884e176a0d9c07b113a02ac2ec80eb132a1efc2488c371e6228d40a182d303632c643ad80cb0a29058e0b18a9080f72a2c383807b1522228c027893701d62a2c0d885c310d2087c4338b1907e230243c78799038a1fdc1bb873b1c1d06c60198a8e80f722742ec85ef040601ec547416389721e842d78b190fee032c1478d21128214c401d836881d72a2c40b40b99b8e0fd2048c5fb0ab6174a03fc6a30d4a0fc435c884317a9013e545804f009a01fc5458007009a27bc40b87070dba1d745418a9b0f0e0cfc45982ef1ebe1fdc401809115161c1c54688b30f0e205c3fb828f151e013c4ca83b30762128451a8d76812339bc29582b501220f1203fca9318de063a03cc16b05f10136545804d009e2a4c6378793151e0bbc7af8e3109c101365478a8b0e0e013c54689a70f0e205c45987f7147a0a3c022804d0a8a2c1c05c80791b79013603f87a51a4a2a2c0038cf904d20cfc5a48c190c2e342c54688b3008a1c1c40b87870fee200c1478db10dc632b461485cd160232e45cf8c9b151e28f420f8f5f05de013c4d38e411d1e313460e86b906e600040268a8b0e0e205c3c387f7051e22cc5478a3d07f6013c5468469074e384c0d983c105860b6a026ca911c060eec0758a3f108e0dac08d81191c322e4431383e10a06047c7378dc713e22c240d886790fd2081c62986071c4217744058c2f12ae35d42778615119e1644026411f810633ac05886a681d72a4451f884706c2189a03fca8b000e32b4134833f185217345a48e8f151a2a3c1bd87070dc634940b18e7f1d6613e468e8e0318320c6403f811f1c3207b424885151b2a03ac54781631d66047c545800704d20cfc38381ed092214546ca8e1900fe0c646568d1d183228e470184f91cfe30a41ec85cf0b9a3a3c6928b75164632e41c740eb993607640758cb91b8e15ca08fc07f063209a45458007151e058c68e8a911832380c27c8e7f151a32b419f8c290b9a2d247208e8f0dc636c46928795023e2a3c0b18d1d15221e5403f83191516001c6568269067e306451c8e0309f239fc5468c290b9a0f645a48e411d1e0dec3718db11a4a2dd434d8b2319722e7c04d8de31b8e2c2208fcc9b03b232e45cf80eb06d6026c6e3834681d73b94075407f863209a4545804f134e2a3c0b18d1d15222a342a28eb3008a175c19f87070f261604518807f15161e4c5478d1d15221c1c34a8b1913161a8c624407f815607b417684910d2a01fc28a8991051e106417284bb0696047a1a3ca8f1a3a380c546854506f636c46f18b0901d6055439c431980662a3a0b1ca8b151a2a3c3838319068e1a5458c86a309220bb45c88e6f0ace19940b186b2869737e463c42e59a660b921a3c347147e2a340228a8b0e0e013c1cc81ed0d2a2c6435186a50f0e257c3338c1c868f013c1cc8a908633013c5478555132a1232134c3ab009d01e657287bd00f107b654580cb102e2c62093c28f0fed026674784f9093901fe54587930d2a1fda03cc2d5070e3402027ca8f15161e1c1778f5f01322a2c0038f5f0f0e0bbc40b870716321fdc19f807913de2a845418c0900fe049c5458007009e22cc3c3870700f227bc03f8a91151a205c58c8c091e1a2a8436e87f71ebe0bbc4af8a8f147a0114187834b09220c6454886dd102e1e1c2f68a3f1c4630741078bff108e0eec1798627178e238456441279b56142473788e503ae0f143da87b7123e245424d83ce813329e468e8a9080ff347454740799516205c3c387070fee3d7c177841f163222cc4af8a8d008a2a3c1a3836307960f5c2a2807f1516001c0278a8f151a22cc02287870e0e257c40b8b19083e0bbc7af833f068e0d8c1e583d709f239fc6568db1193634940858c991602)) (q (ReplayFast.packedGroup 6 0x2e652a85e3140e01e45458b3f0172034c6758039102e1bbc60b828f05de2a140258a7313fe282405e8a8d01d60b5c40a8af7060202c45488a17126e21041408ce681d7178c52a8079151602e450380d305da32c42488e590afd02f61768491061e02f2069c49105da2f8c54680bd10e62bf428c8d7f06ce01540e840bd984219ac36140b99516281c59f85670aca2b8c43788710dde305c40b8717142d0206069850080f702ec578407994ae0bb45048a850bc6012c047828700f60eac1d88595076616045f98081184e30cc17a840f007603e4065807880f70a1c04782ed19b2315c4498079019630c461c8dd280f31254047892d151211ac5878a8c80ef30c465985811125013e6a0813b0c69001e0038a8a8097013c545800700961e1c40b807700f61c1c434833f1ebe2d3c4af87f705de032c0bd8ce30baa2a3c24882ed00f22a4449b80b9017a0eac62b8e7101d6101c21f80ad17a219c431f8bab04ae1d543ae87cf04361ebc3d8825081d702e467b40bd9c062a4454580071ebe013c383878705de05ec176833f092222cc64d83591a4a042c60187a518522d2467c8c190c26342c6568c9903b23464480886919c613e473f8e8f1c3239046e383f507c206ac4ab846d07e612ac24b8d4f18a6088c2cf8807093e048c40540b99516001c027804b0f0e205c459807700f61c1c4af8f5f05de05ec4348ce3151e01e47018a9105da0cfc2488c9b06b234940858c030f4a30a45a48cf91832184c6858cad1932076468c890109f2175473f8e8f0fee200c5a780cb083e050470c88ad067a371c3f1816d13660fd44f8863f148e33a41f0867909ea1ba425c8223024610cc4058957093e388472e8d4f092e118c1f984791d422bbc61784591c82233c52d8e5080f317545458707073201e42f88ce90a8e159c734407b80961e9467c8a8b000e349403d8d0b16920cfc315407b80ee01ec5478491132a2e44089407b9516001c02588b319360d64692810b18062d246568c9918320cfc61481d9197224043c382ef151e205c3838a3d12be3d7c03b8491132a3d540758e7f017a380c5488e1919f2013c7478ceb1de6175427c82ed172213d427b84b90172175454587871166257c29a8a91102e22b403d8301032e052c3248a16817302e427b8491197636543ea805517be1f3a05ccec50246202c05c82230866255c09886011c82314c6a78099185e38842bc8daf0576047a098ce8f02620bb42aa85d507560c8460884b10e6504c609882bb078d04c67208daf18a615e46a78dd90131048e5488bb3060617da07dc28701f5044e0758a8b000e22cc0aa8d410b620a1c03b8f550a6a205c2ea82ed0f6604d420b84a1102a2e9c38381310ab103ee0228a4080f72a2c3c382ef102e0bd45cc8001015a285c5e486d700f6096a075ca8b116614d402780bd1522212c49b80770f0e2a3c383895f10d23cbc5a789cd189a3bcc1f8878b172212dc0008a35037102f654580bd151e03ac2d7853509221e1c36e88170e0e0cfc4f7895f147a05ac6908ece81d72a2c05e8f2f009d02f603b83991516205c3c385d50e0e257c5478ceb1de602f403c407b940e354203cca3d0c4901de54580070096205c3c3804f0c3e01dc36e8a5f0bbe28341498a8b102e1e1c3838aa110b21fdc177828b0f5a18bc1ab883b17a901de03c8a8f1516001c02588b319360d6440b87870f4a33e40278cad1a4a01dc545870700f501de0a08707067e3d7c08583b712be1fdc177841f1852306464c8c0310062d240ec86171972342c480807710d21c1c67184f90c3e1e1c40b81e71cfe306451e83b702823a3c7208cf91a4220942d781bd1b5e220c075886911720cf45028bbd144a17c426c8e7281d7175424882ed01d621fc1848bb281d70d1439684031c0a228c76f821311de23c407540779522228c03b407b80f22a3c0258a8b0f0e013c0a18a8b000e012c5478995102e1e1c51e804f10d2257c690811301f620946d384b905f205f44a0830308d6011c03d8a8b0f0e0bbc7af861f102e22dc55f82090dae048c12d407b822601e40258a8b1b4e205c3c38a8f147a257c027882510d201ec2f94143952201ec76f412393560872089ca8b0f0e3d7c1778a8f183a00044ca86bc81d71f64593407b9eaa23bc4788d5080f3012c54588170f0e013c03c8a8f00962a2c30f804f06421554300899517d60f0c29a8529032e128a03cc1410e0e21a47af83b712be1fdc51e8e7105de2c6420f8ce3122e01dc17f8d210b5e0cc4023865c80ef200c40b8a910e7609cc42082090f5e1ec45a0404b809e2a2c025870700ee351c6048b190aed01de545804b067e01dc54784910156176403c804f0e0e115468b81ed10fa1a544d385151d6601ec4348a8b0e0e2c6435285d9068626442168d8f0f2101ee17284b905f2044c216805b04e6183424640779516013c03c804b067e1c1c451807b151e01dc6ee8edf01961a8c352849504f614542eb80eb151601e4027807711462a3c6ee870703961e1c4af8245047205542d88c7681d718c42b38e690a8e236c32540778e4a01e44518a8b009e012c49b821f028203ac0258a8b00f22ce42eb804f151e3acc383879306ee28c403d88a3126e087c19f81410192122c03b861102862a2c003833f00ee122c0648b390e0e1e4c1bb8a311146013c49b821f10d2) (ReplayFast.packedGroup 6 0x29c656804d1516029c40b8a5501ce01b40d98a5700f238645288a47167e178c0398a8b00f62a3c176855509223964307407b8e0e01ec3f184f70c7d01ee5458a8f05da21a44d984911606396419a40739522380c6568a8b0a3633941ea8a8f0922284473f8c1b145213e46928e4105da371c5428e8f1e4e04ec38388690d060a1c6148c190fee26cc3378b49098e111c0618e5906ca2b4c5fb806119723d341fa80730a6e2d8c03d857f024e1b7c0c68ae502d609b402389a9113620da039c7e304fe31a410b80b0809b2a346d8804d00de0dec6728b8507aa28440398a8d1516205c54782ed0aaa1c1c29b87f70f560a3c0be8f5280e73c9c6148c191692131c22380c315a632e403940b18dbe1d7a053c06d1d7501ee4568a8f05da124464e8ca710d202741ad89b30afd01a654284f702a601ec323406580ca01a44a040a396fe15ec3ac406f951a36c41bd8b3b120501b60d98a5514ae2a3c1768079167e178c037832500662d8c36f806d0a362a4417780a701463342053ca571516205c59f81b300f2146c5488a8f05da178c2488b03015a16dc1ff811f0fed01b6547806f063e01b409681b3150a2cfc0cd8281016a2a3c037830f14aa295c2f185fd09ea2a344398a8b033612440d98b3f0502205c1778537150a2d8c18f89b300da0bb40e48d9f0dde290c14786a30972029c35683010162141417b82271522025c5e586290f320aac07540b596be057c1438185146a00fc5ae40a78112029c69587bb081201546b2406f90e604b40848ce514aa2a3c0d98a8b136634940738e4114ae0bb46e38079150a2cfc2f1819b0e0e3c9c0bd828118320a1c4dc8c290efe2d24248835103ca2b4c5fb8cb91e9a01bc57e8e5306ce0154338863e80db0424672812d10e6039c72081b314aa295c54782ed1b8e01e45428b3f0bc62a2c692819b050201b47938707185226e460c8287169212445c58c6903ca0d4405a8ad317ee32e47a6806f066614f2084cb3f05de2a2c40b81b300f21c1c3fb87b90f7a07a2037cce518522e2c1a88a85169230640f28ad31972124443982ed151a36bc4308c9b02aa10c40848249159e01ca036c2ed05ae01b40378491080d066e4568a910b822a1404a88c5118631bc54581b314ae2a3c1768b3f0bc60bbc40b87050ade1fdc51e8d990dae124414781571606042411280ad07d23484208412d8366295452b8a8f05da01e42f18c6d152204b40cd80a305ad066e547812d063e06cc03c8c6d1522295c1768a85167e178c17780a313fa0c042b788290bcd028e24880a2825b06cc03c8c6d150a3c6c5c28a8c81cf039c59f8f26821306c46fa40e7951e039c1868a8d0bc6295c52a82ed037a2ab4439812d038a2a1406481b30a321b144ea814b151626cc27684e309ea02cc25c8ab1021210e453e4109951e12145d38bf900aa090a073c12d038a2a140648a8f090a06cc17680e700b61acc0df852f06da159c23f87e31519039e52b8a55025a071454781b30bc604242b3854f0ac2073c07387e30e0e2a2a073c5c5151e0bb40de8a8501921214546804d033616f45488a2d0dc20bd40a68b97176e06c4050808f0812039c6db82248213071452a8a8501922a3c52b848503660bb42f183651572396427684e30b7a04fc78e8a9103520be41dc8109016202d420481cb075d073e2b38a57025a07145428a8f090a06cc1768079167e178c1d78b2b19b2073c3f18a15151a1d0c39e41cf8e161c0c41c412d838a178c52b8a55151e0bb454280c9090a06cc2aa8321025a2ae43598e5916c616f42768a91027e3c740d482f90772042405880b508120ebc0e5c5c5146208a20e2c5e314aa2a3c29b85e314ae2a3c17681bd039e072c0e241cf836607440d98b3f115a0a040e741d1952217040e7ccc702bd072e0d98a8f18e62a1417686b3037e159c6fe89b8838b295427b81b3151e01e454285e315e218fc0ae82f500020e7c07f8dff152222d460541bf8e1a194a0dec3ad085506ce545897712f22cfc1f8817a836301d461e41a9951e12441ad8bb705f1049e54580cb151e2f3c23f833b066e1c1c0938bb482fb394c546417b9516205c09d40739cfe34e470c807282db2a4416386f082c714442ba414581ba08920a1cce51a3206fc08640739612312c1fb81ab05f601ca0a0c2870a8e2d4c4da40eb95161bec5288a47167e1ffc07585c90f8213540e7413b9a362a2a09ac53b008a06da098c53516b9048e2e08a0e823f1c1c54541139936108a085ca8b0e0e30aa03cc079151d03ae74d8a8a81a7368c60640b98b620ef203cca0701a601e443489b3151501e650380d30216129454680d30aaa2a1402580b9050e27fc504807908d611a45488b9505aa2dec5634079950a012c05c8a57151a281c0698555008a1244143807913fe28242f180eb012a2a445ca82d516f6245461d410b93662a2a075c4a510e62a342aa80eb021628540aa870d156a089c1178bfb0b020374791410b972a2e8a075ca8d069211fc0a78baf035208ba069c5e314aa0bb454280b901a619ac4ff8a071412047c2718a7302262a1401f8873050e042c0758bc701dd044e546853d0166044a08fca5500f2178c2bf41138a321cfa085c095069e2a445de8e6681d725bc5e98a8a81a712441768e5914aa01e41768ab918ba33a470440bd95161fdc521828f17a5)))) (q (q (ReplayFast.packedGroup 6 0x186a0c2ca91115a04b20c1c469151a11ac6218bd71259058e545879f102e00945214151950a0a1c1c240db81b6089a09cc47f0c590476545879f022f205c3d54111950a07dc5478995094200e4365404b80962a12080c11b180d03de5848112819f28b408040bf8236060a03dcc4f152500d601a8a8a80b3166438387a10f5500d6725803500b20134722879f05de01e202cc3ab00b21e7c40b80350e0e02fc3d54059950a0614548845d00b218041d08a3280b300d43cf804d00f6391201aca85006a033c4568a1300b1033e01a8a930c021e8447b4035950a032401a8247030a033c01a82471246230c38287ab102d033e549860109123a9c54888ab0e0a39c440b4093836e349c222408b951e1554159403583362a4c01a88170f3e01340df882a80b32a4473e8a92806b122454280c903362a4c0c285c5037a02ac0498535006a22b4518828702c619140aa828d01162a140cd8a93037a024c01a8a3102aa058c14385c500b21984112808f141d022e06782a9023a00041d480ff01da24dc04587a115ce089404b808f01ee36cc30c829d02360442045c155050e34dc055842f0c8e2fc408d8097022e1b4c11b808b046904760aa82870d2e10bc32382b7023608cc08b4111836612e207bc46f05b102c63948844811723f4209405980aa2a3a01aca851526024c2e280c9152239f4045828f103e1a8402c80350e621c1c3fb4059950a2a4c5488e7d051e207c35082850192122402c85f90bfe34dc22e853514c605440588111033902c65488a85051e0a1422e8a6302a22a4c73e881f0d42032424480590bf217fc29a8111150a2a4c73e87f70d7e02c2045ca93150a2a442e280931a6e0324244805901562a442e28a8508ba03246908a6302a219d42fc85ff072a2c1429a848901ee022c51a80b10b0a08840ce8ba50a1a1cc434540f78b8a2a14548845d0192348453181510bf217fc1ca853507be03dc20a811d18b50446398811118b5024e2e280c9145e35f45168a91050e11741ca8c8b012604e411d41bd83362a4c373818f0dbe1b5c0de8a8e837f230c46289230e0a1eaa0deca930f3e205c3838b6305de285c7388977170106ce29a81510366171428584cc836714d46d3864305aa264a084c95b0211066e0cd8f55151d066e0cd8c97031d066e64b83ab0c02066c6a885e30b2d066e3d088f6831f1e7c0268d50831b1e846a840cf8332033c599418586422a3a0bec9691bad05ae00c801f00422cc20b1ca8f090a0b8429a8155064216742aa836e817f2a2c35186a5067a1a8430080cb150a012c2d8828d0d9604b4026879f143e28a405f8601150a058c56283271b3a058c4928a8d13aa1804562832715161a8c352833d0df6270c2b3879f009a287c5118a8d0f3227c46cf8a8f0ffe122c0b5879f009a1c8c6cd8aff014d05ae41b889705da0dba05fc2871586055429a8641009e0aa427884b914fa10f421b845716521c1c05f858d153a061460980e91a4e043a05fca8b102e1fdc02580b90c022b140ff8c0d000203b41f886d71b3215643e6826504de02fa0b1ca8b0d461a9419e8b8082673394099412d945a01340964141939e050208fc11f0d32011c09841619452288c26c8d2882732e6c09c8bf482bf04e41bf4145951e12442b6411399ca044a09ec047008a3152096c79f1669049e023884e823f29d434c41139bc604f424f40a599ca0294131811282131bbc4e78f3481d702040a984c881cf2a3c1c08d7105f1038e549804d1c8902c629a81511562038c2c2407b85de01e67af833c80e7205c3cf804d0e0e01cc542804b00f501ce07385c100f2007c00d807312da258c5428adb012a13dc05b816280e7039c0398095150901ce03987070b8201e440b801f00362eb407280b7016203ac18288170dba1c1c4f7875d009a391446288c30f3e20d40bd82ef0fee247c5dd835705721c5c1368f37130602fa075c5551641039e1438a84817f0f34407880c816334bc05840b7817602dc11240798f3e007c00d8a850b821c1c1438095016a012c5d6806d05de3d7c252833d1376151c03c8ece816b1e7c40b8707009a02d4383896d11ca22940c7829b123e30aa05ac07b150a025414387070b82007c00d80e5016a258c63f8adb151a054c2a38869044a26f405d85670ae902d63cf8817150a0a1c03687070046007c00d804d192a1b1c72280b5150a21a42c18a8c816b26ec0a985831342089454682791ab21f3464286d7177501ee1778f5f0fee0cf43de883480f3151c5428a6d16a63682039c565000e01cc03d80788163163457840a787e22eec0008df1106101ee0a9879f150a001c40b8287012a01340bd82ef1b3e3d7c19e881d044a2f8413c87cd0dae1d3471589c080f3001c0398a85012a017c3cf804d050e053c0ee8079102e1c1c03d81dd029e2a1414381d305de3d7c3498ab5067a151c5dc8a8c80f7076c4e982ef1ebe2c9419e8a8d103a1f8c0728c8b0e9a215c3e64079800e02ec2e08224800f001c5424073950a0254039805f0f3e013403d85c10922385403c407b82c2157c00f801b164101e6143814f044a09e43754073950a1e7c003809510321a8403980790b8201ec0a7822504f22cba03dc25d044a053a03cc565162101ce14787f480db02fc0a2404d81ce34940368e410366371c547807914ae29545428b3f0bc6) (q (ReplayFast.packedGroup 6 0x1a8435286a303a230a47668c1919362d245ce8b8b03ca2f342ab81d90bd232e45cf81cf1516047435186a51d9a05a412441cf87e22d641808c7b07b6364c0e7868f05ea0b1c67e41cf99f2013414c8ccf1a16386420e81cf04a9087e10f8264816b2a1403d8a910b8200ec14380951516047406580f9016a103425c42698d42047203dc8cb150a2a445458207023a1a8c352807b0099099e1f8811c84cb2a441ba8a8c846f10cc11b42639a4a342a12ecaeb1379096e0fd8b86846b2a3454783fd0ca201841c8883681632a344ea80b083cf00cc5c281e7151904e6547830f02710476383811c82930a1c0a486a6818b2a346428d6a811b03ec31a408584020214062808d0b6a033c1d14221846a088423240a7814e2a12010c0210c39060e22e818284b31bdc29242578dde0b12034c069150905f6003817c82430fc4090416180360582075c0eb150904060808a8481a7034c542425387323334549425190a204ba048c29d0121093e1d58021049d09260268e44848f17440108cc2848b127c54742438c222a1211dcad317ee37aa061ccad088e030a11bcd4f12ae088424b823587e6141c01084aa80e701cc54940b5816a2a4a02cc02100b1047608e8a92809b013454941678042059a04dc021013502660108098846700842c442298042197a111c0210ced0886010846c843f0b3c5494195832a2a4a0c0c021030108760108c64843700842244219804230b210bc0211c8d084e0108714840f39f4549420580420812101c0211eb907b601088bc83d300842a041e78b262a4a0edc0211c95074e01088f683a3399454941cf9af22a4a0e5c021171907260108e74838b00842a441bf8042128a0dec02119ed06d60108d4c836700846c341b180422bb20cec02111ed066e0108596831f00842cd4185804220b20bdc977152505a64618a92825f22b4549412d80421502088c9791525024e29a803f012618cc1738a34821717546ab8ecd19a5029e31d84cf01da041c0c88af8810f0a1c27b8ed103ba18ec076817d03222b3203bc5d50c7901a62f28dee806b2eb473d402592d62552010ca8b00962a1405c8069004a012c01a8a8500422a4404a85b100ee1e842ca81ff009a021c06586a30d4a0cf414381551a420894085803b014e0bd44fb82c7139a01f4339410b950a0a1c6908ae50ce22bac362408780ee1e840bd407780962a140108a91162501a65428021170a2a32012c021150a21a45c28a8c8043012c01a8a85151605a406586a30d4a0cf401085d5151e12441768025136621cc4348c0f094a2a34085812d0d8601dc1434025825e2a2c012816901961a8c3cf86a5067a0084547806909222a1408d80550a2a02fc08780ad0e6201343e286df0dae0e3435d406985da12442ea804b150a22fc6748ba70ce2165404781b1050e1eea02bc03f08350086012805709ea0084011801d010e2a2c0b486a3006a1a9419e879f0e0e2a3c171810b09da2b7c27485e30dbe044440b87f7141a09ac0348a8d121614640f1410b950a159c4d98a150fc61a0202bc087009604bc54581690d461a943cf80cb115a16c40c28a8f00ae07ec248818e80af2a2c19e8707009a205c3fb80571c7e01a413587cb041223a447d405795162a1440b8287009a12e45468ca100ae1cdc17c893b08d2025c001810b0a8a1b4a0c7ca850a2a2cc41434185951605a435180350d4a0cf42d884f7025a2a344348aeb0d89021e54581690d4600d4352833d0b62249404384f7025a2a3457586c4810f05a44928a8b0d4600d4352833d0b622a143628a8f010e008427a8aeb06a9021e54581690d4600d4352833d124a032c54284b9030a2a1425c87071372159c54786c5009616c41438aeb14fa055421d843f087a1b2c40b839300aa016c17c808f12ea021c112800119aa08220c2ca8d050e117c02b417d81720e2417a416995161e7c0bd412d951622b43ef812c82b725d465240259516009401a896d02b5058e01886b282c3006400e86c282bf0b542618ce6825f04bc545413b950a1c343798d6a825f1c1c0da4111945a258c5d840cf82be0f7203cc99512d6020c6f88340806b00d45454069809a21a403c8bb10f32058201cc5b112ea05f201ac79f019e2a141438169027622b42d885d5025e2a3440b804b131624dc01a8039060207fc0a68975044e025c0be86ef1486058c50b86a310ca21045c7892f152e280c24a88fb05e62a3c779855500d213d40734039806a16c401c8111001a080433641118b6200e44fe80110cda165409d812f151a24dc088879f102e262c45685d500020bac4348707125e285c24a86d7031e14b454c417d832e05420b4c03915ee08040ff89fd18c62a3a09dc8170072033c5488af703fe2a1410080d30dde16c41cc840d0baa1e7c5218d2f019607245478a8502223d5429b89d90922063c25c805b17bd04be5428287025e2a1401c8a730a66205c69782bb151e27f41878ceb01662d9a097c6bf0dde35aa085c8e304b2130207ac8170f9602b47ac40cf950a2a2c07a8a8b0f3e205c4c5804d019e2a2c40b879f164a04ea067ca91115a05f406786a3021503d65468a8f030a03d4192831f0d7903d65478a8b0f3e205c4c5818500e6012c2da84cb0aaa05a4143804d0e0e21a44e68f5f147a033c3688995093204bc25c82f901ea2504043878b05aa) (ReplayFast.packedGroup 6 0x1bc0258ce518321dfc1a8809f15a632b406d8a8f01760de44a680030406269c10b853905da009454284f900ea0364545806f10e6009406580d5151e2a1405d85d50d5e0c540f980a281b302ec057817280eb28e424880550202332c0a18b231e2e0d9c0658a8b086a3d3473f84d71bba01d46d8823280df2a3c05d837905da2ae46e3804b19ca1dfc1a8809f15a602bc2d8805103020534116830101b613cc2788a850176006c00e8a8f06f201040018203134e085c17680250ace158426b86871b620d34037846b08ce11c442e80a704ea2d540748cf9035229dc4588d1910de26b41318229095e0362028c0bb151e0de4176831100a212441b640db8096080c05780dd151e02ec1bc8a850082036c057813b0baa18fc34380e10a8e26f4439834d08d63c1410189a7042e16c404b80ef00a206040a684dd0991037627f80dd094103be1bc82ed09220db2070c04b01b602bc2ea863f151e02ec1bc8a850082080c4d385b101b206d406eca8f01760144188837905da12441b640d982762a144e780d91e1e158c4be8747069a11ac0af40db951e02ec1bc8a85015e0bb42d88d6b02aa1c342a284c91a4e124478b40bb809616c4057819d0406036c2ea8a8f05da2a1433880e10fbe054c11680bb01ba139c0fa895b0ace04ec06c86591e0a2d4c0db40e1833a080c06d82f90ce20b346fb40db80963052057ca85050d026e12d8cf880ef1754101863d08020fe4719407580ee010408d8087151e0c3403a4077804a0c3c5474075914602bc439896f00ee228c6ee8db11b8e2a3c4b788730202349408e804b129630a45a48c19061625ac0a6892b12720c3c38385b100de25244a2849500aa0c541bc80410236136c06d88a31bba36c46e38a8f12de21cc0808d25023a012c4a58c2916923064185896b029a24ac49c830f0e0e16c40378949128a125402a831506f2136c03a8e7f0992026c4f786c081b72d4473f84c90136244a057ca8f114637741bc8041003a006c00c834d08d6121c36140a781c2036a04dcdc719ca2e2c1a881e515a632e469c85b10f2a030c5848c4b014e39042b384d7137225ec1688e031bc6026c1118e9f133e26344098772814f0bb41b3408781962af203bc8a31df2040203ac05506f21c1c1768f1680bb0a1c0478e53023201744378871184a205c3838a3d19410176495846b161d001e1c48015000e27240aa80b9151a050403a81930262137c606881500ba1b345484075951601d44e48a8d002a00944258155028215941438869052204f44da84af117e256c5548f0b13323aa202ec8690279015e542803f0c9a1e2a00ac053150a015c547805d002a05f203aca8f00ba00540be4057951615745458057009a02d4363405780a6001c542828702aa2a4401280950b8211740b68123044a179405783df089a235a029ca8b000e2a14143815500a6015c5488025012a17040c9853502da048c1128ac303be0cb42f2807509e2047413480cb0b462adc2498b5a80af014c0978a8b016a0922029ca85000e2724546828702aa16c41c480b910d2014c04785e517ca0894057807500ae269c08588a304a222542c384950816035417580cb03760bd202bc287010e0ca449b828901de3cf45484053950a272454685b110d2073c0bd86c5150a001c4e48a8d017216c44348a8b02f6009449b8077125e1254494888b039e0a1c0aa8c09014e032c2d88a8513922a340e7886915160a1c02b8e79007e1c1c5e380531c9e14fc2a1856901e6043c0bc829f052e073454e812509d5029e33884cf05aa1e2c42280a7038206440818ca282172a440698024810f222c494892f0196131203bca85000e272454685b102f600940e780b910d22a2c6d78ce519360d641a885571a4a17a414384f91cfe269c45188ab115e0f8c44785d504063a3c03b80870f4234b417c8af90eae000c0c88c2905d60ce44468ad31d6e2e7c6e38233012a0f2415140a783ba2a1414389291812029c35182110216078402380cb050e2b9433889b10b8a133c547856500be124475741cf950a151c57580570ce105ee0c9815082db20f45424117850e00e410c83b11819044673f84f9013503964e786a50d463104437825880f712544a58514804b2a2c548807b150a012c1438025007e02545e9870700db2c4c3d08116804b2a2c5478a8500f62a44025802500da16d429880b7899602e4553402580da044403d8a91009616d45428287012a132c132886905fa004401d80b703ae03941cc802509ca124456840f9950a151c20d40e5950a00ec03d8a9104ca1c1c5428095050e032c07c81190b6a0c4c67d40b7950a00ec17e806d00f62a442da8287012a09944348707016e032c35180f919c6046467d40b78e0e0bf46154025957e24ac0a38c83004901b603d8265150a2a4405b803b00d902de548826500f6012c54280950b6a0a1c5d68201016e039426582f50e0e16d4434825d0ace27bc17484e8829f205c104406d809616d45428095050e0394434806d029e05b412e8567016e07d20b6c70d0df60702042ca910996126404282f482d3314c11b4111950a01ec54883a10096132c05c816d14360bd203dca8b00f602d60bd811104cd01ee03d8a8b01c6248c08e407b950a01ec10f85831b5e2a4454582070b82055473f8d25016a0a1c04a82651c0a390408e88690196))) (q (q (ReplayFast.packedGroup 6 0x3a02007c7a11e4d002e1f08cc50595001e0018a8b150a001c143800b10d221bc4388925184a0312005c5d5151e2a14025800701720a1c00185b11516063c00587a103fe2ab400780030b62002c1218a8b037a091c22987071a6218fc12e400f951a152c07f89a5018a011472980d7019a248c35289170d4603c462080971309002e21f843b0335001e5478003150a001c22f80c9061a002c1f5800700062a2c37d87df001e159c6fe8b50801f000c00387df15161bec007886f10e22494615400f939e2a2c7718ce88017000c542800708be0324080830d15161bec4ea8ee71cd2159c0058a8502322af4022400b99d2078a003c00315161bec54689d51cd23b9c012893710d216c454285d5037a091c127818f089e114c21f8a8f0ace22fc176812b157a011c42282d50d66370a001ca8f05da175401e8a8d005e000c4ea8a8b000e39a4773856718d219ac0b18042800f2a3c017803d151a000c4ea8a8b1cd2159c7738ce9150a1754003863f09ea012c2d88869004a24dc02884b918d21244176828702aa002c007803b018e016c329802b00e20d9c0b786710c720e0c032817514fa070c2a183d308e9002e2ea802f007a2a3400189d51cd218fc27a804b10d2009449b8a8f0ace3b9c674806f09220bb4542800b046a039c54b87c310821ca417b82bd06020602005c155050e17542d8808f12ea028411284a10d09000e01e8a8d0baa2a3c176804b0b622a1414381550172000c4e6854715d6331c27a8015009616c401e8a8d00062bac2a38155150a0a1c0178025126e21a42ea8a8f05da1244028800b006200ec0168029036e01c4338806b06d9002e01e8a8d0006273402585b10a8e331c5428aeb09ea17540178a8b097201bc6308007151e0bb402180b718d2205c70187e300161e840ff81b3147a262c0cf8a7d1aaa068c0c485610c12180a005c03d1b5e012c6728007195a002c69285e907aa00bc64d8a8b013e2b4c65c8b9f0b6217545468869004a24dc0288c291c52000c4e68547198e2a1457584f509722a3c2488155050e39040ce820317ca269c3388bb31bba015401f85cb0196021c604835f06d6043c0c48e8f0e5a16fc0d281f1022100560dc806308a22a2c01d825b011e25d45f2849100de089425082f50f422e9c177827d0002053a001c02f007a2a3443485d5151e0bb40018563111e159c6348ce902c6010a001c04b02aa2a14143802f004a00f4546893710d2175454782ed0b621244734856718d218fc27a8051004e012c01e8a8d10d2009449b8155002a1754003802f151e0bb4734863f095e159c1f68ce91d1e31a404f8ce5195a0f54692823b1b8e124454282870b62000c4d388a319b22e9c02b80551e562992001ca8509ea12e46148d25009633940038cad07aa2a2c04f8ad3197212bc012803d151a2a3c2488543050e17542d88ddd0196306453e80a500ce12bc73f803d1b5e2a3c0258a8509f20e642c784a9000602fc200823280cf04b40f681ff02de05c40bb86050c06069c0d28067013a336c67d406788f611d2013c21b033a0ec40ff81b31cae25ac013805b14ca01a406840438166001c0c0819f03f606840b8816e805f1c1c5454015950a0a1c0128e671ca9001e5478a851516005437d8006802b2a2c547805f151e12442b282ed06ce028c01e8a8d151e2a14017801509421b047738006802b00f4546806f004a2a3c24882ed0baa1594033893710d2010c0d786a5125633641c0807500ee0052021c03d151a01bc4348ce3005e16c42ea812d1be2000401e8a8d10d2009449b8051150a2a3c176856500ce00544ea8c2b01960d4c10685b10baa00f45468869004a24dc0288a8f1b8e0bb42b28067150a0d4c02140a3951e1244176856506c901de328886c80eb2a3443482af004901be01286a3115e3772028c02511621d5c3d0812c805f009401e8a8d10d20bf40178d3d03ae3d5a017c027005e0bf45478dc705da17542b28067007a2a344348025150a0d4c021805301f221da021c04b19ca30a45c58351150a2a3c74a8cf9004a00f4546849106362d2417685d50aca019c49b88691b5e16c427c8a971dce195416a884b1082212460c8e8f0c7a18ec4a7835d1cfe30944ed81e5097213c433483831a0e29dc55e8d250e620a7c14b8d1916b608ec68580bd031608cc1058076807b175454782ed0096154c0578043040207fc6f8853d0922056c02d803d0aca019c788403d8086012c5428a8b0f4207fc54785531be2016c01b80af02b61244100853d190a00f407287df08fe15aa01ec04b00862a2c40b8a8503fe2a3c2a987071be202bc0ad803d040214f42ea81550a8a06dc02d849105da1acc1b681610ace11fc33881eb17561d72021c0af0096339460c877f06a22a3c1bd85d505da39040128a8509f2085c1018e03134e02ec4a680db00a2326c0038d6b02aa1c342a28405195a2a2c69286c91a4e2b4c5fb84251972172c4808dc707ea396c03786a11e4e028c6ee80430cb636c425a8b091cfe378c152859f0356314c2d58221092e25cc0fc406f880a253421285cb0efe0d445698cb91b8e396c1fa8bf712020de401280df0922091448883671e2e167c15284d71cfe05a2028c6f3195602bc02585b100a206040a6822d09fe2a3c05d83790406269c176806f10e601d4197832b12420e7410a40759b8e) (ReplayFast.packedGroup 6 0xa1c0058119014200546e58df1186a12842f182e70986261c07a400b804a2a3c002885503fe3d5440b8491150a29cc00382f900a20b84010884b126e0514008805b0d6630344488de10ace1c1c4e682bd07021d7438d884e800b2a3c03380251eaa12440068a8514e616c400381d3001e212c49b800500962a14017400585f20b840148301002e053401b806100be001451a800a800b001449b8817151e009437783fd0b4a1d7c107856705621d943b0812110ca24bc1648039151e0e041568623113e0a9c4a840399e662a5a01bc057112204fc268850f0a260d92014ca8f05c212445428a73000e20540108011018e016c3598c0d1bc2224428e89dd0702049c42f4021986a0b0417a4015818e20fa007ca8f150a00940258a8d0a660c3c05482f9005d00265478491001a009402585b1150a07ec2d08213039602442fa8009004a0e5c797800680132a34299830f0152002417c842f0dda1084214828307ce1532004ca8d061e14cc02585b10b4207ec00380190a2a01041bc81650012029a006c04b150a00942d886a110360034521817f002a191c01083010052269c0078a8d1e060094546853303a617d42fd8a85000e2a3c1388747096a3bcc003879d13d500862d886a1103600340bf81c9009616c4350881b001a05fc54280150c8e00940e985f50bf629cc4d384a1001e2a3425f802080531a8440d817f0b620722010ca85151e016c1388b93006d003e03386a11bba003a00ac00f00ce009402586a1103600340bf81d3150a29cc0038153029a12f42618015134e30546ee8a8d097e1d1c23f8a8e802b1a8440d800d02fe16c40e4400f801a1a840108a90801b1a840258a8514e600942d8828702aa14d400a8a8514e61a8440d800d0d422a145398025151e003c439831f102a1e0c51a8301115622bc08f400f80ce0094542804b02aa29cc49b86a1050e2a3c2488093103616c40078d45001628d4526800107621efc0f48d090bc633547aa879d0f361f1c3558b42802b2a4404a84cb00da0e641128c0d0d7e10341638633018201f417c400d804a14d40258155150a0a1c2d88a8d01f635ac09a81491bee28d40cc8a4d097e128416e87a10e8e01ac00a400b950a055400381870262011c305400780ce012c54285b100ea003405c8007007218d4046810b181a2a2c0828a8d01da002c61486a104ee2a3c021881b092201643d08587149a33640a8400b80861e84545800b0e0e2302005c00700962a1400680b9022e2a2c40b80751a8205542d887a100162a3c7aa8491141a024c4c38670801700fc2c380070bea17ec0068a85009602e403a8039181a18d43d082ef1a5a2d240768001020a2a2c0278e19111a07bc0228e7f00ce39040258a85001a02e403a80070072042c64d835919ca0d442ab8d25011a36bc2f4833915a632e45cf80d31c060dac00581ab022e2a2c0148817195a33e46068001009e05543518c1906be1c142bc80711c42314c01e85a90a4e16ec04c86331542364c3f08068808b1c1c6154043800e012c542800d017201d401c8c0d0c6a04142d881c8807f012c542800d017201d40038039181a18d408285b1043900a60338053001b001c547800d0aa60c3c014853300ea012c2d88a850a3e2bfc6f880eb14e61c244ba8a37059a17ac17c402983a607fc57f81be801b2a2c546800d1522019c2d8802500520e2c5478523006500a65478028807b019c0258ce51c820a54617812907c900a604e80250096003454881590fda306404f8cad19f234946d78e03150a28e40148dc7007900a60068a9100ce00940ac8a850096339460c8cf9195a28e473f8e410efe0d442ab8daf1a4a17a404f8ad319722e7c701807706d6002c0d588170fda00a40388c53007e371c021403f804a2a340068a911e9e1bbc49b8e7f0b5221a42dd8099008a02c4410402980ce0094692804b19ca30643bf835100ee36bc546800d1c062a4403a85b1150a39fc720879511462a3c6e38159161232b404f87ed0dde0204569823b199604341b580290356021c0388c5300de0a5401f8075009616c454281fb0bb2072c10283b1146a26540aa809b1a8900fe67c88171eaa1df42488155009e3504051804b18a22e240068a91004a205c451893700ea16c45428155009e0be44ed803f03fa025c1138bd302fd028e4ca88a1119a136c00a87a110aa37c43fb82e70e3e156204dc23d0361021e0068e0300ea2a140258de3022603f426d809a80df00345488e7f00ce16a4291806e81032a140438a3880ef01dc546800d15222a2c40c869f010102765458a8d001a2a4449b80250d4220647a780810dfe1be43958322810f00345488bdd151501de5428c291692001c5458a8f001a2a440ac804b1a4a3064061400d950a025403b800d151d01de03a804b03fe13fa006c07715160094008800d13f9020603386371dfd01de545802513b229cc5424075950a0a1a038c59f04c22a42037c5bb013101a61f2816680cf2a2c0ed802480cb14d434e814b0e01018e220808280af041c09b889080a32a3429980a8808b275460485b88087386401e8b091c4231d40998c2f03aa233201ecce50b9603da018c5b1151e0e640e48c6303fe08044fe4025804a001c05a812f01c500be0478e48805b0894574822e805707ec0b5402986d60b2a013c155050e32245f840158102)) (q (ReplayFast.packedGroup 5 0xb40ab8007077e0004033804b150a00345488287002238443d082ef000a2a340078abf07e200543fc401781062a3a008c067000a2a340068a91001e2a3c00888bb0d4600543fc4011801a2a44542804b099600945478005132a126400782870022032c3528d21002e2a44542804b099600940008a730105005e0a782f7184a335436b8017063e0afa00bc04b099600944ca84990b6a01e46f880ad03d2178c6a84011804a2a145478005151a26540068a910096005c0338005151a0034548800f150a21ac49583290021005e00b8001116e21940a38084802f1c14615401180962a4426580950b6a0a1c0028763054600ec24c808507ba033c000803519aa1e84177814e801f2a1402584cb0b6a0a1c01281fb1c2208fc12081e9074a01e4547400d801a00945428a8d151e265402584cb0932025449b8287000e003c10088550aa2282c1e88763008e182a007c217001b019c0128a85000a2a3413b8a8f001a1a94065855500962654003884b11460a1c00781fb0122175c0fb8011003202241a7881505ea15442e28bcf000206141f88c250bea0df400b83ef0fe50066033804b004a07dc2eb8a8d000a2a3c13b809103f61a8c35280cb0aaa2a141438007173a1a4417c82e30e0e006411c823f047a171c08a86dd184612044ad8edd027e13ec61286b5179e169c2b840198bae0094048804b03f62a145468005000e00b411581570b5a005c240895b1dba30946cc40178aaa2d84276824b049a13f408a401191462a1454680070096023c12f802b1556171447e8b1e801b019c0028a8d004a2a3c49b88a30ff22de4006800503ee2a344518937151e121c5428a73015600444fe4015804a001410b88f111de3d540c6401183f6001c00880170762071457a8dfa801f2a34002800b00ce2a344518ddc801b00947aa804b150a29cc5468005000e23c447788db1aa21e843cd8c25042e11840008b1f012e1714031400b80ce001454780251eaa001c76f88f111de23ac6a8879b00fd00160028a8a801306b40e386a318550016012800f151e00940038005001600244b0800c801f00c4548400d9ebe27aa004c025151e00140048f55102e2a3c54289950a6a0a1c00581530046007c00d849114e617542aa867103ea057433e88151b96060435f8bed015a1e8442689970f89002e2ea8536800b2a3c2488a8514e60094002800b000a007400c8a8f004a3d5440b8491000e1bbc0ac800d151a277404582ed0aaa003a005c2870015003e43980e710ed0036547805500322a1409c83150ace195a005ca8f150a0554049400580122a3c248800d00962a1453985b1004a001c00287a103fe) (ReplayFast.packedGroup 4 0x2a2c00080030036002a000c011000200345478a91000a003c3778817147a005c2488009000d004600d800a801f0014177400d950a00040128019151d00065478a85004a26542488a9118c6055414385c1012a000401386970066007411884430026065c12f809305f20544008800c80032a140128a91050e2654248800f0b82005440b8017131600040658d21000e0e6c12980651db21a72003ca85050e2a446908817002a003c2e08095081a012417c8a5904fa2c9c3e686d71a2a001c4788182803b2a1417a839b16290006000811c8037000405a40198002079a00bc00100e50056000804c802300040ca400f8002081a006c0011ae5002e00080e280130004465400780023612002c0010ab9000e0978001950a0004546837500022a34547800500ce2a2c02e800b00062a2c38380051522001c4ad8823021221c4004400380022a340018149132a29cc384400b80022a345478003061e1554248808b16f90026003800904ad000e033800280032a2c0058a9106ea0002005c005151e0004012804b001a003c0658a85050e002c03d8eeb04b5002e005800f80ce00144518ddc801b019c00288a3128500060068a91150a012c2658287004a00447088201002e2a3c0068a9100962a1404a82870022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080040000080800010000000000000a4008000000420200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080040000080800010000000000000a4008000000420200080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080040000080800010000000000000a4008000000420200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 53, 58, 87, 98, 101, 103, 156, 175, 183, 206, 219, 235, 250] 0x4000800080040000080800010000000000000a4008000000420200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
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
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j9.mp hpred)
