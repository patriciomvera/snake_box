import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe61ac31843) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee39c6b8c7)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xe75c7250)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1bc3382f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x121892)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xde13c1780f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x102dfe260)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1d61bc3686b) (leaf 0x128649276))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xbdd742e6)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15623c45883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf5de4258)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da394668ad)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x144e82286))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdc5b124a)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xea1cc2a853)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x2bb))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10de14426)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1398c2))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xb4d62234)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1021fc3783f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe214426849) (leaf 0xee5d5254)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d632c5586b)) (.fork (leaf 0x1e61d439833) (leaf 0x13be704de))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd4da2246)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x620bc1682b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x10960b264)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xe21b43582d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11f80e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x640a813024043084)) (.fork (leaf 0x12223c46889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfcdf23e2)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xee1cc33857) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x12781e)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x17e2dc4f897)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11361f26a)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 17 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c23746d8cd)) (.fork (leaf 0xde19c31847) (leaf 0x138840))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb0d5a2b2)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x10c17b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xea5cd252)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1408d0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd0d9a244)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x105603262)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023846e8a1)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x11e80c)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x5702e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12e8ac)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ea1d439835) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023e440879)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x110e1a268)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb8d6a236)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x112a23)) (.fork (leaf 0x13224444809) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xf1ddc256)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1e61ec39853) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd85a9248)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x20230440841)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x133836)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d239c638a7)) (.fork (leaf 0xe21bc3582f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x10ca17) (leaf 0x120810)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1322240c809)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xffdf825e)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe45c1380)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1722dc5a8b3)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x115623444)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xd219c31827) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de3ac678cb)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x129822)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xced96242)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xea1541a815)) (.fork (leaf 0x1ae27c4c897) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x103e00260)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1d61bc35863) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xbfd782ee)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x85)) (.fork (leaf 0x15a2744688b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf7de825a)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xf21d439835) (leaf 0x145e84506))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdd5b324a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xde1ac33863)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1348b8)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fa3746689d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb6d66234)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x18622c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12b8a6)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e61dc39863) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd65a5348)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1622b41882d)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x10a60d264)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1da1b43584d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc758723e)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x12620c09803)) (.fork (leaf 0x14224446889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfedf625e)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x106a0b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe35bf24e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea3945a8a5)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x114621440)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xce18c23827) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xb2d5e2ba)) (leaf 0x34c3985b0ae15029c43026))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12a8a4)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d239454869)) (.fork (leaf 0xf61d439863) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x14227c1081f)) (.fork (leaf 0x1422644b889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x106e06262)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc357f2fc)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x79072)) (.fork (leaf 0x19e2444788b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xea15422815) (leaf 0xfbdf025c)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023c4748b1)) (.fork (leaf 0xf21dc39857) (leaf 0x14968b288))) (.fork (.fork (leaf 0xa213425845) (leaf 0xe05b924c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ba3344e88d)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x111e1c268)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(prev h 0 6 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21a433829) (leaf 0x126645274))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xbbd702de)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x110a1f)) (.fork (leaf 0x19226444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf3de0258)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12589a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xa213c2684b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10ce12422)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ce31c53867)) (.fork (leaf 0xde1ac3382f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xcad8e240)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa2744a893) (leaf 0x151872))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1308b0)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe65c5250)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee3cc5b8b3)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11762726c)) (leaf 0x1ba36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 19 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xee1a433863) (leaf 0x1378be))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da3ac668cb)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe7dc8250)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xcdd94242)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xba1540e815)) (.fork (leaf 0x16e2644b893) (leaf 0x152874))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1035ff260)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x11d88a)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023f460881)) (.fork (leaf 0x13a2444688b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12d8aa)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x145683504))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdcdb224a)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xf61cc2d853)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x2bf))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10e615428)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c23746689d)) (.fork (leaf 0x1ce19c23827) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb5d64234)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x12622c41803) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc214426811) (leaf 0xeedd63aa)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xee1cc31853) (leaf 0x1418d2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd5da4246)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ba2844e895) (leaf 0x185703604))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x109e0c264)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1b43582d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc658523e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16224447889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12f8ae)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfe1dc33857) (leaf 0x14c691520))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xe2dbe24e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ee35c5b897)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x113e2043e)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee19c31827) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb1d5c2b6)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1021f43a86d) (leaf 0x159eac292))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xeb5cf252)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23a472869)) (.fork (leaf 0xee1d439863) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd1d9c244)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xf616c1d81b)) (.fork (leaf 0x16e27c4b817) (leaf 0x154878))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x105e04406)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc2d7e23c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x5d03a)) (.fork (leaf 0x19a2744680d) (leaf 0x168eca592))) (.fork (.fork (leaf 0xb215422815) (leaf 0xfb5ef25c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023c4778e9)) (.fork (leaf 0xfa1d42a835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdfdb824c)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023fc4087f)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11161b268)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe21a433829) (leaf 0x125643484))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb9d6c236)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x19224444809) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12c828)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1e61cc31853) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd95ab248)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2744681d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x10c611266)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee3bc73867)) (.fork (leaf 0xe21bc2782f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xc9d8c240)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x19222424809)) (.fork (leaf 0x16a2644a893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1005f93f0)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1288a0)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3cc5a8b3)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1368bc)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xd219c23827) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1be36c6b8d3)) (leaf 0x1111a5))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe95cb252)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021c437851) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x122814)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e27c4b893) (leaf 0x153876))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x131832)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023846e8d9)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc0d7a2f2)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x87)) (.fork (leaf 0x19a2b44688b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf8dea25a)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de3ac7386f)) (.fork (leaf 0xfa1d439835) (leaf 0x146685508))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf61cc35863)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x110619268)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(bitC h 17 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13a844))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb7d68236)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee39c5b877)) (.fork (leaf 0x18624c41803) (leaf 0x14b866))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf0dda256)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf61cc31833) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa212422809) (leaf 0x124898)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ba2844e81d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x10ae0e264)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de3a473867)) (.fork (leaf 0xfa1b42682d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xc7d8830e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x18620c21803)) (.fork (leaf 0x340580a012223846010) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xff5f725e)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021e42c839) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe3dc037e)) (leaf 0x10f1bd))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x17a2ec568ab)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x114e22442)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 14 6 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ce19c31827) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x11a804)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14a864))) (.fork (.fork (leaf 0xe214427811) (leaf 0xed5d3254)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da3ac5586b)) (.fork (leaf 0xea1cc31833) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x123896)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x15a29416825)) (.fork (leaf 0x1722644a889) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1328b4)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc4581300)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x610a212422843084)) (.fork (leaf 0x19e27c4788b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfc5f13e0)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xfe1dc39867) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xda13425845) (leaf 0xe0dba24c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x17a2d44e895)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x13583a)) (leaf 0x1ea3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1d21a433849) (leaf 0x13b846))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbcd722e2)) (leaf 0x3542e8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x11e23445883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf4de2258)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdbdb024a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x2b7))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10d613424)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xde1ac2782f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc611421803) (leaf 0xcbd9031e)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xda1341680d)) (.fork (leaf 0x16a2744c895) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1025fd260)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3946a8c5)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x117e2826c)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 3 5 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xe61ac31823) (leaf 0x13783e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba36c668cb)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfe1ec3583b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xe75c738c)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xde19c2782f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xcd593242)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x7a0d40e815)) (.fork (leaf 0x13e2644b893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x102dfe3fa)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d61b435863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11d80a)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023fc60881)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12d82a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x145683286))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdc5b1360)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10e615266)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb5563234)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xee5d53a8)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf61dc39833) (leaf 0x141852))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd55a3246)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2844e895) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x10960b414)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1b43584d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x11f88e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14224447889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12f82e)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ee1dc39867) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xe25bd24e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1be35c4f897)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x113e2026a)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb155b2b4)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1021f43d86d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xeadce252)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e23a472869)) (.fork (leaf 0xf61dc3a873) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd159b244)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x105e04262)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61ec35863) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x11e88c)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x5b036)) (.fork (leaf 0x15a2744680d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xfadee25c)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x114a27)) (.fork (leaf 0xf21d42a835) (leaf 0x148689288))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdf5b736c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023f44087d)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x110e1a432)) (leaf 0x1b235469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 27 5 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x125643274))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb956b236)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15224444809) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xae15429813) (leaf 0xf25dd256)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1e61ec39833) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd8daa248)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xba15426845)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1338b6)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c53867)) (.fork (leaf 0xe21bc3382f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x120890)) (leaf 0x3642e85b0b416628849032))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x15222414809)) (.fork (leaf 0x13a2644a893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xffdf83ee)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x128820)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x17a2ec5a8b3)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x13683c)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ce1a433863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ba36c6a8d3)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1298a2)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d239c728c9)) (.fork (leaf 0x10616f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xcf597242)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x103e003fe)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023846f8a1)) (.fork (leaf 0xf61bc3584b) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xc05792f0)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7)) (.fork (leaf 0x19a2744688b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xf85e925a)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1de3ac738cf)) (.fork (leaf 0xfa1d439855) (leaf 0x146685286))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12681c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xee1cc33863)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10fe18268)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x11b806)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14624c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf05d9256)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1e61dc39833) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd212423809) (leaf 0x124818)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2844e81d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x10a60d418)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de3a4738a7)) (.fork (leaf 0xe21b42682d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc758730c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x14620c11803)) (.fork (leaf 0x1a228448889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xfedf63ea)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021e43b859) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe35bf37c)) (leaf 0x3783f0600bd1682b04e03c))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee39c5b8a7)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x114e2226a)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 14 5 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ce19c31847) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xb355f2bc)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021fc3d83f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc214427811) (leaf 0xecdd2254)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de3b47586b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x123816)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x7a0d416825)) (.fork (leaf 0x1722644b889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x107607262)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc3d802fe)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2102202402803004)) (.fork (leaf 0x19e27c4888f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xfbdf03de)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xf21dc33857) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xe05b9370)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be33c4f88f)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x111e1c436)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 0 7 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d21e434867) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbc5712e0)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1922a444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf45e1258)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdb5af24a)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xba16c2684b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x2b5))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10d613266)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xcb58f240)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x13a2340e80d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x101dfc260)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x14785e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da394668c5)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11762744c)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xd219c31847) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1be36c678cb)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23d4728b5)) (.fork (leaf 0xf61cc3585b) (leaf 0x148860))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xe7dc838e)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xce595242)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x13a2540e815)) (.fork (leaf 0x16e27c4c897) (leaf 0x1528f4))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1035ff3fc)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe37c6789f)) (.fork (leaf 0xde1ac3184b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xbf57723a)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x5)) (.fork (leaf 0x15a2444688b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xf75e725a)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e23bc738cf)) (.fork (leaf 0xf21d439855) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdcdb2362)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x20238440861)) (.fork (leaf 0x1be2844f897) (leaf 0x63e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x134838)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 20 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb6565234)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14622c41803) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12b826)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xee1cc31833) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd5da4346)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2844e88d) (leaf 0x15687c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x109e0c416)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xda1ac2682d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc6d8623e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x11620c05803)) (.fork (leaf 0x1a224447889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfe5f525e)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e634c59873)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xe2dbe37a)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1da394568a5)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11462126a)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb255d2b8)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12a824)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d239464869)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1422741081d)) (.fork (leaf 0x13225c4a889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x106605262)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xc357f23c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x73066)) (.fork (leaf 0x13e2444788b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xfb5ef3dc)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023c4778d1)) (.fork (leaf 0xf21dc39867) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdfdb836e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x17a2b44e88d)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11161b434)) (leaf 0x1ea35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d21c434867) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xba56d236)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15226444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12c8a8)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61cc31833) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd9dac248)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xee19c2b847)) (.fork (leaf 0x1ba2744681d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10ce12266)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1de39c53867)) (.fork (leaf 0xde1ac3384f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xca58d240)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16a2744a893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x130830)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x17e2ec5b8b3)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x116e2626c)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c23746d8d5)) (.fork (leaf 0xee1bc33863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3cc6b8d3)) (leaf 0x1131a5))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe9dcc252)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d239c72869)) (.fork (leaf 0x1021c428831) (leaf 0x140850))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x122894)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2023846e8d1)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc157b2f4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x4e01c)) (.fork (leaf 0x19a2744888d) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf95eb25a)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xea1cc2a835) (leaf 0x144858))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdedb624c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c440871)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x110619430)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(bitC h 17 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb8569236)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x18628c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf15db256)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1e61ec39863) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd7da8248)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xf61cc1d833)) (.fork (leaf 0x17a2744a81d) (leaf 0x15787e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x10ae0e41a)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee3a473867)) (.fork (leaf 0x1da1b42682d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x10b13f) (leaf 0xc8589310)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x12222408809)) (.fork (leaf 0x1a625c49883) (leaf 0x150870))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xff5f73ec)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14685c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe45c124e)) (leaf 0x1141bd))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1da3ac568ab)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11562326a)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 14 7 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x139842))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb4561234)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc214426849) (leaf 0xeddd4254)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1e61d439863) (leaf 0x13be70280))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd45a1246)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0xde19c17827)) (.fork (leaf 0x1722844c889) (leaf 0x1558fa))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x108e0a264)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xe21b43584d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc4d82302)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2402803004003004)) (.fork (leaf 0x19e27c4780f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfcdf225c)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3d479873)) (.fork (leaf 0xfe1dc39857) (leaf 0x14585a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xe0dba372)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ba3544e895)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1358ba)) (leaf 0x1ee3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 17 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1d21a433829) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbd5732e4)) (leaf 0x1121ab))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x15623445883) (leaf 0x14c868))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf55e3258)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdbdb035e)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb215c2a853)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10de14266)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1bc3384f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x121812)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1aa2744c895) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1025fd3f8)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe6dc638a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de39c678c7)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11862926c)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 20 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8dc4d582328a83254420e8413034d14fe2d285d08a7b133c25f453b922e259229cc95108fa145229bcd950602365a299c81f107e14ca29ac81f0a5914ce3a988048a6316a42e8452f8c6222a20d5c1ab12a114b641d88048a57255437481cb046914a63cd879d12c9149e39a89568a4b08dc4aa42338466255211ec95504ca08f2290c23d12a9147e25e89588a3b0b0415d82b689d70b2c275451b847a26bc11b451987160e1c16c4515834a2542289c6b30a0514163c789ff0f25140e3cf879905b513ee2df894e89f324bc4a944ef8fd613ba1a7c34f06a20ada277c7ed05b513b62e1894e89d70b1415b44e389c61a5a272c0ff02020b6226dc7b10f6a0b3225bc4b906970d341a582b6866f0cec19b82b6896b253c1e784b380f6035a043c94f079e021c06b44b186820cfc15b43e78f5e0f9a257c30f062a0b62255cdb71b8d0e761ce8c2a89530e7461444a1873a309a24fc39d1849126e1ce8c22860f0c1c5a04497860e2cfa247c307167912361838b3a88ff0c1c59c435386a62cca234c3531661116e1a98b2e88a70d4c596444b86a62caa1acc3591629108e1ac8b1288330d64588441786b22c3a20ac3591619103e0058b0486b70d6c55a440d86b62aca202c35b15610fee1ad8aae845b08b454a435586aa2a121fac35515050d5e1ab8a7686370d5c53a430b94ce0c2c18d8a5887e70c2c52a43f19006281c40343ef8e6621ea1f3c83510010d1e1a382b687ab17a42f5896487931c644458862874b30f439a8c3e873b307c0008c20873706844a84139929604dc09c439180f601ca029c2f300a60bea1c7ca8d01122a3a1aec59512a50d6658482e516150d4e5938b29026f254409b89530c2e255a1a4cb17133a2c62192cb43168a0c660b68950860f2cd41748b36860b2bd45798acb132e2b32005cab900160cf41ad8aef060a2a9455a8ac500160d6c1168aef060a2bc456c8adb15962b345608ab306ba2a8a182cae11536263454e400b871e0e441ad8ab7067a2aa41ac8a9906aa2a2c1a9830706320c941a48305001637146e18a1a8017002c5144305860a28da1a4c34914810c961928a4e86330c6452f4307860e29ba1a9c35314f90e4655c8ac8871f0d6c19e822d15ba2b7c5658acd15722b1455a8aa706bb2a545468987151d0c2e1858a4305be2912185c30b148d0d6e55582e715590cf61168359152d08b61ad835d067a0c6c1858a6914d6298c52b8a5914a6291c1168a4486bb0d5c53c435b86aa2a1a1acc35906ae0d4c53d435986aa2a221abca71000629ca1aaca7f05c22a021a9c307067a29b2183c319060e297218cc32506322932192c349064a28fa1a4c34906a6370c6e08a1886a7002c5134349860a28d219ec3070636296a183c319060e292a18cc325063228f2192c325067a37046df8a16867b002c5124325860a28ca18dc30706162922183c319060e28ea18cc319063636fc6de8a148637002c5114319860a28c2185c30714720c2c18c8dbb1b72284218cc00b143d0c2e1828a2c860f0c1c1858dbd1b76284a185c00b14410c1e5178305929628aa005c9471439002600489d500150c0e00489d300150c0600489d100150bfe00489cf00150bf600489c70015001e00489b1001500160028975000d0ba60028973000d0b9e0028971000d000e002896f000d0006000896d00050b96000896b00050b86000896900050b7e000896700050b6e4a6894912c10b664a5894712bd0b364a4894d12b90ade4a3894b12b50ad6005894500110ace005894300110ac6426800a855f212c00542ad8e7e001a155c73d000d0aa63838002854f188400342a58bf2000a149c59f000d0a0e2cd800685031664003427f8ade000a13ec56b000d09ee2b4800684f3159c00342778aca001a13ac563000d09ce2b0800684d3150400142638a7e000a116c53d00050896003853b0009088600385390009087e00385370009086e00385350009086600385330009081e0038531000907be001852f000107b6001852b000107ae0018529000107a600185270001079e00185250001079629080088387147c00441998a3a00220c0c51b001105f6289800882e713b4004417189d600220b3c48d0011053e1f98008829b0fc4004414b87de00220a4c2b70009051e15a8004828b0acc0024143855e00120a0c2ad000904fe1558004827b0aa40024127854e0012090c2830001047e1408000823b09fc000411b84fa000208cc27b0001042613c8008820f09cc00440fb829e0012073c14d0009038e0a580048197052400240c9828e0012063c1450009028e0a1800481430504002409f827e001204ec13d0009026e08f80008133047400040978146001204ac0a10009024e04f800481230274002407781360012038c099000901be04b800480db0254002406b81260012034c0910009019e038800080c701bc000406180da000202fc06b00010176034800080b7019c000405980c6001202bc0610009015602f800480a70174002405180b20012020c055000900f60298004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x123c24f83a51891127e3248c56891f1914632448d891a123c1d28c46891f192462a448d8c8a318a22dc45b091a0e94622448d8c92314a22dc64518c1114e229845b074a310a22dc64918a1114e3228c5e873b0e74229869b181d114e3268c1c882f12a420b869b1819105e3268c1a87f712841fd869b18150fee3268c1887eb127c1fa869b18110fd63268c1687e70fcc2478357163e116a1f9c32516950e3e1c7848d08a6105c58e438f864a2d2218dc3fb0c660e3c1fa831b07e619520bbc69f0d461a94350861f0e520b6c2ad878f0c3618820bac17502ee038c2d944b792b2138425b468580021d64397870c8d07255c342868310f501ce170807900e51a064ab84e10d01188e00086228adf0b942b7433385c201ec199807282470b940b28135024515c6170857084db198413641a581720b840478333039206922dec38313160df228bc94f0b7a277c276423992aa08d44d2823886070f0c181846309ee145a260c18d1336063a25ec9590982271425e44c392b2130c4d784bc814b0b9c05247438982256225cc4b912b11c162618958884f109c4ab46998d32254a34ac69512a51a5e34b89528d271a4c4a94007800e1c123a0c0010e191cfe17f88da8e7b220c4ab473b90fa255a180c301126d1ce600287468e6f21ec4ab47359102255a391c3030a2d036e06d894e8b7716ec4a747218b7a253a366c6cd12a91b263648954850b0004142471f85ca048a314c2e90c511c2e170807281ab03544a740df81be253a06bc0d7129d036606c894e81bb03744a7470985be00aa0d3c1a712a10ae600282b8885310a44ab44318862255a217c42f12ad10b6216895689230bfc24841a383462542032c00300c917ee17285fa8e0f0c0c49e400980122502367c6cf12a912ee25d89588e0708e44aa423b8476255228dc51b12a91b2e17085708a471b2c4aa44198d8e2552202c0090a450d5e20c840515fa2bfc57a8af3060a0d5c2028afd15e6178457a4357929e04145708ae515a22ae41ab4405880a1c0c383840515720d5c5698abb07f618cc1c783f5063619541f98a5112f6294a383c405159a2b4455c83568e072b2c5688ab906ad1666667859919a11c0640c83f08dff0b3c16982b68ddf02fc05d82b68ddb200450188068dd70cb428c83688dd3253c056810301b11b964548a051145195632a8a648c7718ec6c546bb8c763622202c40515d50e3e1c78a908c6718cc54f46b78072016417a46b59aca23346b34317991e0c5c648433b85c20cec0d246a7978e1a9c5e446b3978e1aa45e4414185e6050417a469b980a19846014691991e1e84648468f86ba1a3634889528d17253c06b898f01a91a0615084308ceb22dc30e46738a320cb41de83668ce30304285823e835306a44a8466f929e037c4bc80da8cdb25540b08247047519ae23e815708b9199e31686350599198637f89528cbf255412682348cb707540e982b68a97164c2e545438a962562207c16104690d66096825503150d4e31b863905990d2616f8542867b1eec3db82cc860f0e241c28962845b2014505880080170d2432d830706a60d54592835900162ae41168ac1081e0c1456a400b881e0c1419e8ad915da002c583465b864a2d3a1a4cb6116be196c1a48b508cb70d545908469092e108e1928b4c86ab108c32d840515da0d5419e8ada8cb72c0c2028ae915c22c0457a899915e510161aa8ad715720d5e1858abc86ab0c2c1168ac28617101432d865f06aa0d5c32a830a8cbf0e3c549465b8c662a8232aca610abe298a326cc11000e304a324cc4b000a3132322cc590ed2316a321ccfb109233f2320cd5b08de357231dcd8709a23612206cda7060636a21adcdaf001236c219ec22d158e0d6c319833d154908b6206863b071e08b231dc63315450c965a1832512aa18ec5a243a5987e0e944ab82a3187918fe09981ad035118f64a881b1008a145210bcbc7042e2f22319ca9b06ba2a72313cc89193632746478c91190626f463d41a580fa01ca0d0c32f05160d9a04fc9510342027c0d2462585b60b9c16c462385360b3c14246218f56259230fc78d0f2a156c30d82db0f4a259230dc7a30c3518764548a091149186e3d482da8c3334fc21b8d408c2f218c4fe88648c23183c35a85288c1f1adc35d85028c1b0cac19182d880a711bc029434780720cac17a434386860d1a25fc4bf12b104f61bc813d06fd182e0b0846703190c6618c863312a9134626889588bfb173c14085f98bb60b6a2fbc4e5006e036222fc45f08c6258a2fac6d90dba253c01d80d88b8317044a745f382ae17ae09581ad032117a627282d9006e03822e1c75b0ec20b322dfc0af01660ada2dbc40308020ada230c46108ca258a140c5cf0502172a2d9c4af05e916c604280d68b5f34fc4478d408b4b000c0e2816700c916864aa82650b3f054c28d442b8862267c215459d905a20e44b2459b8dbe1b222ccc7f70fe60b6a2cbcb7d1725165641d880c8b0b276c2ea45838e620b3211ac23512a915d64a881ab133e14522b9c87d13fe22022b7c6010bf515b66b782ff1ae115ae667838d19a114ae36f852a8ad30cc425e4567995a32ea2b2cd0705fa34222a9cd910aa5158e1fb84b88ac3270426045558d36254a29bc5371b35154e29b8d988a9b222444389648a97130c4d684b88a8f21fc4ab423792aa) (ReplayFast.packedGroup 6 0x23dc4a7494785b6156c2fe49458bb2161c2e8402d805a010c384494388f211722b8c58d0ae125063998884927f25540b58265046d0a7614e8284927b00cc384493b8b26172a49cc72f059901d604580748bcb17942f189648a4b255412681610a491e866548cb9198e1e8234ec5930d391c3e387874083832ddc0e08b78926f2f1c3558bc8871f32cc185ccc319a90c161858305071d24d604087ea926731bc64149319a7e22646a0405181b6014406b492f96ee06d45bc4393999e0e4c66849239a4234ca490cb9d17491abe5e386af179122ee45d88a492270a7c21341c9890a25420e3c1c703920ada3e5c8490ab614123d0c7a10f961e8c67387a50942244a352c69f0d4923964a986a111c9247e57a8af3123b043408982d88e4f1c9c3f446a58d4a259248dccc719b101d603a870a923330b41478c2e922f013442949138f5634644818d25122334dc6a3490f8e66232c3ca439987320b62482cd65090a359a481c7c10c8614dc3a684230aa6125a2d0c955049a1682480c72d0e261d02351c6a305b523fe133896291fb2e945dd48fb8d46162c34b48f98aee1b2a381c9550466268c38148f78a9e176c2e048f5916a21d22c4c5d90b121742479c959039623c626784ba91df163c365424592aa0914130851a90eb21bc43a487190e2254a476c0b1016a0ada475c8131042153238bc8c5115e22aa342c7170d0923a6233803b05e5239e05880b50ff12396309869891c7233c00448e186ba023c2e548b1916222aa46fc94f006a044c06c48dd8282236e3f5818c91b310644f686cc91af07440e782d491ab096412386cc91a7057415b48cd87c602b41db45738ae6255a317c62f0c560b3245cc02f0b61220e09481350e3d22064a780b1105121fe09481510e3d21f6174851890f7253c36c85d90afa207c27d47d58dde1f52141c283052617422b7c62b0add21e64a7857f0bb213ea43bc2db0a061ca43ca487590ce219438c860705b50ab643282ad10bd21ce36b86310da121c62c386a3037b15544f58696836f06dc0de851890df222c44682da90d706c401c84c090d326241b2485d8c6222dc456485b8e2a1a122d8c94f04aa16c242ac28b0509214e01780b502aa1c22428c29f0509213e04d8099097121364ac84cf097e19a44a9484b92b2133c0e884be9083133c03e835e907f1b44419c6f712a520a64a7825500f2035a412c1ad036214623fdc15302b2106212fc24d04be1b323fcc3ff07fa0ada3fbc1891342062a3f9c1930fd706b40d882d88fcf03043eac3e3076d10ae21589568ceb18c433a47d184aa04a40c547cf806205bc38442d585aa0b5c15b47cd8e5a1d023e5c56b19b1037e4a780df130a03623e4c94f021a020406d47c59a3e34d23b5cd1f1a61127e68a8cf3093d1d166698ce08e1b32c4662469b9962330232acc93194d19361d28c7e8c9331ac63f464598d63212320c64d0c8918ee5e68be28c672f345f4462588962eda310cba1176d187e5d08bbc87230e445c94325864a2dba2fbcb5516dd13a61928b6889372d545b4445387ea1a6c64a43f5874a192464043a5874a0fd4229849b18690e961d28c6c87eb13a41fa874517f513a6255870d17c912ae23f8655179d11fe22586411771112e22586331745112e1c8862117290e461c8847f16fd0e46192844b16d50cae170801309620e42192c415064a2d5a191c01d0036253c05685f68057003c00682df00961474015427186561e9c3d683230c4909be138826e827713a409d430b86161daa1c7c30b15ca0e3c30f8afa882b0c2c20a84ab15cd15b62b6863a8e8f1d1c31d47558ada1d523e0c7470ea91efe69e8d4c8f7334ec6a647b39a7a352a3d5cd3b1a951ea668d8d2a8f4b346c69447a399d612a23d0cccd19b91e766658cdc8f37333466d47999996336a3cbccad19791e4e6458c9e8f1f323464f477f991632823becc8d19411de62478c76873b2fbc1ce477797e20e723b9cbc317b11dc65e28bda8edf2e6c5d6400b80162e2a3b6c00b17111dae572841486171dac1858abe8ed72aec569435b9b3e0d6a24bcd9d06b511a66cf8da2884736746d1435586aa2dca1f9c35516e1002e1aa800b16e90d5e1f98b5886ab1dac211849708d20d5c1aa8b228ed70fcc5ae476387e62d6a1adcda106b514de6c985368c77360c31d47559b0218ea35dcd7f0d751d366be86ba8adb35642b647479aae15b230dcd550c35190e6a9861a8b6735442d944a999f212a2250ccf70941159667a85650c8634022b2c5651a191a6e63e8649874a31a2247cc3b091d123661c848c88b730dc22d46459866114a1d2c49b0c8a192461883a5188119263248c4e8c8b191462e439d98020e7220bcbff082d0fee5fe83fa8c9b2fe41fa449b8e8a126c3268bf70d36301a326c64d18291d165f0870d979619565da8641973e18ce5c8862196f611fe5b3844b864a2d4a20acaf9071d0c9630f832508fe112c58d8af708290c961928b468c3f2b8c255cabb159d0c6e529831a881b294418d435b89560d6c2068dac86b70d6c6da44ab8956187c2068daa8c3f0d6c6d9456d8ada35b43208d628adb15b46bb461b8c3635ac3208d608c3715b46ba45b38b6635a43208d5e8b6715b46b944a98952190c68244a98aca3442250c4a10c86340a250c5651a1d127e24f864319fd127e2b28d0a891f))) (q (ReplayFast.packedGroup 6 0x1f2a480c751120123de32c857b0d95220e0a888828f9f0b2c3e7432b801a0caa1fcc04911ed0a761fe829c853f0b141fc829e91df1f1c47749919a7e350430c8a3491b326444aa462b91b225522ffc6570bfe18ac2fd485b8f6e216a2fbc6410bed2a5e33086f70a352a5640c88069317262c4a94a938ece1d941664a9182ce258a547c9590b6e12ea546c3f712ad2a2e67384a0951301343844a8788da1c8a120c24b0482258a542c0c5056d180e30185fa9507255c445872b0e752a063d8873114b129fe4ac850b097d29f628588008a8b15141a443e587ca0eda53dc0b9017a0ada3b1c7630f4926f66338c6e91ef02a40aa88f6865326f4194896294f304a42584a7780d201b4100466f929e01fc3374a758ece1d945344a7391962172538ccd514df2714671856494db1b7c530489391263502049c091012e0802038c07101260802535c6310dbe1b44534c6650cc60b32533c021003e247c4ce894e93330a3c43149739a3a348469c87bf0f8214dc4b985530e9a26643214a658eba20ec400490992121c1a531c95504b2298629189f70d91297e3ae880094bb0a3c3a04329991e0ca46484a5b8f1231ea388c7110e81296638a8740937b32441938c8e8e8b323c4de8c90893f1d1424f4a5792c611d40d9851494ab1d941a9474392b212ec4e18742944f25440b58a2694a720ec2e54a518c6e228a527c83b149b20644064a4b832625f40c84a498b0e254a523ca3d059a1d9440048f98ca6164447c43ef91960fba0afc5770ca61aca0adc15b02be0ada06dc0db129d291630488b710bd290e0a282d8948307f403b8202947f254c5d886a717762f424aec94f159a257231fc63f12a110be4a7803b04aa035209fc427027e10ba45cc94f0782253c05a88b8947b1f0c3e382cc8d671f1c2c886ca8d632f1c5e486b30d62259214ec33f05160aec14e4a3b81da037a51ccbd717622eea4c8c23b132208ca51bc2b70b7e1c222a4c549069124de49b86af05b528d621d89629467206440146b9978e1ae45e44a31849a0632517c2f713660bd2516c08f0e1528ae05380a9056d1ade0a086b705b128a64e08d248dbb1b5c36e815d1425289e23e839a917f1b6c45f8706944b021450e4a23851a0b62510c9b306c5287e21e888f12ad28761e8881506c5286e15185bc936b0dfc4da837c930b0d9c4c2836085fb0bf44b24a0f83d6079c507895494331bdc3464a1787a2200a50ac6d90b0216ea509c4671411284644c800305b1283e36b862f0d91279e43089e710cd282601d818a940f04d42134a058e621d024bfc951034e25fc0d44a03825209540fe49fd879e23a206ec94f006e0f3c06e49f9879e0d7a448c03705b11ce6448873893eb1b3433081aa93e30d8c1b3807d05160ada4f6cc7b192e32643488c670c91278606b807101b114964aa850d016e1492434c32f051621a40d045f98bb217e24efc18b018e06324eec5cf13c2174a4ebc74913ab207c40240c983fa032410049d3851a0bea14fc32f053e21520a4c14905b127463ae87a0939f00cc0af818a92eb25644e7840312ea16da4e7c959099e1d0c38281cf096125d6258884a92bb0c1420a895d15c1240e267835e8f4320ec40046b592a204cc0d681a6881b10344ba8d13193a32ac64b87a086af1ad45b2895116a224bc1ab8b6d17011e8e20689028e8f10343a3476392ea1e8a24fcd1312ea127a2d9c40d0b6515964ba85648c831ad43b143a59232190218dc6b512320c6c1d28c8488b7246422d44ab8d6a0c6c2558be8891b2464246477992321de21f9c6b507e5272635a8356864b0c6c35a832486ab1ad41aa43f58d6a246418d83f48c9b0c6c35a89190c99189635a831b0c4911fe35a831b08fd114e18d86b51232114c65344e986361ad427449c786361ad42558be287231ad418d8390882b1ad418d8414860b1ad418d830488971ad418d844b17791dbe005876e8f8310343e0456d881a15b23aac40d0ea9186e206861a8c87103432147a99a261ea23d2cd130f4912864ba84a0895325d467684a8938b344c68b49c19a2634620b4c16502d20ada4dcc94f078a01424cac9550476265429046bd915e22cc4b246b98d7a1ae416d49b792ae0b6c43787290a8d149e126816103150a8e151852681b703744bb80da9363050c16c4271991e09c464849ab978e08545e449a585860b2415b49a392aa092411c499d95ea1784579438f995e15ac1c749999a8e35242d78d2f1a65265e69f88991a810c4e18d86b516ca0e42188c3110626258a4c7c8351019260e4a780d9130603722d8c94f00760f3c2d8498d8a6e1d342a9897293171a4c4f8868c930f02dc124850b047125ee447843f12ad25e645a88aa920b1b7c042894e8edb1c5442f400b8d6a1db4005892f16c5002e1f9800a8d6b2c5c0968b18881b1ad44ab890512a10c6e206803f063525d667883d119dd25ce6d2835a92e31634365496f82c211dc22e496d929e02cc126802f01ad25ae4ab82a108ee109a44cc899112e0b6a4b4c16b02da22921ecc3d9076d16864aa80ab0b41259e1ae859306f9258642488370705121624284791155257e14c83870b79257657a810515e5256e1e083b6929b0a841ef838291f723ec4a9404b809623de017870884eb174413a85ca8a9f253c2ed854f11ee252e4ee8720929317742ef896491ef) (q (ReplayFast.packedGroup 6 0x22b45398419149e22d405b814d007e20643fe857f033e15ca3a0c9551542091c0e5823b0cc220ec2664623843608842b944cd928a251a0cfc21b128d0666450844d153e254c0cc8aa10c7218dc19e87408333072422684490a86107c23e895912a624b458e84d9114206642278451033e2a7c4a988a10c7218dc19e8740833f255412381cb047612ec1218661033e133443f883f050a0a8c3a686230a06292455d4b1d8432087c2b947418e820d4c2b8c5790ae11d0638a872f0e812af612c86df11312aee110821f0bf217544ed894495732f1c1088bc893c7278c2ea4559952620dc40645458ab20d4c2a282cc8ae7255c437873d0ae61ca430982da8e3f04a438f4a9f889a11240e688f0952b0d142a14a9192560fba1cfc6130ae5053617984c1078606bc4ac82f3073e12ec25c84c903320532478c959067223c2527c75d149d090e121895488a7114c32a479192ae2c74166474d8f22276c3ca42438486098411d46898f4e0b6a343c6890d0e1cda17bc74d0aa5053617982f7029a2a42311c4490882113c0e483af107e0e8c142862305f61d7415181671076258c193879492e71ebc41b8a948cd32a7c4b9440d95762a7c20643138cd22ae418947a3953e1e8a32acabb0ca90c6e3348ab9157a0c6a255cab90cd212aa3cbcabb0f2d159e55d8566864b2ae41924453957219a42294625957219a4312447f957219a423f44e9957213a24e3cab90cd2271a1c8cab90cd20e42182cab90609165e3348596889719a455c844a8edf19a43b7400b8cd2002c5cd8bae8a6f2a7c29b4553953e154a594cabb19512c9e3348b98964b19a45cb4647957632aa0c5c03f0c8e062a591c251035e0642590c35311592c5e3ae8b16963f1bdc2fc85858b0a174258ec6150e6d1846421855d0f1914a64ab892b0e661cf2289c6110a2614a258dc5f90b891a8e35086a29633206440140bf806602fa58bc819131d2c564218589128d0fd61e288e8875b19a455d8ab907ea195458283ac931b2a7c3aa898c913304ac52580e3040520ce115883308310b9e50f82e711312c4e4ac8543039e0d2a430c12d10c12c465e98b9d0c412c3e45b863111492c36237818c941311bc45b8a08961720ec584c75d1009083610689628c6718cc1fd4b0790761d74116487392b202cc057822b04621fe419884e1099e13121f4c8b71151015637b864f10e500f601e80550ae9015e04a8057148504c61f4840481cf039c0658192824b04c4092871e960b1d1463d4a9f92a62a7c4ab8d8d125a363a54fcd8d09ce363a51ccbc11471276633082270d9906de0db8a9f060d085627d89d909d9084610a821105b12c0e0ac89508cd32e345c781cd839a25543348952960300e418a8a2e8ebf28a469b47598eb21d7c1664aff807e0bca469c16311a52bf6324863b8c760e9257dc69b093d2be628c833106d117c64a78081079e036a2f7caf515e617c42f7896492bb0b3451e8740882b2ae420a895c95ef0cf44014af1938a321a3a8c7510eae0b32577c6570cb20b32105c4af04160c4220ac99d08292bb62c987e895d720fc1ef8ad09547142c5514a0792ae1fe41508a0682471fe40914a018a8e280439a440f92aa091c4aa81cb081d2ba6647860d19212b9e1fd8bd117cd0236198808c95cb25540e5850b15352b8e5378d2095bf0de44df837a95bb0e3c537408d8a32257c1bf808d05b11dde1af809106cd0fee55e83fa874b2af41d24417957a105a326cabd0eed0e7655e839c87eb2af41fa4453957a19321d6cabd08a50ea61d483ad06f12b6e40f880c8e13232c45540bf817e0124384493586ce0d8c146893495b3131c2658ab28147255c15086810146109a56bc4cb0e452b564a7803501bd0186030806706f12b4e1c1806f06f12b461de832d076d149e01d8526959f1b643684ac983a20d34047807292432f5451c86a71241287e50f897b05b11eb664787ad192128464bd8a10958f13343914ac5902a1d244054a11943e2842561c07f01c110c605184309583091c52045fb8c2a17ea55fc35312aa2544123823887cf1d741f34abd97ea09645f9435586aa2d945b64abb994a0cd465141c98392232c4ab45ed8bce17b416d42378cc220cc11b4ab78aba0b3255ac59304e9287640a83d1143a050c1af44b3929e0adc47684b2852b0a54142404b82c6012a345c94f079e00ec34549fb90c227ec4324ab3836606bc4b14ab18af21b2a4f7c8ab13de228a557c50d02d608fa556cb510bee2e045c1892f16c6126a519c33d1465249e4938008955724b4270873695531bdc2e84aa792aa09242df8234954b02140fe4aa392aa092405b82348aff253c2bf85d90b8124ee421893a95432554060893e953f06e40df8518953b2f1c1088bc893130d944c483669537255411a899304752a6637b8418950b241c18047718ee22ec45df49c18ece229248cc24910fb072c11f487595c22ae418247a984fa09e42e9471d90ea21bc26889e9121a218c1e4871d05b621f41b347a58a9a25944838860895312a43d4445b89521e921fdc3fb08b50fce1f98b8486ab0d545c347a993821ea22b2c9c11a4d123e2b28cd319c912362468919091e31e251ac48d18e927162468c728acb15944e244a199d2128241fc0c31509197632e86310dae20fa388c7250e210fbe1f78956809702a402547cb87be) (ReplayFast.packedGroup 6 0x1eb432486b90c752f860a9823a8ce3054c3384bdb889a2dd2562c83515892f666648cd897af24a40cf4bcf973a2ec41d24bcd9252238a5e5c837100d1f3626b84c90979082e10582090621085e31b87cd06a508365e38bc9042e08325d6cd47142334fc5088d4097070a7425a82b6954715943344a078b7e25cc4a7454583ce151249ac3cf126920ce009800f140d1e5e0e688328247074c009812283db079c0f6464d92aa072c551448d8c9a12321cec39d09191de632687788a6f0e743bc44698a6e11a2211c5370845191e3238796964f191c65c4b258c8e32da1f9c3f3164d0d561aa8b26882f2fb420b492d97062c92273c4e712ae24b44a946eb87821baa575c2bd15d52a6654c895492fb25f44aa4b2b8a162caa5a0c97d12a91b1e363895495932d044ac45698ad22562422c97d12a91ec63d88844831711bc0c5457b975a25521e1c7bb0af502a623683c2805702a40154215842a253a500ca0112ad029e0538ac88adf198c30a856e978b18541484bc383a201e40fe4b9395ea2bcc5c9891e977b02dc37b86cc94330a4c34b429192a6164c50c428585220a1205fc2c9017d2ee64ab861515212ede0a887d0904f209c48449c782aa054415b43a5938e0e92540ca8106a502fe0aa80be8dc31b8436a854c9687351c6bd8b42976b1d744514baf8c9e1b42255cbd10c650fee25583fa942b28544a7471b916a1c6c42f465192a61854328869494bf20d448746118e6618424a2c59312ae24ac4a285d104ea21bc500873d0c261cac2fc49e384d20b324bbc83514bd08ee4aa8247039608ea2fec5f913c617f2488c799198e1d8c66c8a8b1a5a255c68e85af12211e8e3d587a28c3f165c30f455990321562185c30b09411d463a888a2831f06444bb818e86af0d5c5924aad955a2c92594cc9916511d4645a86370ea222aa5d6c6f712f92cd62858b34974731bc5c24a4394860e0a5d0c9a512792cfe1508b3e96d316f41c189671092172a59ecaf515e62da448f480f87d62cf20f6c1ed1465202e407882d10152e7e132823e9737088c20c4a998c9e2a625ccc1b100c92e5e3538bb2972b22d44544b93800a17b25c8c193025a217a3a6c7290e992e3e4ab888b0e521cf24dbc225043608844db405f80be035a5c6c75d11451b1e37b86c6966f06bc59b4b5b8aca34da59ac3df057a2cd246cc153007609345ad88d88c0719443014689991e32443d686889717156c4ee427b84f616ea5c4c4d90a3d2e1e4a88b65125e11fa43ac875082a16845654b6196a227b64a88b65125e2d823a2cb290e8a27b25c2cc8316dd2e0605b8418952b25642708a94846b25540e583ff07fa08d25bacb750ea607244bc4b7d806a064a58ec94f00760f145be8b1c96ff2fac20b4a1f9a7e287c6a04b7596ea07243ae88a316062744527894f00760f1458e87d116fb22044d2497d8c9e1b6436643c389e60f0c4be4b7b86a629a437b8418963b00ec58e4b7588de07243ae88aa94872b4c02cc05914852dce5c08b2490a326944284b71861e274a262c4c909892cf61a68b3c8ad3133c2b44235907e08d22bdc57b0ca52dbe64b8b2896d700ec5184b6985d217b25b3c3d510dd285e58e8a1705e52d8624d85968dd702143754b5f839e074415b4b5d816201d25adc19d0319194e329897096b30a5c2de42b9861e0ae259ec08f06f12bf633285708c531d2c59e46078c26223430386a10c51266e0ff899b04012aee0948b528d77165c5d3444b95c2267422546218b2e18822d9c5871575154e2d986bb0aa5195657e865496af31c46414b55992e2ca46594b53848e054c5254b4f88da258a588cba716212d361fd8ba717ce2c465d88a3f17762c425a5ccc314e12d265f383fa968f165c5d38bba82930e0c5698148968b2b2c4a78ae1133a18925a1c64313192d0626c84c9097d2cfe56984ae92fb095c56342fb85f625f417c47359166255c35e854d122a1cd2488c7ab14521e8e48887a28ce3091c0e58670967b232c4bc4ae592aa091c57242e79a7e0b9c6a04b3b87a22cca1fac3f510762cc259ccab3166f094c0c646038c2a180a3e7c4d90a850fd60a6894f089e0fd44e8460f809202a43e74349859a15741a445138c1e144a015c03100552cd61a283c5016e0eda599c8350eba202a12dc25b07ae2b1a598c8150ea62032597c2cd11ef163c47b4b2d8c921952532c0b714c92cae1a283c50fcd1d363d3874c963b0f1417946118b861842392c8430b261742387c7250e1d2c5e1a283c51199114658e84508483090411f4b078bf2145a43fc66510fd2ac64aa86310d9105360a68b0694c7091c531462393d6188a228c623099909ee13d84fa829b0534226895908a2103a548ca9112ad2a8632d84b8953f20642dd445192b20d1422847cd8b861f3243fc59115611d061a9857e88a321fc4ac81cb12a6113422487410882113c22889511286255c42d8a4f0f760d4c37b841890ff25642268449099e12ea338c2650ce11f3638a87cc908b1c543e64741889a11240e688f0829b05341a28958829b05344ab847912a115fe45a874b115905360a68950833f211400441998f5e2c5a0a6c44d0892150c20f895908a207244a9892d163a188c3a08a9f033220cc54f819912a61bdc0a680c108310536226844903321d7454f89530dee07242a1841f125a2c74220844f08a2)))) (q (q (ReplayFast.packedGroup 6 0x12bc10580831335313e4a986a50c9e06f245dc631117531363e389768e43232c3ae89ee89db145c276872101120f441af443190920f8c40244278862109a552c249099e072c55247f58396133c06447ef8fde1fd44b24c4b8e262812624c94f103e153a623c2a30e660df2143c2870529311660f8b48988726ac0dd40dd929e0a2c1468a2b05b2139406e40a192a20b643f580a112fd2f060418bc11335288e1e8851914420d9c0418a2298830c3c41d880507a2274a5fccbf905b130fe12a8aa4987b25443f582d9026625fa61dc55f0f1930e643582d880ef01dc5e04c37929e06b43f584e501b7020406d4c35904a24d2619c9550da61bc43664c3184a2080a57cc28d15f130be12c86d90d1530b64ac84e10ff2130a615c94f079e2782048c08301260da2034c09100d20dfa035c09500d60dfa57bca9315ed167e4aa824d0b3d30a615b851d184b05a45444a2194420d825e0c097144230924fbc64112a22d945b689f693ab2e944a98bc1124116063a989d489f7253c2c0881909f5309e41a875d0e661e32612c09700ee0d821f4c31907d10d262e1834898470f7c569c2a115a5308604582b6983f10543208b6d16e62c4260ecd47131b190c4c64c1b8cb21b2a60cc951035204fc3f54c17916e22925d9c949155118ce43788890ab6173a248c47f0c650e965d983a4863b0c742484c158c9e1fea0e0c00d096201f438541bb96ee2de44a881c10375304e19687d4982314644c24c0f86fe21243c6490992b214244794817929e021412a868a8b2f205c48443fb882a19045b68b730936165c5888b9d17620fea4b7c46712dd302e0e681cb0c552b163d78ac49537198454d4baf8dee2eba181c4d506052386026830c866723841994c01929e09545f34bdb8ace1e62356c6ad0601096e278825a84170c3c18a820a91ff24940cf420f84c223fa105c20f04152f46325897e978b164c4a94b07929e1b7c5834b958b9e0a044444b898dbe1b425b3c047063a0c3259cc16b0a1a11720ddc1bb05b1042e085811105b12cbe21d843712c5032e06581fa96430b64257804706191bb641b86ec958f136c5974a9b826e0e6a109c6d70d9d083e109820f05b1220e0e7888293ef24bc5b940a392ae1384051478992ae1e243c185468d271a4c34a89f712a5224e4498d3e94170d744f5c1d100e51816302888d10c513be2c984ef0e5624ac3f449a78eba29ca4b5c95709c225aa444c88711122d9a098c4df026119ae2af804f0b95118e233866a84b7118c12d454b8dee152a3e5c50901561f2a419c95709c220ca46cc3df076d1f2e0b5826512311e7e3cf87ca90a31d2c45a8b208f9f08c436447ad8db21b223bfcc7b0f261dfc6478c910f5a321c3d389c5126e19f65e884168c9b1b3433e81bc829b11bc45540538c9a05340e48053089a10323dec851056d07de0fb81e10a3d1d0620a857b159913262648b888a8f1cf44f585468c9b2f6c0a6462792a624ac5e2444f8d82228a1fac8b50e9622aa0a6c1c900a60fd40a6840c88831784070440d8f6e1eec1ebc35317190f2e01d83c501b106f60de8952829b11040a642eb8dee1332121c09305b105364ac83f50f7a254412184490f9e0532121c3f50392090c029414d88f611c44d3814d089e253c474803b07960f5c59c896284871edc3dd874084771d244a9864f180107963588ae680a7254402981e508f2302a0f2c95900a625540f285090eba228a0f2c95512b2072c1238951125e2d4443a85f716e6254c5d889c906aa2eac5df892100161dc45ef8b7f091a34b44ab805302a62d9411d8a9b0486126c0f2819d1a3a165c1fa85af16221ef43d78b491af632fc51a8ac905d6053422088d9129d0bae6a78b951152319c2378c6f11b213043138c890c9a1df4322864705d6103466f87ff11450bae647832905d62b1a3fecc9b0c8d1936565894f15c22d144ce85258c761a9c5e74327979e1894608405380a60fd4505895912aa142c3ae852c82cf1a44633405387ea1eec3db895512b2072c55f87af0f7a2b244a8815304760674130826503ca1984292895316a604ac60787ff0ffa193405483b307560e8c4bc88ab129e0bec02981670622258c193831f0f2a0b641518ad309c2139c2284c118d4e18ea607c75d107608b2606c1ad1495236646c89548a4b25444aa8153029a1104450894f107614940ce8b6a8a4b1494116470392aa075405c870298171d744514b17858e2c5a604c0050d4511a60e38aa686b711a41ad4c078db21b4232dc65b17dd30161dd83d8972f210c4a246338c662e5c1fd4c03882e1232600c83b0dee21c443bc50310ee156c2824bff83962fbe0558bee97fb0cc447943e5815a0f925fdca35190d2fe601a84c08943335c250425d84ba2b5a516c4030b6e0d2c5164bf786ba2b7a157c2af0b952e7e41e892693cb27942aa44f989f22fa24c9c95502c2103c4c9823a96eb072c29e43f587ea2dd24dbc65b049a08fa24bc9df05b1108e21184968c47255c31189b695eb072c1238a7b173d14f6198853c95e7138458984b6947f28fc5a445ed95ea17b45794bf591e2272c5f44bf3939612ea5f8c2bd07c92fbe1268153173d2fb6182849a97d7326c5924be3868a2f8a5f4c3390a792e8e5d18cb297cf00ec1e280d697cb133c0428200959f193c5674be389c212e235ccb6f1652) (q (ReplayFast.packedGroup 6 0x7f409680250fba1c6a276c28d0b321da401488ab089e026c0c584ec8b330a341de85f9162a1b0c35f861d09da11bc57f42a78d821b92020c0c3018a1fe4118822b09f20b64020813707dd0106113822b045e08c44a880c3018a1fe42db84f9000601042cc82a70b1f030c06287f912ae0304090858f10dd1666361853f1151163e41b8588854f255c02087330e7901060e4804080cf255c395888b0e7a072402040258136019c01280c1017a02e453d800112b21fe42db8957189a0292012c02512b102961a98b8880ef024c04180770149019e41b81210b021d4c4ac80c5018620fc56d85b700021f1c1a98ca6804b0484118822b004a031406187f90b6e255c27c859911962e2439983ef0d861cf41538b14804b00941e88b0a804b133c012806700ba2884033823104560dc425f4025813608c411580290b1e0b7c0128331099e20dc362828f0eba31345c7868d1772254a362c2f3088611bc626861d0c6e291a2c7c09b099e08c425882b70b6e1fe4000811b18ca255c4c480890b1e23bc1b8884c8b1f0d4c5c4453f88de22dc435430f861e31e2069c8370d861b1431b8a47147a163c477853f1795033e0908059016602dc05780d3019e25644b984cf154a026c15b834b18c9048602c894f12b2048404d8aa48243253c05980af12b20adc090811b19521ebc04284cf13f132a6532894e994b02142678c649063026c10145df8bbe20c42e8405980b2193c4a94ca38abe07241cd4a0d90ce27a44314803900a2834401405980b2253c05b80b3015e328c4ac87f9194a2e244ab4ca78ea622d44524ca58c6e18e451e89d0994716dc4ac4ca1906e323c5234c95947a25da1d1c6370c05016602c8837191e254c4f2863705f718e452340598182016406180c50ff2256202cc2fb12ae01644f2895285f731b44a9405992b2323c1d783a3192a08bc10e86370c7218c452a83530ab228f43888001140a312c2fc883f051e0ba404d82fb099e01645254c9f8abe173a64ccad900b1325e14682fa833f249437d88c9033d23d62ec85db1292241c47a4c958ed20ecc41b88010f8e1f0c1a989e512a50fee49783fa9713232c5da411f8c622e22014c11f00520ada649c51914410436086808101a9318e4a881b118c5323e2bb88ee942b1d242964263929e206436c8a15175e0f0c1318c8d8c6e2bda645c75d18b52a8e5458a6f09522a8a62ac467057e2c022cdc9550c62166a518c08118a90a0616c87eb006a28c213ec2810b9e09f416d4c85986a0632489c91312ad1ae66418b6f0d723242640c74116c131fe23381ad098131f63d98c1c98f30a3417c43a187420f441f8462b8a1218aa63bc8430a951a064ab847707ee1a024c9c9550a12264a2b1c4e10ac5058e0b182cb12792d8e41d82808fdb1a9c4a9458b8b161fb43f4487586aa0fcc320887516c508ee4a9823b0dee2392018c0b300622f5a4c0c951035226040d54c7592aa193c62242138a16255431886f7042531ce31888a48427193c1094c6d8b2620dc37b85d0988b255431886c6930f072c4c341318a0204c22a3c54712ad229e46585c3114d2e3e166872d12b917c64a780ff0be12dae0a98b6a8b33255c4658b8e872716640018392984b0a641c3837c983f20ec3a48ada982b02143fa495f89c20cc44af4bf592da12c25f9c65b05ae0fe259cc2c716712fa623384eb108d2f9e238847b12c521b6696886d1a5d2f8e4aa815b0cbd2f163308bc50b952de646588a296ef0cb462b47a7883a0e6a35ccb6f0d721e9c64747b194de15ac66a475b8eb61ec2346c95917e612fa068c1370d19033606680d106bd21f6123887c957b25641fb8507152926a62af86b481b7253c27280db05b1250e2bb821487c30f84202484782ae250a10fc221043e17b2385c6af12a517162a886df0b891a3e38589530c2a1bdc34743e387c62b421f9c3f316ee0d544e48b5113522de2289c6d915790a0e2898503108e0a0a52cca5514b11ef637b8c14892312441fd434386861ef257ac15315e915663d7855886930d4c1a443918722307a5ebc01118492bce1c88c448f5b2bcc4ac454583d61512308c1e70c2107060e881c0899313244ac43cb8796253a231c7ad12a90f4e15f8462829b119c0a6425d87a609725cfcbe7129d2dd637d8b9e959f2fa44ac4a6197ea2562503cb7512b114f629e895893e72f8c4ac49e58dee2b3a3e6c7cd12b1158641f8a068913072424444b992b2158425c491793e6255234cc95313ca1a62169ca6112a90b46168891680970b4c025487f8dfa2f5a3dac7b510fd23de3da88f68247003c09143938726333a635c083144131a600e801903753126011801f03751f4601d87d094b318e41a98637067a29624fdc6f712a522c61468387131121ee43d8c4911e9214646188b08aff232c2bf46338c6627ea181c8cb10a1092e125830298732d7c4ac49e384ea0b6a152c2a513c50e662d385ce872733441c98398957b1b7c55e8c3893a70a344e9814513113196145835e98c7011c28a472392a2099431e44f789ee1c8a308c8cb0c2131862338a2e98bf133c19c835e95df255436c8aef0d91317646589ee808306a4020839a98b720ec11649f38a4627cc20c4c59953626864d081a298af020c62ac38b06c504162e581050bad1dde2338b6a80b31ddc02c836698a71bdc4688b9e98a3) (ReplayFast.packedGroup 6 0xf86151854686ff072c4aa41d7978e26ac0eb87f283c31ebc52641db83c2076c3fb42eb96da2dca15ccb7f03962f7215ac1cb17ba2d32159c307130909fe4ac833914fd094e37c86a48463008c00e82b8845f2da44a94227953e253a10ec3070a32094c0878ad482ff255437b86cc8277255c24188328273208440140f9977e2f5207ac95909c20cc426140f19006201c3e38a92812f25641988c2c80db01b404b837e81cb079c19e857081371bc436840698e520baa014c331099e2882013c02902fe009c4a780b7015e02cc11789a70eba25444ac8c8b16120cc403485b7121101a64ff80ab1155009e034809b004e256405e80b90b6e242204ec4eb10a9009e013817f005208c411589ff12a61bdc22884e70a79026e198895880d3256419883fb00d20724013895912a200a41518025045e089c10e852f04fe03d407880e501f20e041bc882509be292c0d5809b013a04e428c813b00721694032848b062a122213fc17f004e2564118822b099e0ad2055c4cf00ce14fc511406987f605fc4ac802905460094117822b044e087403482b30826232c297872f0eba2ed435f83d7100a200438b86c3116618f4409827f0156139c24a88e3189e185a055c0ab07c216f2209c02712b205fc118822b099e0ad21fdc23109d90f8604f8518856b12fc27389530dee06a2159c02702fe08c411580c1056603044ac895100520a8c0128231045e089c24a84cb07c20eac1c18379036e0d7428a855f0b961bdc4a942b3897e139c4a986f7035101a64a9817f00d2030437b817f004e08c41158acf09ce06a6465845080d301a431b8b88804f25640bf895100520a8c0128231045e08ac11384e10b1e03cc1ff8413083a157c01381a90696254c37b882516d105fe118822b02fd00a60148231045605fa08fcb0f14ea047a0bfc95712b2138429e413d8f762bf208ecb6512a22d441fd40f388261e9a077c4af061902ae07780f315bd00a628b89590d8200a4055888b1396232c39e40ab846208ac29e4069845a20643b3833d100d00a636089590a2e08bc11386e502fe223401482b3056a1bcc2f1895300d2125425289cb0e3604744a886f3004a08bc1158227043a02ac07a80f101f2253c0d586d5036a06b40d880070e561a7c354883114f504765ca85d1194629242c686870e6e21bc30a82771526113c0034069844e08ac01289590dca05fc01486f30566178c4a98517045e08742e480ab01ea03c407c894f06621b5409e837906fe25440d5811d14f6026c0da87eb000e01a404b869f0409172611389590dca05fc01486f30566178c4a982b5111a1b0428b822f172a17442c3858d10de1c6c300855704ee328c3438791000e1d94227417f92b21b044658517045e089c39e888510e60ffc1fe894f14f618044a986130bf100a628b86c10dca232c4468959045e08744a8871b0a5e172405588730e6e254c30a80290dee19942c685d104ea28644374029952622ac0a68a0916d6145c4ac86e50e361a7401d80af0166026c0bf82b70052046c1e782f28b931724465894f12a62dd44758b0a8e57047428c83808e3708bc1138449080610041cd85bf14f6157c4a785f913ba254a372c6c10a2e04dc20e88cb0e6d172646580b7129e1b0428b80c312b203143fc873d111a222c2fc80c10b9e1b942e4845112a51b9605b894f111a222c2fc80c11552254a362c86f0a8d1b062738231140d1afe465875d11551a763a989788a5f22dc29745e3856a178c44446179132288a300c413083a0e6c2af85ce8bfb146416c806914410ae628c828d0571173e4fd85ce8b331da415f88a28ac7158c4ac458f92b2138425c4517846213b65fe895885370a6c42a44438e9621da153c28b06850a4e3dd8570851300e40d8818c850b21844f3886708de1fda13cc46f08ce22a2089c11312a107f62c986f703f9085613c87948423057c1a98c0683fb31b441b829313c50096118802512b20cc4479412192a204d4089c4830735034e08980d4819f1bdc34e409189aa2a1a02ec289050901662af8137144d0106421890e804b2564267809100b201740908041043a033c3fc83f705be02f40698025139e11bc30e40cf899e024402c805d043a033c3e387c306a600940fe8443139e16da0fecb8912ad033e020897681230484020897280bb033c09087670eca02444a9405980b208ac10e805d004a07f2067c631116e22941fb89a712ad024637b8a6a80cf008c00f812b0fd62d4a020c059045e08ac10e8041099e226406180c50ff2255c1188059045613e4267821d045e254402082150046006c2db86310422048436f821d045e25440208215018603143fc8957018216dc067822701220a9c2c7886f0df61bcc033887884230094101821112a61bdc2c9856f0d2e199445340679046019a153c631042a255c30b860112a61ed4453421588de22dc2f5409185d2086c2ed80910dee254a048c5fd0abe09cc04f8b070a2e07242f586c108de22a2033c6e1104e1532020c0590456087426783390082290404d883f02360ef40484041818603143fc8231045613e4117822700820014541806705b1010606180c50ff2255c465804080cf04dc03340418082030c06287f912ae0ce426785b7042a2234500861312a5085606080c3019e0484117821d0bf213b406780590456087415382150112))) (q (q (ReplayFast.packedGroup 6 0x18121c9ca6f07263352460c951009e099404f48bf90e6126c5708acb04aa1762445cae1133a13a2443c92f16e522163bb80c71425203e27082a1101d21e62708c248ecf0cc42708b5f0ecd21de41b866a90cf25642708568907f16e411f45cb8b9609a448b47cb892a18823cfc33d0e011dd6424883501191dbe41a87c70fd11d3e41a87c71001018e5d8862080bf018c02f4305860a24b45b28bec8e831e4435d45e38ede178a395c00b0bee1dc4430887881570cc4055421d843a253a192c87306491c7e64e8b248e3b32745934647993a191a368cc9b164d0ad651a82b48d5328d46444641938a0ad2308c9c51911105e5e984168c0b2f4c5a443f387e62ea21aac355175117de1aa8baa80170d54005431386262e9a20ac4150bed126e20a8640860b0c142fb42a7802a0a9a108c64f04210a060a98280892307bc24d43ed8eb22e3a1c8c391092109ae1f6826a8a7314e44a843e5857a0f920aec15d0e3d176635489548b8b242c45f457d84ca2f12018c2c1006115160f48544852f1cac4a840fd8cc20d7407e85d483cf079c4ac424f879a093a118c297046115de2c686650d950f260f48610833b0f24013819d0b61154641b8a3d1019140e19e85948793254c32788670dae18c436440279076009a0cec32f18ce067440f8a14855328f4376419d92a20aa45a889c906aa1d04442824d0076182c0b08467016e25642848953176220fc1e4819d039608fa1e4cb3908022fcc1ab8ae10da20c143e542a9855222144ac874106722422154c88512b21d0428482c7078a02dc1978c6707ee255c19c83b71182221c5708305103e1b644a8816b0e92307c3cf82a9111621dc2bb85b70b8a00b42ec871c8553230430483c90aa21b64154874f0c0a15f4281474f8e9e1dd22bec57d1635229e3a787c31895222e3178baf12a5221e4ac88830e8121d63a4898e8e8322141978c6712a21d04443875312b2142c5b283f312a62ec441f88bb06ae2fbc3688874910f0cbc633883b0b0121d615c848c8bd3021445885e88e832b84182864106aa254c5d8883f00aa27dc5b086d10e811f2e24682b90c820d544fb87cb0a162d8443a8740910b15ec4a948838a0e2c5a43bcb6507e627dc4a982e117561f2c4308c0316222d8436b862f175d1d065888c02873b2f745b283f312a62ec441f8741073a27dc43b486796ca0fcc1ab87cb17ba0e745bf89531902219a2f1c7710bc521e65bf839c8bc7178c1ce48778da22dfa43acb5113920d544a8835717de219c570830513d921ce182864090cf2eac5d38a388a6f0fdc423432f865e2f7429b886700161f2c4a9877117522e744aa86f7108a2b3420a8c751559219e5b283f2865f0cbc4a9486192a62ec435380f890bf03fc04080e0865f0cbc4e4835512a22d944978b6d16e61f2c3bc8bb10da1113e31c844e90ab0d543e5c00b17561dc2368cbab177e2482197c32f16a21b443208355001627dc5d587710ef227544a9805517390cbe368864106aa002c5ef85370ee227dc5d5429b865e0a6a368c95910aa0c144ac8b510c62105456686df15c225443e589530dee1b443318665152622dc639485590ea215242cc4e501c121565ef883f0a6d21364aa88418dee211241fcbb112a6002c3b987710d4e2e745d4483384b2093436444d9919625e2262c24d173d11fe26c84c4874b11fc1d24831825a217a413c81f1005070600981c090472544330813718b1201e04284cf0809149642c8940880b073c50143a58a4a0e92135c26b09be13fc20246e3865a22c2003c6e3000d1fce1988c108fbb32fc1c74497851a119c24b4775903e15443ba46d39542256204dc64f0da6026a10ac2150f191e9e4a9864f0dee21c23c8c92f12a11d163a28b6e8f1f2544559815712fd1df64ac834514fd1d9e26781e68e7f1ebc599464996de2ca4582864887cb0f141f245d38de62d7a2e0c3cf18c909ce4a785c104e6174a04bc959099e025a394c2b7006630a227bc9550c621ca226ac92b15d90e5e443873e81171fac045837c872b0e5c1ca8ab2877f135412b83bf09ed1d964aa8a690d8d1cf6163850708b91cd62dc88d88a73013c29c472b82ae008c00f801b08f230f238fc4030e3d1ca653689548e372a344b545c192961702355c6ab12a51c260e4847911451bfe1e883bd16151bee4d0839a8df3234437d88fe83131d74384417582ea0622379c3cf19491b9615b86ff005e2f5a362c101006a0382360c98712a901ce0e380728d53054c11e468781fe2b0a30bca2b01c1180600e8af88bc727545bf41eb8d8a255a0f3c4bf139a147a052c1eb03ce0292129c6a504a62f322e4c4cf12b116e641d80268b4b146463582d88ae31cd4456452f802e00444ac83fd096d145e398895c849f093c27a846d15ad131e1a0884089870ffc441444f8786206457b42b58efa1e3c5828c86811b138404640e581ca2b841828aad16c20ad21bfc4c70996258a072c0e5159a10545568b61056903961ab82b516c21054565895112a603941ab82b516c210545658953089e07340e581d1134a122a072c3f916be0dfc0e681cb00021b1c24583530c6e039404283c10516317a252c255157200d40eb449b90761cbc3ac878c892b105424d448b82fe16e45854489839a26bc366444f801e005c5af441d906a275a209c62714790fee011801d1821) (ReplayFast.packedGroup 6 0x59c50246d381ee2562345c07b09d519a668e8cbf0ad6244232ec3c310b60b322e9c1cf0962174a2f6c38d14411716657856b15f50a1640e85c483b735ec3ee8a6f0aca19a207bc285129e00ec07b89a711961d740a681da8bcb0a3406d45479a7e35044498997112a179212ec46d04b909a62a188b907fa0e02115c1b10ae9088e1988519136903de4a783cf0076255c14281cd0abe1d7432e855b0446056407b83f712a61bdc12f805f0a8e284a07bc26912ae1b4c07b4223929e0f3c01d81cd0e1220cc48786fb026e04cc4a986f70f7a1b1c28a822b0362278416c80050d461a642aa835d066221e2086c10d129d03de0ac86370aba337c4e88a3d1af6254c65f8269195e0a1432e80e5129e06741ab8acd093617dc4978b5116ca125435d8a3905720ad42b3856b0f32255c3ae803b039a157c37b825f01ee2b8468e87630ad632fc6a7855b195e34bc4ab892f0abe1cd468e87630ad632fc6a78b6516a232bc6978acd04462ec45ee868b11561a543bd8c7b19222fec5f58cc719b22a2c5518a290fba1e8c4fd8d3f1a8224c463888970bda0c9a39ac57503620b9c3d18a29151633646638a0518ce22d4348869517d631ec5fd468b88de076a07bc94f0076257c34580810fd615d407b8a3a8b2f0fdc5f4454781322fa2262c223045630dc2ba426984d2254a20dc155005509a64ab8c8b081609a4205834509c213142a3863708350fd636d88b30b2d09a645a875d07ea09a44e5878714910e5e46188af072d0a162ad82848a8f253c64583c50eba00ec32783c30dee1ef402a825f098a29641518785115611bc504818d13be151c0fa8b9e8a8f0ecc1d58a4305e91316327894f0dee097c3de8c8b0d8e2e0430e84c503ea2822212ca5515010a162ae82850abe254c37b842519160df44f9442592ae151c3d3886e850b156c4a9864f050a10944a7803b0f4e1bdc02a87bd04be232c3ae8623029a0b6c0c681b50c0d0f9619c83e4850b10944a7803b079e254c3d3864f0dee21bc12f833110460a14147837e8df30fdc1e946d38672253c1e784c3010a32944a788ed1801102e23c840a884b255c212440b87ee102a134c26913811a563c0878b1155163e40089cb147914a64a9892b0b221a9434a451792ae232c29444b586ba161211dc6f912a6104c37b8593125621d411d881d1022231c627442589c214f220dc75b1405102e0ab873c86fb253c01d86f70c9e239c1ff87bd04be12d4155cba10ff10856513833d149d03ce4a989e7127221142708a068117279c10a8331127213842af89530c9e25f4603816d049e1d7404588cb06fa0fdc20d80f30a821afc13381b71166314c4ed896705550df646584e10662048c4a9864f0b1e07541118be9139e109435f838306fa22cc424835d124e0aae0bb81bc811713841988123049e16e414e82a10e520034369840b01e615041188267036e022a091c84f0245085653a86d912a6193c4f386cd125623ec472864f144e301c0af821104d2295439885170e6a232c41a82150f2a0aac16d4a7592a6279c10887c312ed292619e8b30834f157c09b81a69273255c4f3855d0ab61e9c437854792a6193c4ab88cb0746151c524893894db1924659488796da221a472c953125623923f7c7ef150929ae0a98159122d29361478a0c8e6b142c1de8339057a1cd2524c9570c461a8c2c681bc9483142c29149fb8ef61e2c4fd4a35856e25d40e0807d06de00a22f4c92f16a20cc435d8bed092a2354267806715c22b2c1e78a310bd1196632c8c8e944f195c31b8c0694332dbc38e46c9804a1b22413c753104d26ee16389ba942b25dc62687c307ad27ee64889fa8cab09c432a472f97f61cba502cc6f0e3d280e2ae8ac694032a6c39b49ff8f860d4a26dc6bb0c3d085e31b87b509b6085a4fdcc7b170927e64d281408e3f1aa438f47e7858e0ef43f342279196294201fc03b007e089a4fbc95909c20fdc38249ed816a00b24f3c6f712a5278e43588b100ce133c2d244258842109437d49cf92a2054c412857493771da446588a2920726ec59d48d188de18723f6c339077a2fc232ac7ed0ca90e4e1c98d208e5f0c5c5f545bb839a18aa26ecb9d11a1135e26e84d712c510ce1c78aa285e70bcc1478a04842b1cbc10a437f810a240a1b0c367130a0d844a7808907a21b642dd43219196309a093c023003a0fd4455846f00760a341e78b3705e20c7c1908147024e10cc240837f0fe5272e31b88a492871b644a149c38362011c032492584be0382308c861173a27522fdcc6f0c210e064ac8b5f14c10dee1bd89c307010cee16683530bf500264648925001107e64aa850b03f1023e047833a938b31c432242338cc21bdc11949ab877a304a40accb3196a2cb4657881518cd10b64ab8429139610b2404c3d1077a20224d0c8370dee2ad2065c0fb0195249e4648926898b13144a7482389a21a3214ac2b7066e0a5234ac69710461a524c7c15708ce21aa4c3cd3f112a350239ec4670e7925ae2708ad292bb1ff44a586468e3f2fac38f894b960a320a496c031056d08fe0b08247047d248625487aa8d271a5c54d869286330c640d3490f839a19845cd4415882a24b45b2849483f325540608265046507c60f881f901ad1bee37d895091ff179c2e848f390ae0fb2471c0d701c217842c248d989a212fa468c61f00c6)) (q (ReplayFast.packedGroup 6 0x19146638b6f19b2067210fc959027602ec59a89590602255c270833100b6254c4208268843b087464540e792ae04cc073842c843b256405d813b166a0c044ab80bb12b20d14270894d12a61bdc327813b04be1fec363840d0c6e2094117413b80b6254c4ac830112ae13844a78a070af503364a7857b0b7210f4227405b92a602ec180895712b204ec02d8263019a1404114895906621bdc32787fb09c202ec150848318c618fc111851906ba0e0c4b0866b07b60d0c28a40cd84c615ac657821d19be254c180895712b202ec09d805b1a3a34bc5d88b51139224bc6bd8d4f197e2f744208acd16ca0e741ab84950bee1aec4308a3f16fe0ad42b387990ec6087c131856b197e32bc5ee8b511392254c32783570bee21845bf839d125e21045668b65092a1aec51f82b50ace1e644ac8331043a337c37b830112ae02ec09d805b04be1fec68e84e10542120c5d88d7b1a9e22d416082ed084e04cc24c842d01ce25ec52680cc843f319c18b834b18de28145708cc719b22a8c545838f14522dbc69b86450f7e087c19342ed8ec62d9456683310ad632bc37b825f0ff634bc4978b51197e0d2c1e78ae106b231c438f8cc719b22a2c5148d3705da31f21acc3cf064e22c448f42c180761e5402682c11279098e645821d92a61bdc327830112ae256405d87fb09c20a8424183df068a2534279850b076a13fc1d883a912d621041ae8387043a006c35a8c3d0abe294a10ec2a1090608745b38518845f0f0c48682cd0e2a00ec3c2405b8dee193c3fd895909c202ec1508483129e098c2bd85b90a0208a41988c630c7e088c28c822f0706157c1ed851515b20a7402d8c9284c7253c131850b0af50c06219895906c20d64180443392b20d8418080bb166a16e44a9844f0b610d66465875d029a0d621b0cb5113922b2c20a85f710c2253c1808153017616e43d389530dee002c3538bb10ee6193c49789590866301c5b28caf092a1aec5dd867d091a0d84219830102a625642858b0b015606221b0c36118ce19042b384fb09562d14132887c89f716e421e8cdf195e35ec4ac8d4f140a19a42708a0686c3253c43d8753116a25e440f854f050a27a442888c910de23d4431894306c1113e37b89e5144e113a21ec3df057a2b42219c953129e279431c86f7144e1b6432783c309f60cf440c8a5506a6176c406870f0d46171c0de441b8da2252c38e430192a6256442086f714d6253c465875d06620c040a68214881b18e454c43f58d6a2c821b0c71306a50d2e4ab880f09c20a84241813b07d6013c28e841b061a1fe41a580a3167d0d0e56c8934824b0ffc092421f931a299c10f8bac85db20ec4a7803b06861bdc41d800303620a244cb82ed0b0e2d8c2e8855f0bce01921a1c2e7143e156c08689dc842b133c1a1419d997e337c64584328317195c31b84628177067405d8631171102ee10a819d12b2062c1a280bb02a60ef4465875d029a278a10ac361042a254a1b0c18b0176253c05b85b08177254c4208360811f02ec0474361831606744a7803b1196254c32788b904aa1bdc3268629074616342e1814d176e12cc58e43018746029432e418b833a1d74539819d06021d74465814d12b20cc40a98c8b0d7e019c2e4824710d6278c28c8c9313660d840fa818a87e331bc29a8c6686b30cc40a983cf13c50c064a98841033a232c5c6815912a60c043ae814d12b20cc44a785c9068709543c043018eba232c0a6864f171a103448683f50e2e056438085d507e230cc400894f1072167401d854d0d4a245418087d906b21e920cec67512b2255c2708343033a142c50342158dee279431c82148687254c2bd895912ae06744a7803b078216c412a84c31172220447384b3068506764a9819d13ca254c0ce864f0d8e009c2d8419d9a9e24bc0ac880b0eba18e431b8a33195e2564198856b16a227241ab85f710c22d9468e8cdf1762254c353800b0ee6255c6bd8cbf103a353c497815910161d7431c8637146632bc4ac83310ad62d444e483570bee21845b28d1d19be34bc4ab89530c9e1a9c5d88c7b1af632fc0ce803b079e1bdc2bd8b0b107614d401385e918ce2eec3bf867d0ace2bc43cc8763108a097c69f8d411262039c44b843d099a13940428924908b1eac4c68d471a6e28a45458cd9198e2fac39e80671089207656584950d762eec33e848d0af62c2c29a86ff18ce1dfc2b38799103a12ac5a2895f04ca019c2678c5714461fac022c0450ae9213e63d8bfb0e6921162678a22903b1d8c63d8af1195e34bc65f873518de331c6418cd915462a2c1c78a2916de34dc39e82190f7e0b9c60e480b9af62d444e483570bee21845d889530d4e002c3b98b65159a125435d8bbb0cfa12344a78d1d19be193c64586f704be202c5ee80270b61202e5a88caf129e00ec566856b1a5e31ec65f8ae7056a2fec39a8567198e1e6466c876315462a2c1c78a290e8a34dc3df898d1a8e205c69f893115c2039c5c983268fbb12bc4e182d88f47311c60745d58eba202a02dc05b0e510abe62782af0ba91e564ab813b17051e1e23983068f0b2c345c8474598e2320c3a2445382ce114a3c0c03b190912ce4a783c5051612ca093c1c9090a049c23788da8ef70e3c57146ab97921aac5e34689804600845744219840e0864344422184420894344473d8032006c574473597d6) (ReplayFast.packedGroup 6 0x172c20980d08103039c3a9882700ba0d4c4ab8803004a08a438483d10f92044c28a87eb026e0202073c753116a254c32782850d3a329c45381c91186232431c83530a5220ac2c740df87a202142678bf51439017637687c701e61bb2025c09b00b6256402f815708fa012c3a9882710060f4406f80250e46230411880db08020b3c19f805c81bf254c327810300b5034638d87e501a1026e4a9864f00b6256402f841d106a1d243a780e700be016c3a4874f0136229c181409b80be016c3a4874f050a026c4ab810d00be016c4a98ac50c9e25640ab84f1139a142423c829708ae11141fc80df026a18f40d880350cc2097c0c64135899e1d9c14587f281371d4446288cf0135039e2a586ed01ce157c07b855d0f8608ec4ab8135026e0a9438486c704521bea09ac9530dee164c32782850522155449487e10fbe1a840fe82830d4a1c6439c409b8e921d3c41a89530c9e1bb407385930dee1f0c12983530d2e026c29d4103845e1b1a06fc95700b6017c3a4874f083a193c4ac86d70c62283c3e786cf013219842ff813712fe06cc0d78183030a037c07f810309ae3062086c05f00b6254c3a4874f0c9e25643768bff01e71f0c1a986c681bb224c4c382fd1321026651e890105990206604869880f725fc0d581c91875017e4a9875d00be18dc02d8639147a20dc400405f80be193c03d86f7180d01ee645807a80bf017c5c4895680f701ec01d864f00b6256440b8c6d106e1b1c10f854b004a093c615855f01ee037c2808229022e15d43f58ad9072a0cc449a407b82a6193c363405f92b2254c02f82bf08ce00ec02d8081114218dc31c8a3d00f623e44008a1706a61e0c52e407b836a255c02f810d0c9e0a5c02782bf08ce00ec0ab8c55053a098c03d89d9024228aa040c1b512ae055c233805f0df214240868297057e00ec23c805b04c6020202fc95300be016c3ae874f0132115c1a986370c720fb43e183a1051e23a204cc05f0a1206d44ab815708ce00ec086847900b6115c13182970103193c23186c90d9e198431e807b879e17944fe405f80b61d743a7883500be03cc07b405f8422254c0da895702ae043430783f708ce211c1628231007611e406e8b3700be04d44bf81b303620b4c36e809904b2119c01d83f7079e097461784b90102135c61e8497063e0bc202fc1b512ae0fdc2338847058a0434515860f056e03740ab82310c9e118c02d803b08f20a5c0a28259051201ec3d7890300be12da0a2c64f08c600ec36786610c7a01ec3d78903105103760da895708ce043430783f7108e0b14118864f0dae2ac203dc03b079e17c4258807b01b60374178814506c904364ac805b106e06d44ab847902ae00ec233875d0662200c62d880107a2254c2a58c6d042a087c4d4855d0b5a0a240c6810d147a1b4c3f586b7092e0b9427e84f1072a1a2c1b2421580b620dc2a5821503ef03cc07b41b580b625640da82230df208bc28489170dee254a0dac223057e055c01d8467036a098c02d89590446254c1d1864f036a07dc31c8a3d113e22844a9892b009e183c233803b02ae0afc23e83cf13fa0bcc14583530462164436688010d261e0c34141f792b2088c4a981b500b6193c364860f0076055c15f83cf13fa0c3c145823103ee1b3c61b86610a71098e36b8259079e30bc04088dc8463142432d41b580b6256441b822f12a6193c2a581b50d8e142407b422f906e18dc4508639147a2002111c22300b61d743d083c91479088e32b862700b5084644f88a1042107de02d89571256193c231897d03ee057c44f835308fa013c3988a0084231e34396835283ef016c4ab8939064106d641b86f713ca057c51382fa81fb2564285821100020e02066c153004a02fc164893d0abe152a03ac3bd192d016e02d822f00ea0fdc4ac407592a601540fb805b02d608bc4ac89cd12ae088c20084030dee03342df8777036a181c11881f700b6119c293812d02d60934442803b045e100420185bf0dee273459a82bf125a2a241d187a705c20d340ea80750cb62a4c1408c41119620ec14280fd16ea18ca118c83b0462255c3ae88cb0c4609f4282423182c6196a066c94f0dee016c327822f12b227344ab8223019a08c4529858d180e232c2488352846307dc117805b139a10042018af4819b016c0fb822f12b2100420189cd0b720334394800d146903f6117805b121a0cc44f484d103ee100420185bf050a05ac4e682230dca1e9c00681d5065626dc32d88d906660d7407e836f107a0abc4448985117a2662117c22f09da07da117c05b03ee14244ac41638092058a10ec893130e0f542a341f792a607dc32786d702fd085632786f70c5507de4ac805b02ae08541fb84e1043a254c10f8a13066207da10ac959045e087402d815708ce0cc410a422f843a255c02d815712a6243432783c30746103410f86c7059a284c44e87151061088e04586d2843f193c37b825e843b253c2bd8952833b0b34317854882771e24447823080b7254c02a805a81cf20bc408880481771edc1a4405b80b62564180895709c2281c10f8cdf12b20874198856b195e254c37b864f0276097c3fd8d1d01760c044ab82a109062ec45a889c9125e35ec6a78cbf17ba21045668b65073a0d5c24a85f70d76218451f8b7f056a159c3cc8317069600ec57080e706b20bb46388c670e3e))))) (q (q (q (ReplayFast.packedGroup 6 0x6de198895502a609343c0846b0076093c122859f04ce0acc183828f126a2e420d7c04b12aa255c2708a06834720ec2664197906e2ad2073c8370f5e13ba06ec92b035d001e00380dd00962554465875d01ce065c0d181b70802100c55341b7800e22dc0c441a38096072c4aa41978a123172098c6fd107a249a073c16b07d10376003804b12aa0374284875d18b9037602584ed12a902664c1866f1121001e04c8345000e20ec3ae822c8133254c00383c30426255c270804b12aa182448688b7013214243b686670c39026602589550a5e039c2df89a2800f012c4aa895709c2084c19880dd000e120c10a88b70c120ffc1fe85bf013210240988957042a1024025895509c2084c19880dd000e0fdc30483ff07fa16fc26888230efa14040cb413190ca291421d897b086e0a3c0fe83850a32083c0238131036e068a0fec9850932092411c409981322914147833103f9065e15088b7066213844aa875d0c3a25a431a862d048a087424181b7060e0c6421a8196843b2614147886304462cbc1ed8382832f011c28c40dd89ea132c25f40998cee255c0038483054210b406e83310cc2138409b8953043a03744ab800709060a84216821507ee22dc0258955032e084c198882309ea14041ff83fd0b7e02641228133060e1464235831c843b259c33f855483fb0f3c1bf40dd92ae012c4aa821507fe0ff42df83f7116e0264124851a813305b430e400792ae085445b8609009625541ff83fd0b7e0cc43ae8969048a087c28084f50932026433b800681330ab4522828f07f60acc59e86190131001e4a98957042a07f4203840907ee1d7438b890b13de233c48385ef0096255410f84f50a020ffc1fe85bf116e25a4122848510760cc427080990c32087406e83070dea1a7c00389670aaa2f4432581a70b9907f610a89571a7e0fdc3ae8717121627bc46789070bde02660258955043e142c66f84f50a02255c10a83ff07fa16fc1fb875d116e25a41228c170c5a18d45b28c7b1a9e3474198856b195e34bc0fe8bdf0476099457088870bee1cac4308b7f024e159c042823119be1d7429a8acd09d21d0404c423198ce0f3c0148af106fe0e24147832917d608c211dc04b12aa08544ab875d116e25a41ff83fd0b7e092428d42318f361d8c3d580fd06b603cc3218d470ebe2a2c48d8cbf04471d3c1f64099947e213c3cd87630f5603f41ad80f30c86351c3af8a8b123632fc3a78098843f255c10984e10a790856109886712ad084e02581cb12a908464d283d883fb21cc2d08ae083ef353c32141f58eba2de20f8cd470c35078e68e8922837b224c4c3821d12ca1bd42c241b5919e21fa0d9c667182d06be39988350b1506ae4d28b2a83171b440c5841a833f1ff44ae818b8d2226f20c2c78d054a1cda0c1cd2f12ae351c6a48d3f1a8224c4699843f072505de24186b482bb24bc175414581e60d6a09fc6b3152502064978080826b351c1ad864301e50436690810c824f31ec3c981670c81048e66a848e82431dac6a241178aca1eca08ac5651a71044e51487b2821b28a469c4105998e1e72005c00b0ee103f66bd87c081ef35ec3aa40f39af60bda076c0890d9502ae45b80aa81d7295c4a8407b930201ea074c9b50f45039e091895881bf00345d040db802e0a9a03bca7700e201da068c18b12a9033623283be8137073c0ae408785760a6a018c00d0061017e3b0854480bb1cbc4274055882a0c4a025c05f00aa016c02589530746057c549404b80be1b644ac804b12a60174327850b02fd02061928b7280bf01544a983a30c9e012c02d86f70b2606f402f87ff1526087c329803b0cf62ef4043405f92a6016c02a805f00960e8c4ac80cd00ba142c4a9840d0c9e164c37b81bd033e20dc0bf855108261b6c33d867918361a9419d82b10e62135202ec05500b6017c4ac805d12a6193c2c986f7037a026c02588370102152a066c8af118622aa04dc19f1196210c45588b302ed02061f2895880ab020402a819900b502064a9864f00aa016c02f875b11ee0d4c419804b0dee2e044ac83c500762e7c0f881e303ea020410988d10fed02064ab895900960d14346407595b2147a02ac05b106a255c02589530dee015442080cd01f901564a9805b0096255c4ac80550a161b4c04d8c7680ab012c1e0805b12a6255c03a8c6d00be087c3de88350a961b4c1da87c912b213cc2af864f02fe01543ae803b0bea0df408b8115010211cc4cf84d7024d01d602580ad12a6193c3638637081a05fc3de821f00b6164c37b883512b20ce41e0803b0bea1ba404380eb01da041447785750da60fb404c81ad186e13fc1d8828f193201d204dc50b17de074c0ea824d02a602b419c83c1007602fc1e584b3134a1fe44ad829501d21312040c9530b261bdc3278957108631dc39282751352237c3e482d9000a1a8c040408b92f6195202fc04b00be141c4ac40818d32138c09b813e80bf254c02d805f12b2017441a854b0096220c4ac405f92b2255c205804a80bb022c07b404b80be016c4a989590c9e026c040809b00be016c027804b01ce026c4ab848300b6017c4138753009e256402e8153004a099439188c10242200c1e880df01b5017602d805f12a6193c02e408198da268441b86ed0b261bdc10f854b0f861f1c43b8a6b03ee020402d89530c9e1bdc2c988370a12) (q (ReplayFast.packedGroup 6 0x133c346895103a202fc3fc80da80eb1d3c4bb87c306a61b1a024c957008a2564267868d12a207440e784e113ee150c68e8d4f07fa1fe44e380bf009201d428e848307d60a840bb832880eb337c2b58959197e1d744a78951039a166c4978acb09362e741aa83570c222e945a88b65092a098c0728bdd0bc60ad45d8831312a631ec0748bfb06ca1e640c5876306322a2c64581da808b08c44ac850b008a14243ae8207135e01d462689770f86199c60b407592ae254402d827d017a01d203dccbf195e34bc4ab805d18de0c646418a8b0ebe1ee407e835b01e6190c6a38d491a7e35044988d33087e09c41414075834a025a022c95112b208c4022834b0a1620d44bb815304ca1d74198895706c2200c4cf8183035a1f8c03d404592a208c40a9826512ae01144ac850b0eba0cc428089af00ea019c4a8407586c225444cf84e10eea023428c83dd0b7a286c208807500f5022e35c8cb305ca2a2c045436192a2255c022895904ca054c31f8775100a08b40c1c95712a201141b08958811734bc3b181830ebe1c343dc808b16850d862678a228463254c4a88207129e255402d864f04620d664aa8c4d12ee27fc231423192a225641ac8956842f18e410b420b943e1eac07e835b01e6190c6a38d1d0ebd080e1058c510256080a103c953040e0d844ac894f04621d741988951099e255c1c58509088a116414b84f710d6288c401438b840e0d844ac89770f861d7462682310662254426789570656011440183830cce305a1c1c95100ce288a195c94f12ee1f0c626832a86fb248409a436192a2255c1ac895884bf18e431b8361059a0fb4000828f04bd0d8617085910f8e199415b80ed18c90cae4aa835310861bdc2c98b7b0a4607a42ae83490b4e175a103c95112b20cc44ab895f0986081c14e880f07d60a844b58483009e14744e383f4840f081c4ab895112b20d641b0420792ae25644a8835919be130c1c189cd095a0ff41be895912ae34746a78caf12a224bc565849b173a0d545b2815d13aa2e942b5833109c2257c65f825d099e19d45a8849504c6123409385670f321d8c103832b17b9081e63d8caf12a224bc65f8d2f12ae13744278319151605143af8add0f721d1409a8d3f080e16f41c58bb1040d0e0e63d8caf12ae25443ae8cdf1596126c5ce835516ca05744ea89530ad62564198895f197e09742678d2f129e219c07a82b917ba13dc5d8848d024e2d4407283130ace213c3cc8319151612a41b28add028a353c14b898f0b490df64aa8a7b04f90cae022832a86cb253c10983f119050d864a788190eba14b21acc0bf01b612b404787f881b7219c06d8b5e866f0fdc19b434d92aa016c4a8434b8a1608c20cec75903390d0e37185a4867f210c14a431d973a2544565849b16ca05745d2823b063907f64a884830d6a07f431f404b916e012a045cd3f1a8224c404540818102254219bc2bf12dd058e05e816281df0fac02782bf01dd071e4aa824702a6099405f8995077a21a40e340e998f603a2195c0670b490ca659f830c864f184c495888d11962502189c95116ca0c4a192c421083e16f218cccbf0ad6246a0a2cb5b0f720c640a242e79a7e350449882e7112e068c18fc66118c5051607e864302890c7649784dc8633078c6a44313925e1f2a167ccbf0b8908563638637059d081e508820704290c2e34a893a860712043c3430192ae0a842418428819f193c3508613019d01160a9804485fb32fc2b5830a85f71d2c26c42f78a322d62179c35313c9060e5388b5b0f7203f41ad80f30c8634740c1413581fa34743af813485e318e43ab88a485db1c343d842e58ad62f62171c56b0f350b3e31c8550858b255c4658b968583255c446839e85670a6c2b942b1906e162210ec66304390abe1408954855b255453d893e850f0a1c15b42a7866e0ef41db42a5919622aa14dc2750cc216ca14ac5db17150a4637b85b284fb09f44aa428985c6131a142c25106210a0e5b7877a85031b7c31882d284c72e74131427d848e176213acbe112a909a619885a484c7187c110425f898e0ada12ec3550015064612c86df0321094e0e58a60849b03043f6423b9596222c4a742318f5e25da111cc7b16fe2bc439a8beb15ce1aac138422180c6105a10fc7451965087633285c284330cb428687e6842b2e743c889970c421c2c31d41159a460452109c74516de18ec10c8221126d060e6a385af0305075663d8453075906de08987b9035f16bc6974007800e2562022c1b10089068602b80e0808b099402240e997f6067a025c6670c39001e3ae804b000e20ec11640dd8f5e0372025c04b0d81001e3ae821300962554003833102a606bc12680e90a1212643c0846f031103a6109804b12aa03a405980af0b6e0852074c1af00960cc44aa800702a609344a98131079e00ec12785a1048a167c32f8a9704ce07340e981d5093a129c438878108de11ac0db83070566242c0d0828f05ba30a45068a371112157c41d88cb0b9a0c840744215899e0cc40258955000e054c126878108de06240d740e986ba03a2109c4cf009625541098509000e054c0d78331049a1e0423781888427012c276895483fb198433541af8096001c4aa81af02a609344ab81fd07fe0ff42df8245093213d428083310f0211ac1838085144107f60258955035e26bc4ab84e10ad1) (ReplayFast.packedGroup 6 0x138419882a10d021d9c051814900661694299814718c1062e33180f0823f1bdc08f40db92b2036c2858b0b031601244ac84cf12ae01142c9894f107625440a981fd10320cc424180ab14460c7c185418b81b634742b58cbf129e25642858b0b10321bfc1988cdf099e22c462b894f103e319c565849b008a267457080810bee002c5b2823b0376062c3bc875d0e2e2064657883b052a204c410804912ae254424189591a5e054c17380ab11562ec44678b470d6219f43208bdb0ec61eac07e835b01e6082c3af8a8b1236281457384ab17be18945878b5081b72f74565849b129e01144ce8ae1010217dc4ac857b173a27545bf85e312aa045c5a8811d056a133c02483171a5e15ac1988271195e036c0ff80db19be09c46578957009215ac5ee8acb0936253c022899d15c202042fb89590af62e744ea8b7f0bc6255408b8b51023a0ad414e83171a5e07345af86c703de0b7c31b81db107634745f581b30b021d8c63389c514da0b9454581e314e2330c64a8cbe83ff2f0468e81ef01f7337c0ed8beb03661d8c66f82911076275c5088c670f56271453680fd05ca086a06dc27100922564198894f0af6133c15e83df077a13cc27f86e318ae036c25680fb12a1036e1ef82bd12ae0a844ac829d10ce036c0e88951138e120c12c40fb92ae0a8427084cf09062c840958133060210e407d81ff186201f418888e10ff109c602281a5129d098e40c8955039a2d7c363829305be3232030c48307be0af4150833109c20a744a68c2300c20e1c3fc89c704b32c84026808a849b25642838c8a83df25445b2824c83c72d6c3dc80fd06b603cc0f181f683d325543da855903d207bc31b876484372a2c10d835a849b24bc5e7423198ce2e8a024c23112ae256402484cf046b0cc44fb4231929e08d441d8959009214244aa89d70dee2544118895712b2133c1fb829f0662219c3b3848918160b2c0b78259131e119c01985eb0dfe05042d2423592ae256402483f70a0e2a52118c94f008a0692112c9550a16054c0e58247046a27ca10dc75f041603ca10ac391074a31c418d40e7843608940734091879a095c048415d893605744a8421392a221cc44341f79a9207da07bcd4701ed08466a3856c8417351c0fb42079a421f120edcc710d51075e6a7855281fb353c07e41d59a9e1d1a082c567020906f63fe8798836b191c3cc41b38ffa1e6a0cfc6470f35015602a8a3883171aec51c41778c921c7209cc3ff055504d61dc8210824f29a419d41238a120cda067c92b019d045e140895481bf142c126408b82ee2542007c00f01bd01ee426850b03962982025cb7f0bc6049a024c12312b2072c4ac833112ae2564024894f022e01ec0af81230eba20ec4ac8a7d0f86012c0918959129e01ec1a5883b0a161604633811702be1d7453e87c305e62f7c66f8caf1596126c0228ae1129e267404085f716ca13a43a08a3900161de45bf81270ace25444978b510896019c11182e315e631bc6a78c7b0ad634740458bb1168901ee08b81230eba20ec4ac895709c214f4565849b008a2b844a7899d010217dc5b284e90e8228e4005895100b62f7c5bf848d024e34742b58cbf1a9e31ec4ac850b028a160466f8caf18ce159c3cc8763147e01ea08bc95912ae133c0cf8045129e20ec3ae81230316164c0da89591596126c570899d010217dc5b284e90e8228e44a88d4f18f6002c53e850b06960cc429685810e9e1f0c66f8139195e204c633892f037a1de413181270ace045c091895102a6256419884cf0eba0d4c60b861d0a7e0e0a08bcbdf063a213c0d9894f008a267418e8c6f19060b8c4ac84cf178225444978caf173a2d945708d2f15962d440338b87074a2ba41098815165a347417282ed0ec62a2c08b8134833f0cc4346418b92b2133c565849b008a2b844a7899d010217dc5b284e90e8228e46a78c7b0016255c65f84e1066215ac3be853d1a3a337c0a286ff0b0232bc4588c5718ce06ec3bc8263024e159c3cc876300f60c7408e8b0f17bd0516285822c82471d74022883b129e2b2c24d8ae1133a02042fb8b6509d21d0451c89511a9e31ec005895912ae25545ee884d06621bdc18e8b7f173a0a045fd848d024e2d440cf892f074a1d140c581a5195e1bfc26782e319660b940918c7b1596126c0228ae1129e267404085f716ca13a43a08a3917ba2dfc426831d17f625541408b51173a254449783a50e8a062c0d28caf19660b94005848d024e067c1718959099e1bfc4ab84c310760a54148899706621d746a7814518ee31b4195855f0aba0ed40ed8b03040d051669782fd06f9048e34681cd02fe23543fd81230b2614c410a412392b22ec42678caf12a224bc5a88b65129e01144ce8ae11a5e2b2c65f82fd0ad622c462b8cc309520514105812300721a6c0eb81d4840f037c12f41db92aa0b4c36385a90cc615420d2c9550dee20ec52787bb0f6e0d4c5bd82d303d215741cc83488307091c44c80c900fa056a047c0bf011e0ada074c8350eb22002024c4cf0d1901164ac8049008a255c2708a0680eb20844598706809301d40248955129e060c4a98951129e255c0248045017e03a403a418386b2193c4a940e992aa193c231815f06a600041c040758092255402d895080932564198895512ae01144ac84cf0d1a0734024875d12a601d44ab804512b2))) (q (ReplayFast.packedGroup 6 0x47c5ee85e313aa2dfc624800b12a6253c5b284f716a2125403182b5003e008c4a887eb0256133c63d88cb0eba1afc19880a5171218a401f8bfb14a205345818c67195e13040c88b23149624cc427803304ae01d409d8321106a04842af825f025e04944fa85170cca23ca09dcacb093601ec5ce8355022627545bf8c4916ca1254031884f00162a7418c8bb10c4218ec06d82fd095204ec696814682772544011801f003630f4181832480d300140da81f7023e254c4a784f705d204ac00f802312a21fac09d806883ef00140da81d585d2253c4a9811f09ee002c095801f004625443f580690dee232c5c4883b03462c0c311808b03fa0a84270830917ed01a64a986f7129e002c465875d171220ec0d18b0300d2188c525878d11aa157c0e6854110cd047e4a78953023e019c4a841b5800a25440d9c95500ce1c84005403f8016253c465875d10b62e240a683d7160615e40c8803f098104ee4a986f7129e002c4658c77058a04ec2418b03135104ee451821d083100160058721000a2562041c083178231945af4005836a06cc09d8951001601ec4a981f70b920014465875d06622e243148149029a02fc1de8b0116e2097c16c81cf178106d60fb81b5027506ce005813b03ee17244a788cb0eba0cc40cc86290292053452f83bd068e0d0a09dc95103ee0014046c331125e002c03d89530b922b2c24d8b9d06aa2d4420a89d504ba232c3ae8b890c5205345b28b0318ce21ac24a877909b60884320808d00162e2458188cb0eba0534435867103d606ca046c1d70bf6059c09d851900161afc459875d044e2e2405288cb129e254c40c885b067a10c4406835314d2023441c882d0af21b2c0db835d0a9a0f841bd413b995e1694511868912be0a34696867319be201408e813b18f504762b58cbf1266017408e41c78396133c5e08a7903a902ae4ac895502a6002c0c4853f0a32071c13280ab04e907de00281ef92b225544a882650ce2054c055827480c7136c03141eb8016253c3ae80a5044e1e7a0dac94f12a61ed4005875b042e232c49588a911461d842e181b5024d075e5ee806380c618120dbc9550de21b5436641b58c2a14920cfcb030a7d05164658c7b0d561abc0a2844304610516344873d157102ae3ae883b12a2002c0a28b0b01560622002c959036e00140a481b7000a00e44aa41498016232c50a4039929e25cc0058b0b031207d40cf8950800b06dc19c84cf129e254c2c9800b1256232c193884312a2075c0a486f718ee2c54554855f0bc2001400588cb077a2ddc1a187eb007206d4032875d0e9905264a8833f0291075e0cc894e836f06dc4ac411592aa253c4a9883b052a1d7400588cb028a281c273811512a107560e58ac0836f002c0db88b70311074e273853c836f25444a9800b129e06240fa833108de2c0c43581b7034a133c37f81bd916216920dbc00b03ea2c0c0c488b3129e254c41d82950eba1c5c1988131119625440e581b3149e216c0a2822d0f762afc1eb83ab04ea089414d866103d615cc15184e7122a0de44a484b483671d74198800b0312254405584cf0dfe0d0c2964167997e15ac0b383170379067e58180aa82bb2a2c0cf411395962d940ae407b929e044c00581b312a6193c1d1807b036e18e465041bb8cc209944be41b79712002a03dc07b022606cc4a980cf129e256406f89e71681033e4a7815f00160e8c5498c6d019e0bcc2fc87c30e2101ee4a7800b022602940d9875d044e3254190893912b201ec4a941b5862a00e45cc41b38226016c4a8419f8952078a0b3cc7b036a06f40b38932810331ec5ab808083170fac17b85fc82271d740c5800b12b2044c4aa883b03ea06245818951033e02ac402419f92aa099428580c107c607e438181d31349062e4a788190016256408981f516162c0c57241138226256208ec31916aa0472089c9550316142c4a881530225062e005894f12a620ec14a88cb12a204544aa84e7140d04564aa8a07053613842b94113801620ec3ae8951100a08b40558188821b044c086811482ef176c2ab89dc829325542858253056504fe3d58a8b027d051e68e85af022604fe3af811581fa082c079835a8093045468e85af036e0122090c3bd07a203c208eca8b198612a453881e28093082c103804881f7271453640db98f6087a051c7f913e5002e0058952808b34bc6578d1d0ad629c44918cbf00ba1a6c18c849f094204843af87b903ee0112040ca1902ce05da03ac56b033d0186485807480ab274c16c404983aa350c0eb835a808b075c0ea835a8017002c051895712b20fdc27083310a85002e005895712b2028c26781cb06621a32005c045129e01244ab895901460a7400584cf12aa31b402a895514c20e040e682df02fe1b1c2d485a30c6e04fc2a8405580aa0734198868c80ab255441b817f0d8e16a431b80f08017028c4a7895912ae13840058a0709ed002e051895712b2138450380611596126c4a78045133a2b8404085f716a2015405189571a3a01244ac83310ad6138414e8317001634bc4aa8bdd069a2dfc08e848d099e14f415a826303de32bc07d86ff18ad01860518049087a255c4ac8a9500c22542051c0db00922544022894f12b214244aa86f70a0e093427b898f0146164c11788370a461b1c298818a8147256426782bf12ae11dc1fb829d129e) (q (ReplayFast.packedGroup 6 0x144c7803f0662133c14b895f0b49017e69687ab00be330c5388b5b01ee0d6c07981f11a863474491408b807e15ac65f8caf15962d4420a849b000a00e4284895512a2016c5ce835517ba27540258bdb18f6002c5bf8bb111fa254c2d7850719be27344338d2d062618145fd873512362a2c25487ab00be330c5388b5b01ee0d6c07981f11a8634744914069806631fa02fc0ab0015014e00588cb000a055c233898f12a60cc4267894f0a12255428389cd0dee2c2c51182e9035a04ac0d181910c461224433403f800a00e42838c8a807300e40e5894f12a613dc029833112a200e44d681d1000a263c2338157007e16dc0198c7f192607740ec87f6807f014c2b58cbf195e00e407281cb17ba2b2c24d895512a2016c5ce835516a210543088b7f0bc60ad45ed8005039e07442cb8d2d0122002c275805f02ae119c4c783311762254c4d685af1a3a0f4c22e884f08e211ec48d808b08b60c4c31d87ab01b6330c17e875f007e01a40028467131e26ac1de834318ca07642f9406999be29c44918d4303e2084421180f2807f253c41d870509ce00fa029c0390396254c4a784f70072072c4a98005135a08d44a881d1039a023c02980690b6d014e002815708ce254c0e781d109d6072c0e6845d00d20234029408f8072254c0e581a5129d02361458b5e80d3253c4aa81b700d101ee4aa813d06a61b1a034c2df017e027a01cc03912a2002c03d800500d2100420189a7055901a62678742807300e419884cf12a2001403d899300b62f040ab898f011a100c047844709d601a403e80230142266a047c005011a112401c807b12a20cc426780051326016c5e0808d0016119c46583f703a6029439b853d09be2b241518091011e0fac02780ef061a0a142f9408f92a2001403d899300b62e745658b510072254c046800b07ee2ec41898d2d0b5e34742018401011e337c2b58cbf195e126c20a85f713aa21544978b65092a136c110848d15ea2f7403182b517b61d8c3d5884f06322a2c3af80f7084603cc0f88d43124629c466180ab81b618ec41d8144814b01ec4a88005011a00e419884cf1326016c5e08091026e14f456484df08920206002815712fe1e3c04087ea811b133c3a1408b95720834040c3c71161017e465800a807302344a9800b0116253c4a8885b103201ec002875d11960cc42b18623099e074c3a182c10802100c22a803905b626ac5848b19010207b441687d70fa60d4c16988ad0daa1b8435686bc80730014224845508061004005815708ce253c1988ac90ac6216c40c805f14d206dc04f80bf015209ac3ea86ef0b6e0ee451682e115660224093803904f5027e00588cb0eba253c42d8819161202040f6879f105a0d4c30a8570811b01ec4a88265000a058c11f80b90b6e13b2045c95100f600144aa893f017a02e42db84ec81031d7441c822c80f7254c4a8807b001600141fb894f1076232c01f84e70a7901ee2678742807f0a5422885730dee0a6a01cc12d032100164ac800b12a200140ac8b88800b01ec4aa8005007e00e415e81488073020400580050ed201ec4aa8951099e00fc01c883502920cc40c4822702420b24161853f187204941a14081929e01ec4aa803f000a1da40058819025e26ec401407b801601ec002876918b901ee002876900f625440a98039011a037c01f88030396133c15d818301160cc404081b114450236127807b0116072c2678953001600fc4958039000a1da44a88321119620d4399826500ce054c338855f029209f413a80bd0a0229f41988803031207d462681c70f860f4429f818505b2130c2ba839513e1022e4a78199007f00e44a9894f0116255427b8951011a00fc0a3408b80f6091c04581cb099e00e4005895102a61c8444c808d0155022e01c89510ce207ac0f740398016254c0458327106e164c495894f026200143b481890e2e22cc052808b12a2002c0c481f50e422c0c29f86ff0662027c267803900ce0d0a052c955044e029458f8bb3147a1fc4393409f811620dc4a780050ed20782045c9510662133c005808b022607545c48b03013d044e04589510662133c4aa81b302a6027e00581890dfe14fc0de408b800a1da4005894f1032045411380a50a0502060348abb0a3901a6267807d192621ac16e8288800b25640da808b000a01a401fc00b12a200fc0ac8b88807f253c4a9811f09ee02044a8804f039a007c01187eb0256292c12b825103b22354330809f090e11d4183803f00510206565849b00f62e741aa811313aa047c5ee8b7f1892002c4a9894f16ca13dc5a8849500c62a745d886210c76076c2f182b5003e008c4a887eb0256133c63d808111961d741988b89007e2d5c0a68b03195e01d42608b23149600cc12b81d916be04ec63283bd0291022e00281b500d204940458166825f254c005894f0f6a1092045c00b12a6253c08f8951009e007c01184f70fd604ac26788cb0eba1afc19880a5171200fc0a48227029a2c0c1de80bf0322022c12f8517025e215c4fa866507d9059e0da800500d2051e565849b00f62e741aa811313aa047c5ee8b7f1892002c4a9894f16ca13dc5a8849500c62a744a88125009e2ec4310863b03b6178c15a8167003e008c3f5812b171218a401f8b0318ce32bc0458a0501f634b418c82fd0952051a092c1131596126c03d8b9d06aa) (ReplayFast.packedGroup 6 0x256c14588ec814b02fc4a98959099e033c40383c10a0e09545e182d5119a037406780bf04aa133c04281fb187e0f04059838507122094066815709be302c0c980a5006a082428c40dd92ea214c068855f10762772016c0b50059034e12a81570be62fe2068c0b5005e095404284411171033e4ac8025801e0092052cab30149027e45b809e818f12c437940c589a608040b98362816f050c1bf40b3899e0cc41b140a9815e024a052c461031d0036006801508d1024e0498509014a2544054840108062bd2054c50909d902964a880bf099e072c049816b001e20ec284875d014a021412487f5015214240598331151d02a611b87a118b6254c19a83cf00c212fc1bf895709ce06a402840a5801e1d7441d8509001600e419888010792018451e8bb912a5024e0498097801e1d7462d4093812e0014003809308de22dc01d83cf100e029405985bf09623292052c24f079e001c1248c15010a072c5f284cf01c201c408483310b8228841bf8be302b605cc0a781430a0213044b181c505b1024e4a88005000e0214267809314ca0cd42e088070b7d024e00283cf000e092460a808503962f942678caf012e2f7c5ce800f0eba31ec11c88bf0a0213d419880770b8228841bf8d1d15d205a40b980510286146c11e824505b21984570803712a62ec429a852d01c216cc63388130b5a20840888a11065e1c945b2820f011e32fc10980b905fe31742b588fd16fe34bc4558081119e0792028c36300a2024c4d84097812e003c64540978086001426789510eba0cc433a88a508de00ec0a98c350981010e0028007049230544a8875d02da00cc465895709c2281c04b8229014a010c11540a5866202142678c9280ab28f43a780e88067001404284cf066222ac29f8c92801f0154063803b01520f141a280c5001e072c05b80330a1625440a98953123202941338261019e0d1409a87d1098611bc0c48956819f023c56440c7801e0314318875d182d031602a86c112a101be02a86c112a1003e4a8834500aa092405b81cb155e099c130816b0a160b1c037800e8187157453440c18b0e23fa037c25b0d823014564845f17ce11744d38a8c801f142c02a80b7180a254c12481cb155e099c130816b0d8200cc1e2825b0076003c052808f0b6e11fa02ac951018a03041a880c300260034002816b03960b1c01c800b0a160154002816b129e142c0e580c1018600e4005803311e20fdc4a98843125608cc16080dd01ce251a02ac4cf077a092c27c825304fe070415389f1098e031c037828d08e2015419081a707dd031628580c1002a004c57540c1800a072c163850b0672133c1de827f151e03141db8375007100ce0198219000900ce4a8850b0182099448c8165014e06aa007c0c50a0e091c007803310fa066c30540c78386052c0b8820f0481012e4ea804a817f001c00440bd84de1442050c0c7014102e61aa89d501f2310c17540ab88de027c01d84c103be30d2052c0150dee01ca050c0e303f5027e12a846f00761fda016c2d702de00b204dc0ad0d0d024601a80d280d3095401d84670fa2277c03484c080e709240068073011b01e4046408f92c62acc23584c0811b0d74471408385ea12bc09589df02ea081202dc3c106fd01560df805a809f002c01c892b0e661f1c332859101da17b43b7402592a200942058004804b25444a78025007207a44a94025809e255419c83bd000a0b1c4a7895309ee02fc012404f92aa00e44a789530dee0b12012c009099e020c0028467131e002c01c8a91026e026c12f8a630afe17cc02a400992b20094002850912aa00e44a78659000a00942838509001200e441a800b129e03441e48a46804b25644a88039106a0014005894f009e009413a89930cc215f44a985930aba24ac0af898b0c2618540d18a93147a1c441664025839600e40028025047e254c13280ce80a7002c4a7856f0339013e4aa89510072014c3e3804e80a7014c4a8804f12a9014e01c87c312aa0024005894f07920d4c577404f801200e4002800b064225dc2058938807f0dc4014400992b2001402789550a1200e4005894f12a20f4c0918993081e09d420084030cc215844a98053106e00241588945007e24ac2c9886f113e230c44d84cf0ba2177c50686030d4a0cc42ee8949051e04843f78366809f2564002804f0a1202344a9404f807200144a8815712b20afc233853708fa253c4a980cf0376013c1cd813715210236426894e80bb01745828bea800f001c4a8408b96ae0c5c5aa40878f5e2f2a040ccdf0f260174082891b0ec604fa034c4eb0d6d01864ac84cf03961a3202fccbf0ad62d2a02dc1b905b101661238161107e19b2029c00b0262253c01f80390b2620dc0af892b000a05dc0cb85db0f52198437a89dd04e6016413b881311d60e5c352873b0ca2160a01fc6e700c100e64ac8005129e00e42848953022e25440028157131e00fc19884cf007214244aa805b09e213f44e6800b08ae1134465805300be021c04084a316be01a40c5408187d6013c005800502ae119c4a98331099e15a45e084c9010204dc55582a301de0c340958b230621017e01c8951000a14244aa805b007e014c0058bdd1596126c5ce835516a210544ea8b7f1762254c2b58caf0b5e141c66f8cbf18f6012c5ed808b01ca0c4c5fd873512362a2c254805f12a2)))) (q (q (ReplayFast.packedGroup 6 0x2564015806f000a01244ab802f0c620f044a88255015a02143628709187a00ec42f402f92b200144a880bf00920f0412a80ad010a1b1419c8011099e0d8c07184a3095a00ac02d802f000a0f0412a80ad0076217a017c7eb05b2032c095842b03260464068402b800e22d458188a48023256419c8951017e016c2678005078202141b18255100e001c00780af104a07340e8895302fe00ac00288070022046c3d6862912ad00ae5af88ed138e00bc45c852b05de0632003c00712b100562358b4e800f020c00280e904aa02142678951002a04ac0d680070192292c0e68c4512a500564a8892f16ca00140748807010609540428b9d18ce0cbc1e7803b195e00540e681cb03a2174c4aa8bdd12a62ec4020802b0a3a0b440268d1d15c20c3c49e8cdf10e61e5c62280b90c6e2d4407284a505722fb42fd8a05056a188431d89c501f601d41728763151600cc02f810d035e078a020c33101d200545d881cb17ba00145b288070026133c12a8085173a0f3c01d8c67195e02dc68e891f01ba2b844398213017223f41118c6718f62d94570821301d22e745d8887301720ae4578800903962f74025895312aa1bdc00285d305be07440e68951125e201c0418caf188a1b1c3ae883b16a20394252863717da24cc31080750c76036c172845b008226940664041995e2f740748b9d17da188431d80db18f6319c0028cdf091601545458acd075a0112019c005106e31b403480f0802b254400280e9100e004c0418255010a0f3c01d8033099e001404283cf06620d8c00a868d0156255a019c9550b4216fc29080a50cc200cc33080e904aa00ec04283cf0026201c2df80a50e520d044f5835d0b0900ce04983311416161200ac00501d2021412a8013100e00ec1e784cf066202dc06e807705b225443f580c517ca020c00a82d912a21fac0748005099e30fc12a8be500761f740888109006611b42608b010ed22c3a019c0d712a2011c002803b011e03ac0c3822916020af405e4015802a001401d846d0cea130200ac015001e23b427f85b101c20444084808f055e254a00ac08312a203a400284cf04aa0cc403b8085079e02dc16c853f0026201c01d80dd15c22ba41bf828f187e04b44978cdf0eba15ac0198863114a19d4436804100861b0c00a40bd84da02f428740d792a2121c0c08c62810725440a9815502a22c0c00280e912b2133c25885d3187e05e40bd80e9000a09540428959099e03241e780b7002600ec06e8363015e035c66f80e9000a09540428959099e0f3c05b807701062e24697408392aa03a44ac856b000a2b8412a8085099e032416c8ae9125e0f3c01d80410fba020c48e883b0b321e2c2e74041800a319c1978bdd01d22e745a889c906aa0c144ea8b7f0c8225546578c7b008232fc5b28bdb17da047426d81d681af02141e783b1076a068451740ab92b2254c0558959000a004c05781d1138e2542055c0af000a25644df81cd03962544363863101561afa057c331099e1a344ab800504aa021405980c912a2232c3ae80de8123216c1eb4079966222d43dd87b713960bc41664049810a133c19c83c1016d011665f8cc3059e011402f804880d324742d680d480cb01e405880d68083256407b80f3003a006c05980e7078a01042728069018d010607c80f301ce0f14007895301ee00dc00e801b003220d43ae89510a9631b40d8855f0aba2474032860d0082255c26180fd0c6e2c0c2a880af0b5a220404888df01de07740f983b5075e12ea07ec2d30eca16ac00088ed11bd03e6073875d0c6200b460b40e792a603dc079875d07ce200c19880b3010a133c1e8801d0036201c0738c6d0b5a024207bc25501e7002c0028951134e263a034c19906460f9a011c0f711961d7442e80b30afe228c2678085079e004c198802318ae03cc0e8806881ef25444a9875d1196228c42e802d0072200c4c7833104f2133c53185f3144501a6469806881e7095404280c917820b644c78950804b009401c408790360f1404340c7807609540098085079e201c30b4025804a253c40c873e815f09540d88b7c80e7009405889ea802b0054057807280a301441af40238046180200bc4cf04d1004e0088017018d0036009800d12a9001e12480071829020e0748082813302644a740ef81de04e204bc09712a90246048894e819f033c012405b80b60092045c08b01b503be473802480df01bc4aa40ed8f5603f410580f306b500265b280bf173a0fca003c007001103a6003800881cf170401d80dc81c7032412140df976a2c0c01940dd94562162068c02f16bd02661e28098816f02dc1b140cf81620702028c0c900a102ce0038008805b00b44aa800f12b100b60168950814b03842f080d6805b00b455e895712b2141c007832d019e02fc40384cf12a6029405980d1016a23b45478001039a1d74363895306a61eec4b887db0b29034606780bf065a25642838abd12ae00b44038953014a02cc1e088cd0dee0edc42480cd056e25d4267808506d60a2c1b440cd8782214c0688c9e81670f044ac80b113d6212c1b983b6814b021428383b311ae0b540e982e11076216c37b83330aba0b34534868e805b02fc067808512b20f040598387065a133c62b8953100e016c28386f7014a04ac16c802d12ea0dac1b780cd0766070416a40cd819e256405f88070a0e) (q (ReplayFast.packedGroup 5 0x27b200cc0050c620954581801280032564074800500fe00cc01d8255078a0d1400c81cd006a00f41d38953008200d4019803d074e03a40028019039a0d1437b86650cc6008401188ed00020d4c1a485b51481010601080d500d6124c038403d800a00cc01a80b5068a00640e68b5d0006028c4ab88cb12a619940484035800a00cc03f803b04aa0f1404d801900063004052883b149e254c3db80c313b900660028033001e01fc01a800501d200cc05a8018806b3004001875d103216544a987b700f5008601080328047095403f8129080a0814249806c8033007c00c8807099e1bac1458c21004500ce645800280470d3c03982b68043000c3ad8023000a095403f80870076008400f86f70b26238c63b87250aba2474534842f177a164c00285ab106e2aa2011c0050076095401183c5013500ae4a8800504aa004c0958159013e2292013c2c913d9008e03f80ff12b202cc0638973010e10ba009c12b18190046081895480130eec08580d8800f008c62683528007001c17d895900060044059800512aa133c12a8085100e001c4ab80f507fa16fc00487530a6900261e7802a8007001400989590022095400387530662000c45a895102a622ac01388cb12ae0184114803d0a6a2b52001c9590166001400980030202031a001cbdd002202cc009801d16ca2e740038bb115c221cc05c8b7f0012084c2f189530ea622d44e5895118d2001465782f11176229445582a916a22c0c65f8bed1a3a15ac03182b517b6000c2528033054a34ba019c01119be32fc2b580b3002600745ce8ae110e602e45bf8caf18d2084c5f680630c4218ec0ed805d12362a2c3b186f7000a006c48f873d02ba1d7c02f80ed16aa022c69f8d411262085452d8897099a2b32001cbdd12b200440598b9d002631a45b28ae10426001c3a988bb16a22fb403188b513960bc4154856b000a09544528d1d006a25440d88b03031a32fc45581c9003a2ec443980b916fe00242f18953099e02144cd80af119605f4697800318c6035c08380bc80071bdc002801104aa021400980350e7a000c0038753195e31ec29a883b079e020406a80c1132d004e003895900220cc405984cf000a09540428033000e25641988951016600140e884cf04aa021401d83cf0026324c1bf89c7014204ac17781948067032428c8a25161500be5818631032500ae0e584cf12da12c40284011800e1d4c4ac80050026254c017895900de00141e08951017e021412a880711da00cc007802b00220ce4267836300921bdc157803b11c603841ae8095019e1fac15b8193025614641d889ec8067133c19c88b916be0142017c0070c52) (ReplayFast.packedGroup 4 0xcc4503837706ea23845474019807e281a006c013000625444aa816b0a12133c0e58031001a0cc45474003800a000c3ae883b0459004e00c895501260d0403e84cf0396004c0f38039004a0dc45104019812e000a009c95112aa072c2848012802b0dc40f340138152268a007c7eb01a500260ab8039010a00ec63f898f192500160078955005a0006002803b12b209544a9800319161bdc19883c5000202c4053808d00e500064ac80031916006c4ab84e1000a19d412a89510eba0004099801900261c2400a40018006322c4ac89510036255c26189a509c200141e2833112a61bdc01d80090eba000416c8299003a000c41d875d00f100760a0846f1396007416f80b507f2214c19e855f149e294c4c1896700ae050c17c401d8ff20a1a00dc005078a19d401d800912a21d7400080030c52232c42d802b029a0f5c16c8bb705c227e200ac9c707fa244a004c02312ae001401b895112a6256400184e100660f1433a82550362005431b8639160600bc19e8027149e019400487f9162607741da89b8802b003c169800f0006001436381cd0cca198c0048a4f0b6a02ea004c4c304aa0f142708037003a006c03289a5004227cc25e87cd09fe0ed44dc8009013207cc08780150fed00ce64580028047254435f819f171100861fe87f9138e))) (q (q (ReplayFast.packedGroup 3 0xc0008467016600344a881570012001c4a984cf045e004453182d3039a144c1988076802b00540144013846a16ec4334009801a000c000801303960734267833112a6254462280088027000c000800d099e0cc40f384e112ae25444d38008800f0034267800700720cc414683fa800f00340038085099e0cc41e780b68017003426789530006002c198804f0ade2adc0294007800a000c005800d12ee1f0c003400d800a322a001c955000614240068039129e0014009807d12e60062009c9550026000c00d85090166133c0e58951049e091c02c82670405006e0068955000600e400982bf12a211f428484cf0396) (ReplayFast.packedGroup 2 0x2e4a980090b2620dc001800d06620014003856f1256133c39987e9071a288404480850aee002c3ac868510122622003c957000a254c00186f700020fdc2678012800b000c0008951131e001c1988005000600042338007001a133c4a883cf1462003a002c94f000a0034003801f002d001616c8067000a)) (q (ReplayFast.packedGroup 1 0x144a980070ade002c51e82df001a0cc426780010b6e2424007800900161f1c00280030f8618bc4a9890505a5003e014836d06e2079c0e7809d16bd) (ReplayFast.packedGroup 0 0x959001a0cc400484cf0006000400281d100fa0052002c0090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40408240800800000004000840000000000001000a020000060200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40408240800800000004000840000000000001000a020000060200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40408240800800000004000840000000000001000a020000060200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 54, 77, 85, 87, 100, 154, 159, 174, 207, 219, 226, 229, 235, 242, 250] 0x40408240800800000004000840000000000001000a020000060200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j16.mp hpred)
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
    exact (j7.mp hpred)
