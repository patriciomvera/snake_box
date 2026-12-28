import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5789f)) (.fork (leaf 0xba16c2a84d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee19c1b827)) (.fork (leaf 0x15e2b45582b) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d61b435863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be2844f81f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021842c851) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba36c698cb)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2c45788f) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2402803004003004)) (.fork (leaf 0x16629451883) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee3a473867)) (.fork (leaf 0x1a228448889) (leaf 0x13c848))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc05792f0)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a632c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xde19c27847)) (.fork (leaf 0x1da2b45588d) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be33c6384f)) (.fork (leaf 0xf61ac2582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023e470881)) (.fork (leaf 0x14227c4e821) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15e27c4888f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x11b806)) (leaf 0x1ee2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d234464889)) (.fork (leaf 0x10c163) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2744a81d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x12622c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1622bc568ab)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1e61dc39863) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc758730c)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x118a2f)) (.fork (leaf 0xfa1742a84d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da394668ad)) (.fork (leaf 0x1422644a889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21dc39857) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762bc5588b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a233c658c7)) (.fork (leaf 0xf61bc3582b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15a2744888d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb355f2bc)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x19231c62889)) (.fork (leaf 0xe619c31823) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422744a88d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043f87d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x15e29c4782f) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x12222408809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12581a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b62744d81b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233c64851)) (.fork (leaf 0xe21bc3582f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x4f01e)) (.fork (leaf 0x1c22844e899) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15e27c4780f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xbc5712e0)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21a433829) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19224444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1de39c678c7)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea3746a895)) (.fork (leaf 0x1e61cc31833) (leaf 0x130830))) (.fork (.fork (leaf 0xd613425843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622a452889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ae2644b893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xcb58f240)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ba1742d84d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x117197) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c63857)) (.fork (leaf 0x1ea1d439835) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62ec568ab) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61b43582b) (leaf 0x129822))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13a2444688b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb155b2b4)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe61ac33863) (leaf 0x12689c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e634c59873)) (.fork (leaf 0x13a26c4a88d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021f43d875) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b635469853)) (.fork (leaf 0x108a0f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11620c05803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13625449883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11e88c)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1762744d88b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e43a859) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21b43584d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x85)) (.fork (leaf 0x1822844f891) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19e27c4788b) (leaf 0x125643274))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xb956b236)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ce19c31827) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61ec39853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13466127c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x120890)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19631461883)) (.fork (leaf 0xc217c2d84f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23bc738af)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1dc39837) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d61ec35863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e899) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023846f8dd)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb5563234)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1a232462889)) (.fork (leaf 0x2c43883906a0cc19031842) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2022043e841) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1da394568a5)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61d439863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2744a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11f88e)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 33, 113] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca35462845)) (.fork (leaf 0x1021842f859) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b627c4d88b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x103145) (leaf 0x6a054)) (.fork (leaf 0x14227448821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14224446889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11d80a)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d633c658c3)) (.fork (leaf 0xde1b435863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4b88f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x11e23445883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da3ac668cb)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16e27c4b893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xcd593242)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5783f)) (.fork (leaf 0xfa1742d84d) (leaf 0x122894))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3ac728cd)) (.fork (leaf 0x10d197) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1d439835) (leaf 0x131832))) (.fork (.fork (leaf 0xda14426845) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d636c6584b)) (.fork (leaf 0xf61b43582b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1962ac45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19e31c61847)) (.fork (leaf 0x10218428821) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6585b)) (.fork (leaf 0x102a03) (leaf 0x110619430))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2c45782f) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1662ac51883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239c53867)) (.fork (leaf 0x340580a012223846010) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc157b2f4)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19a324628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x124898))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1762744d893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee19c2b837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622b45288d) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12b826))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c470881)) (.fork (leaf 0x1c22844f899) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xb8569236)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2744681d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1da3ac568ab)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea35469895)) (.fork (leaf 0x1e61ec39863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2bc538a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc8589310)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ba1742a84d) (leaf 0x123896))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1be35c63857)) (.fork (leaf 0xf21dc2b837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1722d41c835)) (.fork (leaf 0x1762bc5582b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x139842))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb4561234)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b232463889)) (.fork (leaf 0xe61ac31823) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1422744a81d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x2022043f861) (leaf 0x1358ba))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x15222414809)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2644a893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc4d82302)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1be17c2781f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1b627c4d893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235464859)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf61cc35863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e2344668c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x5d03a)) (.fork (leaf 0x1822844e891) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14224447889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xbd5732e4)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b63346588b)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3546689d)) (.fork (leaf 0x19226444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1a233c668cb)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ea3544a855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x121812)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xc21742a84d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1422644b889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be35c698c7)) (.fork (leaf 0xfa1d42a835) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762bc558a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61bc35863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15a2744688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb255d2b8)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xd619c31823) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021fc3783f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x14227c4e89b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e635469893)) (.fork (leaf 0x1021c437831) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x14620c11803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ce31c53867)) (.fork (leaf 0x16625c49883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de39c678af)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e42c839) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xea1cc2a853)) (.fork (leaf 0x1da2f45688d) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1da1b43584d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x87)) (.fork (leaf 0x14227c48821) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xba56d236)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce19c23827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x10813d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13224444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ba35462895)) (.fork (leaf 0xe618c29833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13e2644b893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xca58d240)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19631c61883)) (.fork (leaf 0xc217c2b81f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13e2744d88b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xee1cc33837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xba15426845)) (.fork (leaf 0x1d62ec5588b) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023f460881)) (.fork (leaf 0x1822844f89d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023846f8a1)) (.fork (leaf 0x13e2444788b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb6565234)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d232462889)) (.fork (leaf 0x107163) (leaf 0x12781e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13a2544681d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x20220438841) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1de39c578a7)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1e636c69893)) (.fork (leaf 0xf61dc39853) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc6d8623e)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1021842e851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x17627c4d81b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf61cc3585b) (leaf 0x134838))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x10e1a1) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a224446889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xbf57723a)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19623445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1de3ac678cb)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x14227c1081f)) (.fork (leaf 0x15e2b45588b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xce595242)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xba16c2a81d) (leaf 0x122814))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d439835) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762b4558a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d636c6588b)) (.fork (leaf 0xf61b43584b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15626c45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1be36c6b8d3)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1021842c821) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x110619268))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1de2fc588af) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b6354698c3)) (.fork (leaf 0xde19c2782f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x16629c51883) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1d239c638a7)) (.fork (leaf 0x1a22c448889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xbe16c2b81f) (leaf 0x124818))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13e2744d81b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xa213c2684b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023e460881)) (.fork (leaf 0x1822844f899) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19e27c4888f) (leaf 0x13a844))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xb7d68236)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14622c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17a2ec568ab)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61dc39853) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc7d8830e)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023045f8a1)) (.fork (leaf 0xba1542681d) (leaf 0x123816))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3945686d)) (.fork (leaf 0x1b22644a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1be35c63897)) (.fork (leaf 0xf21dc39837) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be344678c7)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x10413f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19a2b44888d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11a804)) (leaf 0x1762cc49833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1a232463889)) (.fork (leaf 0xe61ac31843) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2844e895) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2022043f879) (leaf 0x13583a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b635c69893)) (.fork (leaf 0xf61d439853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10c147) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13a2644a893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [93, 73, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0x12589a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x114a27)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a233c48851)) (.fork (leaf 0xe21bc3384f) (leaf 0x12c828))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x5602c)) (.fork (leaf 0x1422744c821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13b846))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xbcd722e2)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d636c668cb)) (.fork (leaf 0xf21a433829) (leaf 0x128820))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15226444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1ee39c6b8c7)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61cc29833) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d22a452889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d632c5586b)) (.fork (leaf 0x16e27c4c897) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xcbd9031e)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ba1742d81d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21d42a835) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1d62b45588b) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1da374688cd)) (.fork (leaf 0xde1ac3182b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1be36c6789f)) (.fork (leaf 0x15a2444688b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb1d5c2b6)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce33c63847)) (.fork (leaf 0xd619c31843) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17a2744d895) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be36c6985b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2bc5588f) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c437851) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee39c53867)) (.fork (leaf 0x16625449883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc2d7e23c)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca334628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62744d88b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e43a839) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb215c2a853)) (.fork (leaf 0x17a2b45288d) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7)) (.fork (leaf 0x1c22844f891) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e23c4580f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xb9d6c236)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ce1dc33847) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17e2ec5b8b3)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235462895)) (.fork (leaf 0x1e61ec39833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3b47586b)) (.fork (leaf 0x10e195) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc9d8c240)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2b84f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e2744d893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc33857) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x1d62ec558a3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1be33c6584f)) (.fork (leaf 0xd618c2582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4e891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023846f8d9)) (.fork (leaf 0x10e18d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xb5d64234)) (leaf 0x1722dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b232462889)) (.fork (leaf 0x103163) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x20220438861) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17e2dc578a7)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61d439853) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa212422809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2b452825) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc658523e)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021842f851) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x79072)) (.fork (leaf 0x340380600a113826048020) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de3a473867)) (.fork (leaf 0x16224446889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x11d88a)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d636c678cb)) (.fork (leaf 0xf61bc3686b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2844f897) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13623445883) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1be36c678cb)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc568ab) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xcdd94242)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xba16c2681d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac728ad)) (.fork (leaf 0x114197) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be3646b857)) (.fork (leaf 0xea1cc2a835) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762b45588b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be27c4781f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x138840))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb0d5a2b2)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12681c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1422744d895) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x104a07) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2c45788f) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b635469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de39c53867)) (.fork (leaf 0x12e25449883) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11e80c)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b62744d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2c45688d) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x5)) (.fork (leaf 0x14227c4c821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15e27c4788b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xb8d6a236)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce19c31847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c23746d89d)) (.fork (leaf 0x14624c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x17e2ec578ab)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ea35469855)) (.fork (leaf 0xf61cc29833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xea1541a815)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2744a815) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x120810)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 2 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1742681d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b22844c889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1dc39857) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1181df)) (.fork (leaf 0x15a2744680d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb4d62234)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1d232463889)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2022043f841) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc31853) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2644a893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11f80e)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca33462845)) (.fork (leaf 0x10aa13) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4d88b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e234466891)) (.fork (leaf 0xde1ac3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x6704e)) (.fork (leaf 0x1c22844e891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16224447889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xbdd742e6)) (leaf 0x17a2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b633c658c3)) (.fork (leaf 0x104169) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x14227c4d897) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1922a444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ba36c668cb)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x121892)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xc21742681d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22644b889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc39867) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62bc558a3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61bc3584b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x10ea1b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2b44688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb2d5e2ba)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1131c7)) (.fork (leaf 0xe619c31843) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17a2744d81d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b634c6589b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c436851) (leaf 0x12e82c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16626c49883) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc357f2fc)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca31461845)) (.fork (leaf 0xfe17c2b81f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de39c6786f)) (.fork (leaf 0x1762744d81b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233c66851)) (.fork (leaf 0xe21bc3584f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x4e01c)) (.fork (leaf 0x1822844e899) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x126645274))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xbbd702de)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15224444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3946a8c5)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61cc31853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee15c1b817)) (.fork (leaf 0x1622a453889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16e2644b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xcad8e240)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a631c61883)) (.fork (leaf 0xc217c2781f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xee1cc2b837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xbe15c27847)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e478881)) (.fork (leaf 0x1c22844f89d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023846e8a1)) (.fork (leaf 0x15e2444788b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xb6d66234)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b234464889)) (.fork (leaf 0x10a163) (leaf 0x12789e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ba2f44e895) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x20220430841) (leaf 0x114621440))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee39c5b8a7)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xde13c1780f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2744c895) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc758723e)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1021842e821) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be3746d85b)) (.fork (leaf 0xf61cc3583b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc214427811) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc5388f) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ae35469893)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce12423843) (leaf 0x610a212422843084)) (.fork (leaf 0x14e29451883) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16228448889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xbfd782ee)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d633c6588b)) (.fork (leaf 0xda1ac3182b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15623c45883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ba36c6a8d3)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62bc568ab) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xced96242)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24a412644438ce62aba220c2f1047910fe37386c6887b1d745ae8756887704c4099824288732c543cc44378a3e13d221ac8bb117e0902216c4f5084b0dac1b4823c88330844580820c844b2ae447c822511f9102e1b0835f04790bee45c82fa880b109c21a83ff917225721fbc331066e090a1facf471ead0b5e16b8da087e30b5c6cf43ef85ae36721f5c2d71b350f9e16b8d9885170a2c65f43bb851632f21dcc28b19750ece1458cb8875b0a2c65b4293852632c21d4c293195d0e961498cac87470a4c65543a1852632a214bc29719290e7614b8c9287370a5c6484395852e323a1c6c29719190e060058c8486f70a9c6164371854e30aa1b7c2a718510d761538c2686b3065460542a185422fea1a0c2a117f10a8e1518bec85530a8c5f5429597ba0aa414a8bce867f0aa45e5433d9552166215bcaa7056d0606555818080a72aac029433b92b22dec4ae432194fa21244e7430d9562027421581228617234417dc98312ad0b961b3823c85c71b843ad42e1956e12d4166832285bf1d84369873685bb09442ee88c70ba10b6e0938ab085b336cc6da82cf90960b3c55b42d79b2a00046cb42d595622adc022832b009a049a016cab1024600b409442d38c5a255a168c07900e50afe188803f06310af65598737167e1cd2152c35107a20af41e4429d9806301414dc5e7010e2ae214bcc8904a6322a149cca50dda329a148ccc119860a3e3808ab2851732cc12b8cb4832f31d46398c4715f63122005c00b18de317a005c2bf032e0a9c617829918420a9460882a118020a441478293052e0a6c145800b1eaa3d4c5c8400b80162e7a145c28b17590a6e14d8bb6852f0a5c5e2429385262f52147c28f17c90a4614e8bf2832f0a9c14c819505420a8c6218c45186230cc6168c1d183e304c6068bfb17da0b4414a8291179a2f3c5e48bbd032e2eea168cbdd17ae044455842bf854e0a640ca8c5918b6311c62482ab187e30b460f8c0b18062b9460242ab9892311c6188af518650aa61548bb9049e2eea154c29117790a9e611825518490a660ca82a5181d065615382a905320a541488bdf17c22f645e68bcf17922ef40ca8bba85530a8c5f742a785422ff2152c2a505460a745f842a585422ffa151cbe700062fa2150cbf504a22fda14ec28f05322f8a147c293051e2f4a149c29705262f0a14bc29b052e2ed214dc29b053a3d4c7a88b8e853b002c5ce429b85162eaa14cc28f052a2f42147c293051e2f02149c29705262eca14bc29705323d447a78b8c8533002c5cd429785162ea214ac28f05222efa147c293051e2ec2149c293052a3d3c7a68b8a852b002c5cc429385162e9a148c28f175e0a441498f4b1e922e1a149c00b17290a461458ba2851f0a3c1488f4d1e962e22148c00b172d0a3e5d2828b95562e82005caa7172500260048b3d00150a160048b3b00150a060048b39001509d60048b37001509c60048b330015001e0048b1b001500160028ad7000d095e0028ad5000d09560028ad3000d000e0028ad1000d00060008acf0005094e0008acd000509460008acb0005093e0008ac9000509365568aa91585090e5558aa7158109065548aad157d08f65538aab157908ee54b800a84732a540054237946e002a11ac99d001508ce4cd800a845f2664005422790ba001a112c85b000d088e42b800684432144003421f903e000a102c8190005080e409800a84031bcc00341fb8dde001a0fcc6c1000507de35f800283eb185c00341e98c26001a0f3c611000d076e307800683b3183400341d58c16001a0e5c5cb0005071e2e380028367170400341b18b7e001a0d6c5bb000d06ae2dc8006835316dc00341a18b06000a0cec581000506662be8002832f15ec00141958af2000a0c9c0070aea00120c8c0070ae600120c7c0070ae200120c6c0070ade00120c5c0070ada00120c4c0030ad600020c2c0030ad200020c1c0030ace00020bdc0030aca00020b7c0030ac600020b6c0030ac200020b5c0090abe002a0b4c0090aba002a0b1c0090ab2002a0b0c0090aae002a0afc0090aaa002a0aec0090aa6002a0adc0090aa2002a0acc52d0011055e295800882ab133c0044153899a00220a8c4cb001105362218008829711040044149887e00220a0c43d001104ee21d8008824310e4004411f85ca001208dc2e3000904561708004821b0b7c00240ef85ba0012074c2db0009038616c800481bf0b5c00240d985aa001206bc2ab00010356154800081670a9c00040b1854a0002057c2a3000102b6150800081570a7400440a9852e0022053c195000902960c980048147064400240a1831e0012047c18d000902360b1800081170584000408982be000203ac15d000101c60ad800080df0564000406d81660012034c0b10009019e057800480cb02b4002406381560012030c0a90009017e053800480bb0294002405b8142001202cc071000101560378000809b01a4002404380ce001201fc065000900f6031800480630184002402f80be0012016c05d000900ae02d8004805300bc000402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x19ee0048a988cf3292c55d467794a22aea2a7ca4d157504960928ab08247048c55844f789ee2aea1cdc2510ba10dbe004854e85470e6c1b78c7d18ea31cc33b836f18fa065c63f8c5f18c631341518c310c5e30ca33bcaaf02722ac21b7c36f18bd19ce0db867184fa0962337c7cb16ce1f3a2bdc7dd0af519a64b6862d06750bf617e830104790d8e55d8a7f0f120d8a333c0d1019a08f2332c95716ee2572331ccf10ed233ca094c1291561161e127886d0b5a161a171c76105c50c9e55b8323064e0b0402682428c6718cc5ed436f86de319a30cc6191e35184630c8f18853b0a74603452b8c22305a17ac2f305ea0bac29589f48cc3027414482068cbf13042598ac48cbb3bd45118ef68cb7381c19c8e088cb334f43d58d3e8cab395c4958e588ca7201421881248c9f25c42b9895910ea0902326c88505fe2562325c005048519266bd88051af1191e6a58d4d1a7a34fc6988b171a5118fe70388af1c1118f655780fd15e203ea25fc4bf145e2ada31dc31915b20c5231cc525012a081a31bc97d12ad18d655b82eb084e17b22cdc45712b914ae5138ab688b7249c4918ac68703116c55d4371955e041456c810086b308541074329951e166a16dc52b15750aae3758752854f0a2c2c1429986522ada14bc71b0e3a0902149c24f0b0d0a2e36d8ab2832b231c4618240825b2ac416d8aeb025904261e983cf1589038e4ad8b7f12ad002e31a863705160a4c1508ca3052e0dc41ac800b032a0a641538c85190e0aac0848c33186231d46398c03180a038c3238aae8213302c60f8381186231cc609810915610e066168c1b1856310462a8c5f18d50d661ac8c3b0702065c62843718702065c1b88c5518da002c64346378522333231acccf19bd0e761488cca85430e7431a836f18da0a841b88c568c6b320c1b78c6718bd0dbe1508c5318a20aac151c295186d0a8614a835918790a561b786350c6e0a841518633052918de14e8c088c6b184460c463395622f5c0288bd88c47361c0038d888c4337040028dc28c3f373c4428dd08c3b2ac474684311d15186e5598eeb14263bb230ccf170a123c5230bcf37050a3ce21bdcf3f00123d021b8c35918820dec308829918390d661b88617053a0d6230bc61118350a76601829d155e02146024615810201f455c896d155d184e245824110ee255a308cc13013e3052307cc7318ea1ae4359824c8c1b380470a8e171c0e38246fd8b291be1182e03d80728c0f16343354539922a14e2301c2c505fa0ab22ffcabb118a177a2b7c5910e7110265578409080215bc22e45fb919a176c2e8434d93622dbc4d94347869a0d1c12145f58a4a17d42fcc5a70bef025412145f582ee16a21b1cabb14962e0452742e586c60b922f9c06d00ca07b227dc4fb157517b655b83f70486011424445eb957629f452545e9878203841e345e78e662aca284ca5f0a122aea2f1c215042e086c12183430b822b120ddc1b9037608f22efca5b14a117663f08ab28b9f037c12145cd895212ac56245cb958a09dc10a820c8b9319c455745c782021f7455945c58876090c01c81068b8705f410345c189520d1418c45bf837601ca2dec2170372059c0f945bb90f221fc12040c58182031411e45b988aa114c11e45b7956e0ca41968add156116d655c883512d2231452d85aa8b672ae447e8b6f11fd16c61fb83128b5f096458c87d28b5723e455c45a9842e083a2d3c207041a02842d2c2190485168e3ee87e1155e104c04180fc8b43097c13487ca8b3b1ad435b8ac68b3327844ee89db13be093435786b1158d164e76689e31d9d162e49a893b0499161649a8933127609343b58ac68b0707b457081f08b0325f44c48ac680a301442d98ab689af147c26b457f91ba19044ab457d8bb619aa245c8dd091515ee381878f0f9515e629f862d0fba1bec40287cc8aef21bc120457391b615ca2bacf1d0a4e3c7a2b9c86f12b1159e25a85668ae31f743e5456f8bc22ae22b6c327156d15ae67b8d0a8ad334f410e8d3e8acf0b34197412b82562ac22b2c9011571158e0e581f90481158616789d08abf27445b889d48abb1c0c2adc6cf0d8d156677f82751e010f5e72b83d71cb1155e0968ab0824f2ac457481268aab38ac71f45539d2e09c474c4551944e27f229dcf210a75153622484f48a932cb427e4545956e12f419344d389a63caa29dc4d31e5114e6468895c8a6727744ed8ac68a5f1be437384728a5b29e45388ac68a5713fc58684f48a531c244fc4521956e12d4194450f8daa0932285c507037a13ea264c77b0d8d061e264818689f318b44ae44ef8df61fc43b1875a89bb2acc3a0874b0e65135e0de850089a73c941408f26899f1e443c78240898b236426244cd8f1a1e2c12044cb8e1227e2263c6ff13f9131646b824089771d4c5b08754896f2acc3988b610e5d12c65398a7b158d11e655787dd08f1128e41a8a5b1359127638487d0844b089455c449b91a2260c4b0448b91b60902244cab706562c84193432b86562ada240c789157511fe27c8aba88f32abc4b8862d0cd50bbe17782e90479110617b844088e7094c3c086cd0d8d11c61ea83d1048511b61e985150789119e37c843e88c300245148a791531117e5278aba88bb19bc557445b8a3a13d222cc97b130a2b1a222c9250889115e4b58965158d089611288fd088b)) (q (ReplayFast.packedGroup 6 0x1d565638533141a26c23a8c423017a0ff23a7ca1b0ece1d5a13dc27b04b11d36383870304811d2e2c7829286cf0d9c06185de8e931c4c51389f48d6f086404a820a8bbb2ae42ee8a6f0d6d1d1e15f874594262aca38cc6670e311d06381855a8d6f2ae441a86b68e7f20ac34b473b8a3e149c33c473984be03240db82588e6f277c4f0824c8e6b067c559828f0ae11cce41585d68e630a6c557472f841e2bbc108472d8a0e14242a7472b8e12281c4fe4729905a175a393c2b10d19142e2858aba8e4b074c0e8823c8e3f1144227823c8e37034c38cc42307f9177e04d80770bbd1c1655d8a5b0a9d1c0601b81a30d091be60418ab88def210434b46f59106255a368c96f082a2ae235bcab912d216aa35ac6fb0fb21f42358c7110c861f22357caaf020a2b8c07f46ad9d5e3b0a355ceaf1d7d0fae7528e8307d51aa672e8e6e8d4f38cc72646a59c66391a324ce0d1c4518ce6f08df68c4737846fe461f8c46187a310cd431ab1186e6a18d5e8c33346469646179a3234ca1f3ccd519d50a461488ce487473354672434185b21adc72f42d985b21ad472442d985b21ac471a42d985b21abc71242d985b2192470742d985b218846fc42d985b20d041d183e71b550b6616c8de2868318241a086ad1ae1182630486ab1ab518261d686a91a890eb61d686a71a5d0eb61d686a51a350eb61d686331a19157658685050a06172a1d6c3a1075a33e21d0c2910742339a168c2510026102c1684291871a0a4466b4033801e0034127804b05de00ca0e6c431132901ce12880c100f2073403944c98e1a094c37386d10991151e129878f0ab911de4088608873b151c23b40578a8e015a14ac29507390aa614a8c630552186c63d438d852a0e3430b8c648ab3156430c46f39d923b72378cecb1db51bbe7648eda8dc73aac75d46df9d563ae236ece7b07e11b6e72a8e6a8daf394c73546d39caa39a2365ce2b1c811b267018e188d8f381470c46c59c0a386a361c3b91bd90b5e6b282d68d83359c16b46bf9a76353a35ecd391a9d0eee69d8d508753344c692400b8016340a1cecc6307190a561ce829518710e7661a8c4e86f73cbc1bd433f9e5e3cca150c2a119d9002e150800b19dd0a8e19f8cd885431af41ce83bb07520a8c1508ca08d7b0cfc66e46bb867e336a1bdcf3106f5134e79184d28c333c4430c46119e1a18422accee90ab114ae772852a8c3b3b8c29543f19d120fc21f7ce8707dd154e74285530c3a3a422a9c5531d391ade72286b59c621ac671086af9c1619266fa862185b2377a1dccdb107710ece6d783b2874b36b41d2461f9b520e8a16cc3e70c3e18846d382d91b6d18863108dc48c3f187c6e942d79aee0b5a1cacd7507290d766b9835c8c4735bc1a043e78d5a0f9c3118d6d0c9235f2311c6231b151ab66ab86ab9a821aa669586a79a2e1a96684863399ea0eb667183a18522334a1c6cc7905510a4630d8291075a0e8464d8c7707190a461488cc48c37318430bcc3518950a765e4829c87eb2f1c14e437b87ea0dec30b8f3c86f70dec7a243f587ea186c30b8f3a8c370dec7a145598ab23bf430d8ef28ab31564783452b8a563bec30d8ef08a57156478243f187e2187474a43f18aa63a821f7c3ef0c3a3a4a1f7c5531d3d0fae1f5861d1d1d0fae2a98e9a87730ee41f582d91b7d0fae3108dcc8773187c6ed43b387660ee416c8dbc877318846e543b38c3e37621d2c3a507660b646dd43b38c4237221d2c61f1bad0e8e1d183a505b236e21d2c6211b8d0e8e30f8dd485af0b5c1d186491b090e8e3118d92872b0fc41ca86491b050e563118d9086bb0fbc1ae86491b010d763118d8e86830fac1a086491afd0d063118d8c867f0cfc1dc82a3193e0e9219fc29119910aa615483b307460e5464e42a98522331a14ec35d0a560a741a082a9067e18ca2cbc59700762aba351c6d10f020a7a2f1ce811cfe178c73f84151d01178e4b78ab8886310c455845cf8432178a156c00106320afc2e782ac8b0b24e42c2442d9576146c21645bf84a2025c2df416584a6066c0bc81648baf000443b88431045174612885d70ba11a86128807700e5180e00086028813101c204456f95661d942b7469f84a202dc04b80728bf709442fd455b84a6156a2efc2510b7d16a62ef8aba8b3b05d42d4459993b627742ce85988d3b094403c835500e515f655786250af900260048a9885bf0b7c55942f985e60bb417c830b156d0db655d836d086d10fe129843e88cf094c233460b8196094404c83550386182a16ec6410efa0b7234dc3cb15d60f12336caaf0cda2d1c2214127824e04aa05ac255016913f627e8aba89eb13d455d44ff89fe2aea34cc73915650e3e1c78ab88d2f0004411469584ea28e2140c28115191a4e00288648a97229c55b4285850a152a080c101155d19ae3358aae8d2319b4557468f91f62ae2230c98908c1060637681808d1b00041564601813e2ab4300468b91fa2ae2223c25302c90e461c88ab887270e4c55c4397872e2ae2138c271088d1a2612b86f68d0f094403940fb81f62aba082c105155d03f607e8aae81ff03fc557410382062aba342c24f00650b9e00282e689a309d4268406b800601aa14fc2530d8d001e003829e864b0c9455b46838e6e2aca340c731156519fe1428a92865b0cb455b432386462ada33eca4f1575) (q (ReplayFast.packedGroup 6 0x224e38483590f9920c62438ab08fe71dfc3ec866e8e7f1fcc55987d90e7d1fce03781eb0bb22acc39fc7090f96288439586af91060fb644084ce86fb21cc3f9410584a618b43218641155e0904082806f11020df43bf81ed03d609940508ab3021211c451087f3115d0df63168aaf0c86094c3208241110201bc1be8ab30c86094c320824111022ac43168aaf07a21c240b884710876224c4578a21116d0df60f681eb04ca0284559810908e21c244578a0b144227f2082c64304a619041208ab10c8a18b4443810500e22acc38a84870d5e2abc1e8877f015207b4084821708e222bc437837d155e2ac4121843b007e00c41f6437d90de1cfc167837c8d5f1ad43e887e103d504162238ab307a222541ac8ab10c5a2abc418809d0516059c105847103ba041450386ae916f282c4fe48b584d207aa457c34b082600e41894487900a1fec2434895956218b455787d90fc2225431686450fc20dc244ac86708751abe01d84b6825b0c3c29f85310a6a135427284df09d612145598895088e0f4c45a816901520d643ae862d0c8a2abc558886504ee04b437d87d10fc2059c45786ae916b0f3c1e985cc915f00ac2384359900a1fec2438ab081531dfc3c48359042a02a40f748a78fc21f7407d8039155d05560a581551589225603788af15661dfc3ec817108e212a444a88a7113d22be0f681eb015612a408448ab9492122c38387ca86fb1ccc1be48a98072090a453c62d155d227e3bf87d90cdd2276120884710de1a5a44cc17108e1121e04e8206820b18b4322858b02090c3e243830e912f2abc3bb845d0cfe166244ac109029e19bc449c62d0c8a0424449802b0d5e02ac05486b50ff6074428f820d013a2ac2449c12d100a1ad21becab705320cb456e8ab0861f14f429f830f06fa2034559437d84a60df404186c3155d11e6557859508f1224625f84b5139d223e3fd86b0911b29f4529458b8c5a162c557488b8ff61ad21bec7911492020c557862d0c9d0c3e29f84d509ca137c275888b111e22141be83830a7e135427284df09d6224429e853f061e00f40158ab30fba1b0c52482d311190c3e29e853f061e00c40268893101a2aca449c6c314920b4c4468ab291232224238488f81062aba446c431156215e404e812491170df41c18319057e0454121888901062aba444c62d11161dfc0b3821702e207c4223871510c22222445cab30fba19ba444c5d90f99221e321848a90ff21c401685e9048502fe05f8ab0898b29f42628a5290f329fc33c4871956204c4049812890db2aec0e784368fef0d3c06484210fed21ae215809d0781219e0f580a303dd219609a8137158905ce0b38173088d0b2e1a882cb0e4d218e55986d9140e1a021c6c197071a1fe462e4861900a1fec107485f861e2c9418b480f95720d4c283838e87db049c40786d108620fb44b047f584ae093236ecab90fea1a3a361c62d0cdd178e2f186dc87d73a8c2f183ea8aa7178c2a946bb87ea1aea30fc79d0c3d0e963ce83a487671e741d9465d8f3a1b0a151c3f505450a861fa82a0875b0fd414e83ac85b30a743ce83f505b10a4614e83f5052118261fa829d0c110e861fa829d07410e361fa829d0719065e1fa829d032d0ea600583a88ab319742ac452b8cba14aa30ec65d0c391b8e75186e28dbf3a8c36f43ef8bc60fba1f8c5e31cfa0fc242ecea31d4d216e7518ea88c531894314824090b305f42234857834a069c11e48558ad2352a425c9ff14062b1a2b7cab30ade16443b2884a90a7206c1388ac490a3232c4668240909f03bc121484d95661a64425cb590bcd20f65578407006e03f241dc8050ff606f420c48318f121272417c33700720c5a415ca2113f1209e55d8789150219e2412c28b0db207ca411c7371365202e4058240904320cc126481f92da18ac4ac481d8626206e1998335158920664c18962902f2adc10c82170bda0e2e1fb82c306590a6e41c838b053616aa40ac083010a16aa409c875102325a44ac480f955e03fc570810290132adc32d8e148b0b134c308853b101108de11b8584901b1f740418aae9017296c403c82d1359002e1fa8ccf100e002a1facc970516326214ecab3053a165c1fa48099e6a0dea403c2a30541200625a84a68ffb29fc52947f998ea04e46394223844627523fbc40307f91fd65a385648fe7282c26347cf858e1a323ddc41512f22ae2111c223139d0aa652d8ab8852b1d841264197852a065c15447b79bca37ea080c101007a03f23d8ce5707c639623d7ceb11d811eb641f824c8f57345468e47a9859e0f2a23bc477132d162e0998ab083b7395c2c58e5883ab076c0ea868a838715940f485aa838307040e1823c8f4f024405a426384c6097456242ab8dd6288415581a90eb51e9614f82408f432ac414181228f3f393c732479d9b460ad46d242c985921a320d6c681035a1a0a3cdca2105551e6668e8d30840326b410089b48f2b2aec0e2850709ed1e4e25784a68f1b1bfc559478b8fba1db23c0c6ed139d031e292817f0cc1030e06180c704790ad641c82b515711dde4b389730a651dd641785d68ee3082c57f820c8edf1f643b6c6fb0fa51d2e3c8874d0e96133a3b5cabb0a3e0b6a3afca5b157614240de84fa8ebb1f245b187ce8eb328b41554175842e05d4397470d8e221c341204757955e166439b85910cd9) (ReplayFast.packedGroup 6 0x13ac26f84d5005e08dc559875d100a2ae4462853509d2296c117889f0b06056410a8320845f01c4117888505f2255c44f84310b0607f42f4432187b2173211bc12d0a7e137c2758ab30eba01bc1ac422f8b62081c0eac09d156106763ee8ab283332ae40ea85d0810b2acc187812d0a7a00bc55c88c50a7e135427284df09d613a404288850942255c4ac8431045e1b444b6896b155e0be41768ab713122ac40cc806f114e1e243fd875c8333111c42c87f30b061bb44628199148e133c0fe832083331d743f88532810b04b40178ab90a7e1394275819900de022442c80850da225b44b4896b12ca2abc0ce806f0dda0c3c096853d005e2ae4462853f0a6214d426a84df09d613a43bf8a47099e160c0ac80a103fa08541908ab707ee08dc01c824301de03842e08071158a11ec44c42379572217c41c8612833b1d7440187f10a65021627584e50a7e14f4096819900de022442c86ed061e00bc55c88c509aa137c274895912ba0cec2188ab708c21e443bf8a471486133c3a6819d02e205e41fb880b101e1f3421e87530fc21f743ef8761145607ac5578237010a1a2a230c53f025a00bc55c88c509d6066403784d50fe619bc3f081eb02e219bc3ee8aaf010a2ae42d08a3d08c116862d0868a8e63021439848a7912a027405185e90df6121c121843b0f9a07844534321945a0c8443e89cf12ae0b3c21883c091330484196480f94861ecc3f88ab1008a090c070886b13b6277430989a30cfe1162405c56d065612fc322c2cf139d0666096802f1572231429f84df09d60664322880b0a7e04b427284eb0332111c3f984df0c8a12140178ab9118a14c429a84d50da225b44b48aaf0b0601c40ac84610f121ccc10a824300720c4c0a5834b1589202e405853d005e2ae4462812d0a7e0cec55b895d0862139427584470fe612443c4873307ee203c2b680e104860114558480b94b6294a230ca5b14a50666187812d0a7a00bc29f84df09d606645238a7f0eba2014103809d1561066655c88c50516059c2d08a5b0b62294c3c884cf0e9a204c230847b03322314409896d155e01c4121880a8333256419d856503322adc41c89a307ee1a0418a83190fba2b6455744619572231440989dd13b60a2c2308ab9118a296c2d8880b12ba0cec2188ab707ee15b40228ab088c3090c07780e1022a203c368896d06320c5c557874500761a043d987d508ae11842db48698fb21d343e5480f867616da405c6d112da2abc01c8ab1112a07840ee863c8e7f1dfc5308a52861f04b429e802f157214fc26a84e509d62204187473389aa137c275821707a6083c2bc8aae8c8b291c3ae88308c6f26bc5ac89b48c272ae452d88c513b627742d086dd0aca1a3c5578ab3010a1fcc37d88b50f9a1fc440184568b631e2453f8a528b4324ec39b800309070f7c121430f94b620b4462825312ae256434b84310da225b44b48aaf061e12842488ab30fe60b3c2eb8ab70b6e0f4c1fb430f861e0a2c559817b030a281c405430f888e0c3c241847b0e8a2acc4d6889f054e02842eb82cf0b422ada187c4470bae2adc176807102e20c3a2d0c3f706590c3e454815385da16c2096c4d5005e2ae4462853f0c86094c320824109d213ac26f86450c5a2abc1878729156e2ac441683d3013a054c495884702590f4e0b382170b050c3e55888c504a61dfc53084c514a629fc04e830f040e201435a8ab2861f2ac404e88c502e2054c3948ab682a72ac4435842b01c2090c21d814f808a04aa096c12d12861a5a096cab9105a296c2b2407181de045431d402f84a614fc298853509aa139426f84eb09d20c3c017849100e2221c31686450c8619045578ab10482162c20983ed025a21dc55b84af155e0f4c43283711132203a096c69708e21cfc3bf889914ba111c529828b137a26ba038c02f09220c3c29f84d509ca137c2758613005e04b4187801d0036123c129853f0a6214d40a78ab30a7a14fc298853509be13ac55886fb04a61f7445584bf0f961f343c48a47100a0274103820d0dda05f40bc821513aa13bc0848803095e1ddc038414f955e104c01c8ab30df6053c08484af02a2054c4578ab710d22ac421d863d114e01ac2d088ab00a21ccc3a546138c2611c431b873e901f111c55987e10df622dc05184708deb211c34b465394ba294a31bc4711132111c051880f1565184e3bf873f08e1157e185898305a721f4309414f955e053c13280fa80e30cec55b402f825a0c3c129853d0a7e14c429a84d509ca137c2758071110a128455986f508e20bb455b858b005e1f7445582d3067618dc4b989890fba1bec36187cd148e0d643f886ed02fa235a017c58b04a62abc2098039005e04cc558402f914e03ec455895715621bec3e587cd0f12291c4028265013a0424103865306961bb40be802f1182157a46bc5330abd23064f184d08b1718b4322858b020922de43087d10f1222561078ae90415224e0228652906f013c558480f90c21ad237ac6f50e7f059c22380a103d91bd63bf817106b21ad2251c62d12e225621f6c2b5105a0e3a082caaf0072104c08140a992ae1bd41f64071820a1cfc054807115661c543f981eb0fc220c43e640a9820a1cfc559844711261f743ec87e1155e219c1458471140e22545218a49015226b408488af10e6128c41b89590da2203a44ac3590eb9)))) (q (q (ReplayFast.packedGroup 6 0x2abc26a808707a6291c5218a490c5a158412180030e6e022439882b503d2178425086dc8113022442c817d0e2a2acc3ee87cd090e2ac2044caaf0c5a094c2b0824300061cdc2d082e701121c5455987dd0f9a121c55842e7955e18b412987910c9e2adc17683f7088e1bb42db86ed156e0fdc0c88aaf0ac2090c00182b5097e123c23d89cf059e0b9c4b68903088a160427c42e795722c740a9802b101610ac558417182e22adc17683f7063e2abc3168171156e0fdc39883910bc21cdc001824313c60b04173431f863e12145598319062a1f742e7431f955e18b412987910c9e2adc1fb82ed088e216437689e30b820c6418a86d109f210c4405802b04860b9c18f85b68c271c1c2c686808bbb0c6418a85cf8b2e1b4433545b7944219142db45c1955e18b43a28ab30fba1bec3e688030fe2225a2d0c775010a133a2c0c4310795158615a862d01b20acc0748ab90dba19a44b68ab709f2193421885b7079612fc24884b5120a1e0422344a1963a0e4a20ac5e104990f4e557862d0b410f1622c83c68643190c3208240861f048c5788124857f1b444b4839284071014195408789d2137c26a802f04a6021c4438ab10c86190406f82530482080c44086968407211c0b3c2cf0d3503c643b86971082211434d40df8c86094c32082410c5a2abc15a882d0275021e017853d0a7e135427480f101be081406f8aaf01e200bc29f84d509ca137c27584e902ce2acc557819d00de18dc521875d0f96201452d8a5914aa0a2c4d88a0d0e42021c1c9873103c219ac221820f12ce080c3ff8ac682cf2acc3ee8ab102ce022414784870f99059e3ee8ab110b2059c22386ed13a20b3c34d8847099e19ba102caaf033a094c24582b5040a20b415f4205872e1b444ac8205057f133c3374171867619a4368839682cf291c337414b878e2c7c1e240df8ac2037c19082530a7a03c4245802f0a7e14c429a84d509ca137c27584e902e22acc037832104a614f4078848b005e14fc26a84df09d613a420a81670c6e20b441a84cf04821d7440287fb040e027c1cd88ed12b20cec4428ab707ee052a0b8cab30fe6160c15f816702e2111c42c86ed03fa0f1c53e84c513a20c3c26741718112121425081710da22b6419d831507ee2ada15fc253091604ec55987f30cca25a42b9833b099e294c3ae83d3057e0a3c3e588350b010afe55b8a7d08c20afa2c0c81511690afe1e582c1048504ee55c839715c60e4206fc32104a614f4078848b005e14fc298853509aa137c27584e9086219944ab895d110a1b442b084151566059c06f8ab30fe6160c10d82150b0200e415f885f027617322c0c2150436090c2e08ac5083a2ac206fcab304a60a2c0a589b30c6e1d1c10288ed0486133c120839b01be294c04f8a7d078905c6223848506320afc2e741678a7e135427284eb0a8a05c41e987d902ce1f2c14784468ac30ad41908637156515163bf83d2864300bc26a84e914b60a02187c8470f5103c6017853f09aa13a40788a43061e296c078430f85022abc0bd816d052e15c455942819572104c041839282b31d342b840f18a7e03c43bf8321156503c60bd816d005e14f429f84df09d21354140802f0a7a135427284df09d613a45238a49061e094c04280f10106056455940f187a62adc55c881305da0fdc0a58ab707ee03c2187cab3155e05ec0b6874d0fba1634187896d0cda19ac0f38aaf0fba18dc426883303621d84126430f810e0e5c15a863685032acc3a687cb061e231414044159572104c1cb432182f605b4434430f8fba2abc55c880d02b10a061298a5314fa2ac404e8085078e10ac55b4237809e1512043cab9082a2c743358087072108be368895882b3104c1cc8393107218da0aac431102e2ac2096c2cf059a039a078cab705da03c424885b7059e0b34073c9d716ba2742042c16d0abe21f44ab8431156201c604e83c6805f094c29e853f0a6a135427284df09d613a40178ab9118a04b4187808501ce1e443bf8789148e290c26780710a7a00bc55c88c5061e039c2678883103d01c655780710676157c43e86d112ae10c4558809d07820b3c0aa806f114e2aca0aac96b02ca160c559821d0e9a16b40ac817d090e1f343a787d502aa16020acca2d13ad01c61e98ab9118a204c55b82ed07ee052c2c18159042a1c44038848508f61734223885902421bb42b0832c80e32ae455b82ed07a60fdc0a588c500e2090c01c831502a620e43688815116a03c43e680891061055649c828082970a2c4d789b310721d1431d40f1956e111c42c86ed02e227544e883f714620b3c2db40e7825a14fc3098237061e04b429e802f15722314129853f09aa13ac073881304822ae4462866f0bba22d439885b481cf08dc096853d005e2ae4462853f09aa13ac559875d045e052c368895d067610c40aa8ab70cde1fcc45a8ab101ce03c421e4155848605c43fd87f30e65052e01780851572052c41c8ab906b22aca0a5c22f0a7e04b427584e509aa08dc55985310a6a052c2428447113e05c42c1824302b200e40aa885e8297052c25082bf0fe60f4c121414b888e05c412180390fe6217c2c1821502960d2c1904613955e2acc3ee866e8b432acc3ee866e88c32adc22387f30b062ac40fe8133112510f6022812686b3296c31b432182b22b120aac21502a908be29e853f025a) (ReplayFast.packedGroup 6 0x86c10a8ac48aaf02442ab490f8dda083a486c6ff1565242e10b817711290a6655b832d15ba0a62407caaf0262203a017c417005d2426374829e87a721cc1e949059576237c33c4901940e2aca42dcd6b04d235a2150c85b054223fc67442a1854233fa47fccf119e62c1c67048fd9c3e38741ab88c9157102ae0f580ab03d912fe25f84b513a908be201822e857f25a436882bf01de0e3a47dc873144228144fe42d1810a0b4247ccab7009e109c19148f78bb60e6a47ac2430b020204030c0610faa016c05a48f1957225bc34541fd86a61be40fe8ab891db20a40ca869691d702fc245895684f706dc13d48e99cc2398c32a8e430d4912ee51084ba91cf2acc3b086d50d0501460288ab091c71bac51089ce91c3020c0f548df86ae231455c482390661b72410ca5b0e6e208c1ac86d510411afe46286be8a1b143414244cd9102220c26648d9940e207651084c68d7f296c40e43bb8d7e0eec69e8d3f1a6a2c5c69446918a7e16e427a41e78d22079c33548d784be071412c42e58022005c17282c508420f0240ecabb0a9e2db433b46e3817e1f2a2d7c5cd103905564c1815487e316bc3e543a587e21b8a1aec35d0749216e1508d008dc7216c37143b990b63ada1d9c3b30f3a0ee46f748c1876637aa3f7c3b31bd109a655982690fde2aba405c4891015040e5578133010a040a457c42b156122ae462873e91131b44444461386ca184a381c58f15651c0655d8a5b1499112e17b870085a30034168435f889e0d7a165c2f108960b2a366c77b0d9a1c0c14f472991861ca215bc2b5056d0f9e35d83e69153220c4408240914f29f433b489f956204ac57b8124908b0bb42e68285108905460a88ac4889b112c226823c913312bc25c8868912f18b4449c7fb0f121e2a444c96d10c90fbe73b83ee90d3098412d8ac490c7034c4314865955e00dc0814863817602fc1ff8aae8b2b16542cb831090bb2acc2c688628e4322ec4238720908b206c18c48419576150427d483984fa1062418c04b0255207e536867e902f097c0f746df884e0ff2094cab104fa034c213812887ff25b41ff462f8196033c11e40bf817e18bc55745e38bc61b7a40ac7fb11061c4c3f0481192da25722abcab102522b742ab405b80b601740f7480f955e01f41b84809943e1caa3ffce610aa7217473985528fe7008400c87cd0f9620145b580910b4d17663ee874480cb01942ec47e18f021f223efc021003216040488770827f04fc55847d580ca01b40f74067805e214a030c06100ce07ba3e7c021003209f42d345c9955e117459f85c8852b1d9414a47a98e121f743c087d28f4f012c19547818f0e1e1412045d980da017c0f785d90d35166e010801f003216042cd477598ea31cc09f8ab08e9f29a433f47478bb21d163e68b6b0f951cce43d85a48e4320b434b47159c0e2ca470446a98d520faa388c3b11c851c1e37d87fb0fa11be646486f88dfb038c37cc35315711a6e3e687cb100a2dac10644a3894615de43a85768d032aec27b8b2f09f919964b689628c631f245a787d0827304e43598aae871b0e343188c33032e317a1c6caaf189202fc619838c8c8b2ac413e81288c270d4c55c88c90cd1183608a82428b9f07ac03181f08b8334c46a345b78c1a202224dc30b16a2126a2d2c96116a2255a2d0c983156d166e21d87a68b03085c2d24205903608122b9c35b0ac3141c2804545919e234c12044ef9102233c4ac435f86be139615882e90f9d0f160d3800d05ee00dc1e244c5956e0bb4170448f92d2231440985730481118655b8299163e15b222bca7d0b51107e13e821b0a2a0274106440f819e1a121e9c8c510210f1611e80c50d090b9e2d686fd0b1a0a4a169caaf12e216543484233918a07f64b6895883d31b444b8885e81f70b4c4ab40df862a2c7418940898e6211e44b486f8807f00fc02680fa810f02643434085816e02e411e402f881e2b12004c4e909d6137c26a853d005e021c044800903d207f42d881fd04a60b9c04282530c86190406f8232810b021419d83c50b42133c394813a878b07a452989b914f226fc36889dd13b60f4c0378457078a2aca1e9cab901060e4a173cab1156e07a4559825314421cac4418881099e0b9a1e2c4ef0cc22ac2119c5d7048107f64628ab90826020c1c940f190b63ad2004c4e909aa00bc04481e904a6137c27584e50012221c321864101be2ac412080f1156e0f143bf8583094a111c0fe814b108e220434b40098112021c017853f0a7a13a426a84e509be13ac1198a4714922acc2528008846719bc1e988b501061cc455c88c515661d743ea87df1006276c4ee85330b36115c11985b2878b2adc12982e7898a05c604e814a80131bec3bf85830a8a1e440f48253088e07f44ed89dd00121f343f8880302e210c41e283c7141e157c33f846112d60b9a0b8c95d0b3605c2004c77f0f6622d43ea87df01062ae41e2859b145600221e2c43107890f4e3ec8ab2863f15cc4ac8875099d0b9e55c813b05030acc121420589521734432840f083e09c20f4ca5b050105c63688ab901060e4a044c02f0a7a14fc26a84e907a6290c044828b1566281c5598aaf033a18b44d686130409022627284d50a7a021c55784e909d6137c29f802f07a6290c524862d04a61e443278a47111205c427484eb09be139429e853f005e)) (q (ReplayFast.packedGroup 6 0xf022f3c09d124516161f786ef01e23b1476b861d0b09177648089f880a7014402945bd858a1a322bac5110a0613ea02fc05f07ed112e2ba861e882f23dc4544209813a247413b8208838720d452d81c28093012405c844a86830d0411e4033806e00ca064c365080e03241fe430f813a0c3a142c98310f62582133c267082e0a122cac0bb04be19ca2b9c6e70d9914ee5368a67158d1256289850309f9107e319864887b702ec55843d3906626da16cc8030cf500ee01d862c853b1e24383403b92da00ea131c7090efe1f2a130c29d05b2390c32a86a8829305d42fc41478122090a01dcab300761f7209ec8a9046504a6049813d07b602d201dc03b10f62acc5108a07098d00ee01d81bf036e19ba01dcab7007604a429d803b110622042674129828e08cc01d866f15622acc23e8495092e124c0948892828f00ec33784970926123424a847d09721e4c5588ab30dfe051c1e988c5029209542f0826114b61ff2130c41f013a1cec131892307ee17720a4c03b13da2acc37f80eb1041051e55986ff13da03ac01d8493091a125423e88c510421c14130851f0ae504a6069841f013a09f433981290e7222640a381490b2a19b229dcab314421caa25bc365080e1d4221bc1c50f95102655986ff140e239a1bac365086d0c763bd87da84c317842d981f50cea10242ca41fd8f0e17f20fdca75158d055e55989e10daa254c0fd82bc82831fec3e940f98e121f2a07ac36503f900ee249848d00762aec3b5836503f900ee01d8ab3110622043fd87a881d72acc3b285910bcd00ee55d8ab3091a124c38487dd06220db45598a210e562aec0de848d092600ec284868080772acc3ee8709140e21ec55b88e70ade12e424b8493091a125423e88731102220c01d8ab314421cac55d81bd1566281c3ee8709091a11f424a849310e615bc47380eb0a121a02075c96d01d61e74126403b957606f44b6814112da2aec0de8ab30fba1dec3b5850b0f3a093412a85e10b6607d429d86750c7600ec2ca831d07ee03e407a86850b7a10920a0c78b0f960fc44028ab104be096c13081570282026c25b857d0d9e22a2188c1bf039e1f2a131c7cb0c7602ec199826307e103b62ed88a881d717843b580eb01da0dd447881f50a7503ae188859501d6079a3fec8c5046613343fe41579576144c27e8157013a08320d5c1ab08b923f62f485a68bfb17f447b48b1888a17842d9426f84de096237bc82d0ded216e29585849047395c1ef8e58903322f449347bb917220623cec83313211b2e41184148b53149c28f85a88c230d9416d453b8cda026c4ce87bb08b90fd601a89c087d722c41264341884a180a0a8c6110a75050618883150282054214ec8fd1256266c42d83eb0f3a0a741fa83411cdd192647e86488c1323f4365455591fa15521d6c92b13360eb216cc8fd133624ac42d82d8852324ac14845759256266c30441979256065a2b5c99b0ad50ea64cd83a88017266c0058d131a4d134e2ba84d28a7715d429d49cb91fa389a4e4c99b1a21271e4cd8d0e938b23f471449c38dda1d6a40cc87b10312706020868489ff2aec27f8b1109ed1b8637089e112a526f64b6862d12b126ee04881248f771eec18849b59512238a40cc96d0c5a20624d8c62d0fa516162ba85590b0926be4d1892c9357281c38489f69347296c0418ab88c372aec46287048c1b02ec558411f8c360d72053c6ed0ea501a608f80a704850136034804d0c19267e214836e8e2b37c438a8df28c8f34dc3234237846e2ada4cec45d1682110a4cdcd05037e341a42acd291a6a21524c9c99315612666257891c84471cf43a18222932f03c4762499590ee21f41204993890e247c3e642218442261c559499193be26d24c5c4131315263e310861e8b2f10c44ae4355806a037a04dc597156501ce04d835500e52636176881b158a12bc196498b80720c6a4c4c62b10fa0b9a4c3c9df0c6d26061e48aef079525fe238835307310e864958ab118be1fe41d049558c5a25524bec51f0cc125e655b84bd05da0c8a108c581042125be4b7892b986230cc05f42279a3e34c449542218442089c073491f813a247a4bac7ef1bfd142e28f83530a0e11fc59a850a92e3026c1e0477b8ef61df4120422b87ee08ac40d496f832e317a4afc697048125563ee87cc84f7067c13d468f8e62020c347495393a62dcc4ea494d82860d24138494b82ee084a3fac3df126a1fd24a3c2cd0a4a21aa3edc7db0cdd0d1e70383471c11251604e893e92870d746a38d5c9283022c103493f87822cac1e14939809a227a1aec85b06b9187e42d861e872b216c1ca46c190b61b0216bc85b05ad24de53f88e28feb1fd4121492f856a26d4284892e8c8b2ac404e864486af0d5c4648ab880b305fc237405580aa01641e0405f8796017c1e0493388020d3c1fe45b79c0216da3d0cab1009e1e82498cabb11a219e2350c1c906d6026435047ab8caa390a32ccd4b0c8e19643d5492f838a1402496c50914ba07aa459ce0711663822495c5691a8d0a162828284925321f42d6854a91171dcc445492794b6223222cc16f02da190c2af4415882a2ae206ec7630ece116202bc05701b9249614a86d90579248e13e820d0142081a20ac41504490196032859b80fa166a411cab9124a208a490c737107e275a48fc27d040d1f3e04887ce923b) (q (ReplayFast.packedGroup 6 0x1f7425e804f0856036446487090cd226f42cb87cd0f96011c40281bf07120522024c04f097a01244f884250336193418284a6812f16e4253404385da02c429e8531166a14fc29a8ab1009e025c25e842b01b21d543ee862d04e619a445c88c3118e05643a681bf0f9a20145b580c7029205d428585170a3e02744358071066e140c3b88125015a08540a68043056e24742e682b909a20e744f1847484e712f4027842b01b214c459a853f0a6a011c2308303060e0ccc18482730e121f343e581bf16d60522139c80504f21d742d781bf04e51d5655787199562013c14485f8800f08a4003881a8b2304dc13840b185da193455887551012164425e804f01620ad42308307081e06f4335c28901d1103e4f884550dd218b43ee849f081e1f74503874f0c5a25b4463819511521634395866d0cd628742cc8718881f26f445482510f0e08f420780f88e33239431b4591956202c422a804f097a1c64181864d08c106c62c8866d036221323abc7570b32240e2f085c890132ac43aa8aaf00921a842dc4755812e1daa0cfc709094e067c3a2406180fa018239ac755141e1d5453489ac8b5726b42b185aa8c9b21ec40443b1876e0ec41914517837a147c23f44f78a2e267a074c04708c203a40a440fd84d21f7407e4305860a11821c4c7850f0e22a21bcc38906f213da2e0c7d90ef61f2a1aecd1d0b820d72133c4ab04cd06d61f3866312e1001e0da8006812f12f404b88c50e6a13c427085b11562013c3ef82890b3a19345588289009e17e2326caaf0cd225b4316895d0c9a10c41fb856c8e6b025c4628ab10b2e1c2439a48d792d215dc1f945978a7e1eec557866912da18b40cf84bd05da129c1828597046d1eee29f80bb11ad1cd639a862d155e2ac402782890bf1036606c80e9065d155e55881310aad1cd604b873515620a2402785f88e6b2abc3ee857b0f961e4409e46b981b203a414c45f9956210ac11a42e58bf2011e0238165866e118204bca33012e2abc316896d118a1f7415a80b108aa0d6452d89e115620b94213804f0cce240c09385910d7219b204bc2b514b6281c4d6828b0d9e2ac42138a33155e14f417f84bd037a05943dd862d15620a24027842705fe12f439a80970f2202b4454880911f11eee25382e50f760c1411b42e59562013c28f830f013a068e1728666812f2ac40d1819b047a199c04b4a3386ca101c17f853d14262ac246bc19f0506235a371c24b0dc528c631687ca945f351c1ca42738a0609ca514c1450485289614b89d094472aec3c48a7f0cf90e865578c49074118fe31f8ddc8cf70b3c4e944b785e612da1bdcde50cf50cfe19f837a9437024c0954a198f7e0cea50ac3530f29284e05e86de8d3f23046ff41d383a61a7a506c4550b7210940434a0b8e1a1e922d8ca5b0b61135e283835309ad01c628f80708def142452d86808aff260c22c857f0dee090237ac82d0de927ee2848a5b09ed27c635080490b711886317862093930bac36f49c7832e0e8a4e2ce1513192706283808303dd23b61a98109078d21be1fa823c80d7011403546179a2a347430b89c08feb394473243499a2a0eb42b4898e845724741a487f4845308ac114881a8d830084312c0910b4d0c76316888311020c7220ac191031610520fec62503f90b46009801505a11976437818911d90f16008800f07890ece36083b289a71b0432e42d785ae197219fc4d3067d18264e286089377271471e498d938a38ea150c2a113910e566b1839492ef33f44e348bb931a2ada102c4ab04091a463488aba8b8f09a42e345758aea2aea0e1c1c315711bde45d86f6892b125455d450b8a162aea41bc983156e10c441b856c925324a455b48159102205235fc6bf157509ae134826a806702e401946a1816e1a82374c7850dd21d02034c06d00d1245e2a986a71cc110f65588133087901de03b869e83ef254c0fb834c82470aec3464097812e048a2dfc07b0b7d1d3e4bb874e8faf1f8c3eb85328b0b178c7328584827f2ac409f89ba9227244c48b42d995060b621f5c3eb0d2527ae402827d0f9127a66a3811e922f245c4eb4903888a1cdc2f089028feb1fd42c04693888a1cdc349824c93cf133c40c49e5800a16020a4c51f029118ae313862b04811cce4c187328d471b9c35149df8ad6185a390c8810e411a4e41f88330d25272e70989ca93b7190445441418e26050202fc2cd00bd226663a814518e5188614182588c3f23dc120430f91322ac211dc6210c3d08d61878ab083b3076430041cd846a08ec0e649d190f627d24e6c3b91d89188639c8620883f377455b8df30cb6107a459ce071c1222cc1f541ab835619aa139c51108fd070613981c104b127062b48d46936f13ac26a81ea933b02fc12587c88c232aec28d8610933735841ca40c7837a031a4b8ccfb138d24ee2ed85b29257140c28043e381260f8c1e1492786d625c2478ce1113952266144830c8bdf17bc2e847fd92d20c8419d47f5868624723edc3a30ad50fce21883f312c119860dc81790cc118c63c486308f6315ac68f47938ee217a42c047398ad618621e5c47107951c1672b8e590f6224ec3fa46cd8bc224ec2d940a7814e082a33dcdfb1c9619d670889cb1c6d19ce39b89d28c932adc1608331065517de72587fe87970f2c1e382c10bed187652d8a5286bb35741ae45fd858a) (ReplayFast.packedGroup 6 0x23d2287c75d0c86190419084cf084d11ce15880170022005459a850f100a0b24000834509be13ac29e8473018e190c32087bf0f862ac43d28a530dda1e8c04e82068a1f0d0455b40c7867625944778ab30fe2200c06344738002290c4798ab10676190c3208a0b0dda121a1a5c017002200541a042c995660ac400b8001002a13a429f8b350df60d2c16482b109d2135423942c9955e18b436187cd148e133c4c4858d156e1a64220835f05921d0c39e89ce88e7020c209838e86972acc15884e909aa1f74406838f08262aba1a2cab309d2135426f84eb0a7e231446d88dd14922ae43a6814d155e2ac41a287d9101a22d4145834b0fb22ae440688b50516134424386ed00de282c127823d0562104c1c7434b8eba1ac42138886868b0d1429f8a4911b623745588ab30e9a053455788c51572135426f84eb0fa21f2c24388870dda11cc14f828b11c10d16275853f1566292446d88dd0e9a2ac426f82690fa21f2c24388870dda156a14dc31301be1b4455c88c514b60a6a115c217043208ac1a2834b04850e5e55b890b0513090c1fb82c305310a063688ab908e20e441cb8615050104ee35c813b022a038414c417f82fe0a2410944f98c86190427c4093812613a426a84df09d614f426884e7047a0f1c004843100fe256c07186d1072513e6120848b0bad128646286688133234444e40938126026425044ed956204c450d42d181320b42273c4eb09a20f5425044d181320b42250c009047911d652e88d11119109e3738a0a87fb1fcc3e68805156e264c04e86ed0d36085c1fe880b008a090c47e819f0a72224220ac037010a104c4b68889020610ec205c2b312fd101628f886a87ff0bbc2de43e988a6180a1dfca2113f10e4655c84a10721018e55c806d0942018a1decd1d10aa34dc32c43b58dda1bac10343b1803e00640498471078d018e0368063072102d61ea8093026202d21d7cabb118a153a1cdc77d07350eb62f8839a873b2adc1928b2706550d8e55d848b0a9d0036006840b00f61a1a1a4c6631565083e11e81bb02fa083a193cabb0f1221e2184c7890cf10bee55d88d10bd50b9655d8a7d12610b4e6248aaf1562317c3fc8348850725bc35d8ce912e20e8c2b586171a2a0eb42b4811e84f3006400d801d0c6908de42b8594800f0bb4003422988560b820d8c4cf0e7505d60ba819f05c9068e20f86a482b30fa41cc414d8fba28c20a4c2cf11420c8a09fc0b90d09001e25e800715760534558813f12da18b4462833b045a08dc19882fa827f2ac402787dd157612f4213814906c60c3c04e80bf01a615ec0d18ab1009e0a2404e81250e322334465885102b216340ba866d027e09e41fb8474834716a433081a282f320cc4c34159837e06dc0ac414d8e322aba021c4cf0a9d001e02184bd0e322abc3ee81790c5a001c29a8ab1009e10ac0a68719155e001c29f862d0fba1c243a2414d837a147c144809d0fbe05d421981250ee20fdc1938215065e184c16080710f2609e40a6803d05a5067e198839c8287281c11440078e322abc0bc862d0fba010c25e8ab1009e10ac0a18719155e18b43ee82db000e11542298ab10856013c384864d093e1d1411b862f06661e841d78308800f12f438c8aaf1562013c21582db12da18b43ee8709140e067c1da81b10e8a12ac37b868105060c14281864d09ee09542f08047046e192440d82430b92096c3598006828706f428f8289013a16743ef84f70ee210cc09283f7042a0c9c1978613058223f413c803d02860b4e16985cd06290c2621584bd0e1219341da8745046e15d41418621066a13dc43442db918a16c20bcc719155e12f40bc853d0a6a14c44b6862d11722ac4202895d0676013c41b897900920efc1de82db0e322abc0bc853d12da18b445c89590dd207f445442db837a1dc20bcc719155e1f74253862d02f2112445c896d05b62ac42298455009e199c18742db87fe256448a8919130a1d5c4f789d682f31c64557862d156210ac02787dd008612f43848a07076a06c437b82db1562013c1b285bd02f212f455883091512134430888e282f325f40bc830e85b70ffc4b688b9130625e41d883bd05b6140441085070f3a1052268c7891031129e507874e82f305e433344378bb617221dac1bf086d0ebe1da83af12f111d6160832e88af12a419a863a816310841b280b084cf14c41334433837a144c10d820c80930cc419b8048881f141c041841308160e621fec335045508a636a89e1069901260248228873b0b0419643898a3210cc1b74309859e212447c43078dda254a182c73713661e7428743039036173418c42fb957623145588a5b0d7e19dc2a78527037e1c6404e82890b4e2abc334804680870ad40218abb14b618dc46285ff0a9e26e43c78791057322a439542b78a46267a030c58100c2090a13ccab1027e28a202cc525059a0162139c7dd0c521f2a118ca07135908b6218842709f1066e6f285b71c0226343628e4f0c121b6c2c24149957622f422b40e9958a247413281ee81b328044fe40c78c6e277439a40b18186101c1fe40af932a0bea024c231045a090a021c2ed00862ac402784bd009214fc27387550fba18b430987090f9a1f2c4028b6b01d101263268043016213b45588049155e12f40278365015e0ad42308307081e19aa058c04306ca2ac40248aaf0c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c3c88995156213ac36c8087068a13a426f85310a6a18b42d2849b067610c404e893f059e041434b82b50df615e434d88fd007a08ac0f4410585ce0902038caaf01060a9c0558070818f2ac429f84eb09aa2acc002828b0db2021c367834509d214f42988535166a031c0f680ab043208ac00486c3042e086410d8aaf026203cc0e984130732110403180010d1a1ff4070815910bd031e559800509aa0a2c36c853f09d6021c0418aaf0c5a03e2043c269101a07aa01acab7097a0bb423040059562021c55780051566135426f84eb0a7e020c01a81ed013a016a01ac087155e00d451e841309aa2acc27480c700da0e6415a8230818f13ac0438aaf006a0b445238a3d068a2acc27484d50a7e14f42988535166a00242208215042e086c115813100c60044158868d0696103c55b80e10b02162c063875c81e72abc15882b3010a090c21d810480c711045578413010a08f44328037026e10ec2e682b3063500d60438aaf08261354002834509d213ac09f8583010603cc0558ab700e2294c52d838f00c60ac40048aaf042e00d2038caaf010613a426a853d0a6214d43c8878f132a074c10b822b0432002422081310afe01c41c28471021212a44c5407189d2074c209834509aa01c41cc83f30562105411e40f389d62abc26a8345027e160c10c810f00122abc04184d5068a13a426f853d03a6085c0988a5b14a61e443c789950afe21ac21582c505820214079413f8efe194a098caaf08260e3c1588034821f00245578083082613541a284e909d614c429a853d166a074c081838f056200d410b81ed14ba1dfc529410385da296c4558a530b06085c11581030f1e0bb4209849108f600cc11e82b100020ab426783211025040e21580fd853215b4022804b04860aec11e409985da0262043c087148e1e24083853f0c5a2acc3ee810f09aa0d1429f853d0c5a2acc2bd80870f22193c3c48a470fba13a426f84eb0a6214d440287bd0fe6002404e869b040e085410b822b0dda03f43c488050c5a2acc2bd87dd0f7a027410386ed0f221a6c1158217148e0be42af8ab70856202c022828107f903f60818ab7143203ec140843111da00f425480df01fa1102087c7090f99041e29e83450a7e25b431684eb0a6a14c426f84e915661f742508ab7045a08cc44286fb07f9040e176814b10d6251c2158471059e01144e7880b114603ea04cc4b50bda00741cb40878a7e2acc384814c806b074c1c9838f047a03bc12180350205016e3ec877f053a1ad4402820c800b2ac400282c9068a2acc27484d509be13ac29f853d0a6214d437d805b1562001416484e909aa021c04183d50721021e0048085010d016e557862d0fba15ec2bc814d00b6224c3f989930f220024047809d0d3610cc0f0822b042a0e441e784710b9a026407e8431085603ec55b40fd807a037c44282f905da25644938ab703d20b3c4c482b512bd00f601e802b0249026622083550479021e29f84eb09be135455980830132021c26884e901e60f441c840f388760024121823d0082049a04cc6fb011e028c45b82690fb207ba043c083156613a426a84df09d614fc5758413071e0e4c07784e7017200dc07e829d010e15e40878864810f021c10681dd020d021e099843b0b4e028c445829d04d2270202dc62d0af605343c8864e800b0b2402d8005013214fc55982c900b6021c55b86fb0f12291c1a284e909be13ac29e85310a6a18b43ee896d05da2574558843107f90266558877f155e020c0bd8087156e1e243c78791068a13a426a84df09d614f404980b90602012c09889690aee235c414865d12c2049c0a48099092203cc09f415980721602098caaf0172020c20982f1006e00cc43281dd090a04c444a808f02a5001629f8ab30592016c0438ab70df61e243c78a47068a137c275853d099e0c8412782ed02b21f744b6858d0f9a257455886990862024c3f981e7052a001409a822282b3093c5578093156104d648585ec81271e2427484df09d601dc11e800900de086444a40878f1e1e4429e84a1132a2abc5588087068a210c4168696810f133c190824f08b2024a02dc2c9068a2acc29f8473010e016c43b8843105a1a5a02dc53f156611cc55784e909aa137c27585310a6a2adc37d8ab1053e09a43ec880d10ce016c13484eb156614fc3ec84d5101a219c29e8ab102f606140c48473068a13a426f8969091e15dc32e80bf12c2296c529891102ce0dfc287405b826a02144ce800900de20143fd805b040d04d61768aaf0826203c1b885c5026e04d4159815906050a7e29f8ab308e62abc37d86e30fa220142ab8009156213ac168823d00960c32043cab1053e144c1348aaf059213a42758317010a145c03c80868a2f0b24559823d0df62acc29f829f0f96203417845138a7e19ba287c10108e102664338ab7087a02641e544738fba1b0a18bcab30a7e0a7c3ae880509aa137c275800900de1bec3e587d900b61fec103429f956618b432083210e9a0a7c376825315622abc16484df09d614fc350823d062e09a40ee88610fa10c5e557808315620bc65578413006e18f2164cab30a7e000416482b108e6143c00b801100020d1455984e909aa13ac29f853d0a6214d459a877f0f221e3c267874d0642204c3e682f104d21f74406868d10ce07bc557822b0826103c18b80e10072) (ReplayFast.packedGroup 6 0xa7443e871703420be436888491306287c4fe84ad0b5a04120d0ca1f13e904162a588ad05260ce408240fd90fa068407e41e194fa07845b4867881fb287c07e89fc853f0f5c730429d8c861c74381858685372a0445e861c85031c4c1df42798dfe0efa136cabb089214f4308426b8a3e1cec2458aba83d30b3c0f4425b92de01ea127caaf010a203a090c16f024108d61508ccf0545036e05f80da8137026c19e417582ea2ada117c29b062908b63a28992845305bc21340b185d602c20e0c25b0381030e0618aae8393005c1ff40c98a820322006c1c9001901662618058833f067c55b422384522ada110c2ed08ad011e0238ab6840728ac16c41fd9576152427a40b594a22aea03cc36100f101fe03f80b483df0da41f44149886205220f6c7ed094d07ae45f81fc83d305ec32e41b5836a2aca0f0c8a7157506c624581b083bb0bcc1758ab7144e22143c689f480630cb4018832283a71cdc126883f01cd061e0928ab28303174c1d64167921609e4312863482b31f7407b414b8daa1a2207fc0ff15710236046894082770c2455d41398e121702092c8831102049455883f907f6034c05e8aaf0e120534267876a824b22044418139024a034c5584125899e049202fcab700be0b3419641398e122aec09c8a07077d04e622a84530cce2ac2098c757155d049637d8125029a2aba021c043157504ae5038304824b02f4558402b805615b2091c4531576133c17d41218dce109c4d389d4822b3b4c784885a821f064c0c78a211241041e3bf8a5d0cf9041604d83128207044420c40ff85620e3a07eca071565030e061883d047903e655987dd0df615ba07bcab30df6239a079c3eb156d037e468882680f301e40e940ad956210ac09240938d9e119a044c5090a0e19f2043c0170022109428f83c0810325c43318ab280f733845598ccf0cc61f6a03bc41307d901963848ab2807f0714283886680132aec3bc8a7f08bd001655884d509d602043bf80f3000a003c00b80090126037a002c53f01021e243bf878f0f2201ec55b8ab30df60d1427484d509be13ac29e8b3500ee0bf404480bf010a019400084cf010e026400284a30aee163c01f874b04d21f3450884dc800b01ec55b84eb09be135429f80810efe1e2455986fb011202fc0328b3509d2021403b82fd010e02640228005066e00e455c8461156e11ec31d80ad062503ce03d853f01021e245598a47156e1bec1a284e909be13ac29e85310a6a2abc31687dd05da001455c896d045a0ff206fc5f30b35022603d8ab709d614fc040877f09d21e2403b82fd15661bec26a84df166a037c248847b011201ec55b849109d6020427480770f1e0c8400080330479022603280f30a7e13ac26f84d515661bec040877f0f12019403d8ab7068a13a429e842b063e022415f843d013103ce0028033157208f40438099008a0cdc01c863b015a0c4a06fc07b156e13ac04084e900ee1e3c06f8321000208f4252803281bf01ec55b84eb0a7e02043bf84e90f1201dc17e878f0f222acc37d84d509be14f459a806501be01ec55b842b0879037e04c813b091e037a056c0ad0da2080c43540df956e0bf435c80df02461214019823c81c3026400f806081bf2adc35c83310c75031e510837c81572adc25a82c7064500fe55b8045155e204c43a842b157208bc041803f071e02b41ce4087855e048a040c53f15661bec0a68aaf09aa13ac04080630fa209a40438019003e008403040878a7e2acc37d80810fa2018c4ce814d155e1a8403d8ab709d2135426f84eb166a002405580df010e031c55b842b048610ec022809d0255037e350842b018e037c16282c1047a10ec04e883081bf10ac04e83cc818f09a4433880d05b62ae2055c6a1156e10ac04e843d01320b0404383cc813316041218583011e2252043cab705fa10ac16080ef022a1e9c1a040818a7e2acc37d814d155e1a8403d8ab7085613a426f84eb166a20143fd809d046a0834022804b0432085c121800905820d0407783cc80f719345594071945a273a031c77f0d6900f65578039026603fa01ace630aa50016002828b1566135426f84eb0a7e1b640438ab100c6031c29f853d00c618b401e8ab705da2ac427584d51566001414586d9010e1b541a284df0a6214d402480350e62020c040807b08f200243618a43148e1e2410d8217042a01c43168431015101c604c80fd08f612bc06f891d0df615bc110809b081a09342218319027201c201acab3000a135414586d90a7e018c31684eb010e03e40318ab1148e1e24083853f0a622acc00284d505161b644db84eb015600d426a800505162acc36c84eb015626dc29a8531007a2adc024806305da2ac429f80870d9e0d14274853d166a104c07b80770436086410b80090d86291c3c8810309460e442d78313024211ec07e403584d609b40c38535007a2adc02482ed156213a41c880e115661e2410c8009042e14d4298803d156e012403182ed156213ac26f8045006a15e404e820703020b3429040e18b0203841f289990531031e55986fb0c5a027434d40718706214a031c03d156e2ac4559800509aa0a2c36c84eb155e020c15380ab0a6a14c402484eb155e0b440418b350436086410b800901e60d2c031403d95622acc00284d505161b6427580c700e214fc06387890a7a2acc00284d50516)) (q (ReplayFast.packedGroup 6 0x21a1b8c96f07450d8e51087130bb90d7e45c866486af33a44b84355955e25b431384368697220411488a8868b22a40ec43418892039a195c53d06e90c5e3fd876c8207297408142a98a4e138c48240a78ee2029a13ac769156509ae55d853d0e4a0dd210fca2713a1078e55b82cd0a3601540f1420f9576073c18441e7819e032c2268a21044e2aca036cabb110a2204441832300860464154405d80ba01b41e341e388a21c7c01480250645037e55b832b14420aca000c00114420ab4559400180022aec06f845308aa18bc55840df8002092c12380df0002092c12380bf03c62ae40f380bb1561079e557896d06da25720f1c2470496000434085071575024e3ee8ab912da17842e481e703ea0db418b400180022884107400180022abc1ed400180020a045038ab280032ac400087910f1e288415c8ab2800302441a0809d0196033c05f81e115720004167824b048e091411f821f0a4e083449f842b085e107455b8093017e237c43d8956812711b40f08ab9042a173416c891d156609d43c5809313121fc4245895d12e6078a10fc1e11572087c2158ab71566024c4c4848b067a19e210fc1e115720274167893f0e76087c46e870d0e762374559878b01261f74135858d109a1d0c15c4341817e224c55940c5848e08fc0628075135d0cf62dc84d686772ae41a9850707210c6e210819e862b220c1b1430b9a2a15a422542fb88262ae436888c512b90be63c4867c85b3104428641198222046449f41e1918a2042000c1e100022aec55880cf019616e45108ab3055b281c2654227940e14a20f1c9670a5902362148ac48003091c00086ed0dd61b9c5588a210e26247c0468a07156502364fe8881110606c2000c1e314421c4c0f08091048e091455880cf0196027416c80010e261194234871f089a247c15689a11445000649b89cf0a4e0234317800101ae02cc4358ab7125221ec11384cf11d6269421f42d993a62764232846914fe247a0f1c0d3156107860f081e31442091c12280bf05b22abc559872b030e220444184cf15621e2c049826b013a1fc4401848b076a25743bb89d285b302ec55841e3849602fc55d886d06ca0d4c55c835712ba25b455780bb156107860f081e315610b2e4b3895c8567221417689f4841f1c4c17241f78a3615820f1c091059a1834557824b048e02fc06980cf085607dc44181e30a4a027449f41e3957225b44ae88c503c606520fbc95706ae251a0f1c25308590786389824b048e02fc55b8a271562034c06780cb10f6274449480e312ae2ae41ab82cb047a094c475817385662aea0aaca151575048e16287268207149c28f867c81db086439740df86ea2aea051c8b901462ae2048c091155e02ec55840a983c22aea048ca210122061c3958ab281232ac404883150246092c05f80bb0152037c16c80ed0496048c05484d705f503b655c8863130a2ae445c8a21156603e43ee8a0703da111409885b303ee03b206fc96d1572135c17d40a98f7202ec18a8123049602fc05489851706037c51081030f1e1e4415c8ab28207135c55d40df957225b44de84ef11062acc07c8a0703da111409885b30ac60d32054c123049602fc4318ab9014602a426b8aba8147234446a879481231c4c091824b048e02fc0518ab101a60c2c17c8a2101be2adc3c78791012222a425a89f481bf032c06780df0246092c1248247048a2aec28e84fd0636005c42c81e3041d024617c80cb019e037c0918249048e09143c7879111520cec2188ab705760bb40aa810308320b1c048817304790cee4d58ab282e705cc2f642f981a6048c1258247017e218c55c830911a202a2172c187040f24044fe40a395621c4c06f8123049609241238245017e034c18582e504a621640be819d13621fc4401833d156e1c4c46882fd0a4a225410380a30122044408983f70912221417685a513ee0be44bd833b10950cf655d83090702147455c86f9040e26f404f841685cb2adc06580cf047a0c6c4318ab906be0b9219dc4b114aa294a18dcab7019e032c11e82c705de1c4c06f8247048a040c25a882b140e2aca081c4310646055408140df817e037c55c831b156202ec55781eb0dd22aca18dc0d3156107f63f1874e81bf092c09181fd09ae037a0fec2470496048c55d851f03f90c6651082b8862f195c32885b283d725b40f588a905b10c5618a860d155d0c2e43d8733061623541c043159566281c0ac4309957614740fe41418f020502180c4b9060105660ac8ab28607281c55943018a320dba17eca030fc625cc52c867e85f3285c4ff89f885e321ec3a442e395761e3c17241238246094417382f10b72033c55841238e26288455882e302de0624129862f024627e45038ab285e31c4c51089f9140e2aca173cabb0f220bea171ca2105722aca16cc95b1706256206aca210dc100a606a8029047907663898a2113e9073655788f70bb6246c2e481cd08ee0762149c88305250b46384857085932314380419b957238bc1eb819a85870d4c23883cc857f1fec3f042bb8042008c55b82ed07ee0b0c25a82988567146c2a642b19576149c0e784fc855f14dc27b42ad944227e20afc16102be197c27b42a78a1e0e4a14ec38b0485089e43d8550834328841714105920227f207ec8d1130621f407e810512c5002630b822714ba0024694410581fa) (q (ReplayFast.packedGroup 6 0x23a2015c02b156e016c55c80f50c86231452d8a530e52133a02dc05b06a6147c0de80c500562adc51680f50c8218b4557805f110e1b9c2a38ab280bf017c190807709f1017e0c4878f0242294a02dc02b05e22ada015c42b013a147c07a80bf005618b4557843d11a2016c015864311a2279c44086f480b72ae4018851f037a141c2c0807f027e0262018c02300bd00ae03782ed017e03d4321862d155e10ac21e809d0a3e00c40df877f1486292426780ef085610f404e851f06a6136c55c805b0132008c160806300560f0c394882d07be0f641ee82670442067c34780da81df0f042f48947059e160410586ed1442273a018c03111be0d4c5298a5b157100c60188ab9118a296c529406f83b2288438989f901ea19041a28881129e1e3c11489a914a5016e215851f04321adc2768583009601bc21240318062027428f842b0bd210f41d880ef09e2136402d809881df001426b40a19562013c187402b813a00ac55c8969105207a42b283c307c6120a031c2c101de0f0a02dcab31562018c02d8805090e028443f40f5956603d43208a21057101de083872915720d4c0418076820f141c4168ab881eb2acc5238a3d0e821b3c4df8a071365010655882430876010409340ed85161cc43cb88b481d323141b640db897203a2038c0711575035e7178ab90d4e0a7a00bc017001e004c55d85b904d5031628380c4819722e414240c5802200142248500816714fc11b40a591e2272c38a86328137101c5094095830a05b40c1871306420afa049c97b0595024631685d8811f150c3fb408b819616fa040c35303ed01d65598a07057901c6224830880db37cc55b865b0d91017e00e82c10585017628e85c2806302ec13e81cf080a027428f842b0582248c018805704850166146836e80af04cc022812e80a70074205404d99c2198c1ab40479172235455c8507002313ec59a847e801302fc023805314420024559872b0d5e1e2a004c04d06fe014c0238009000210c40488247049602fc3fd87c10f6a2ac406780bb0196027402b80590012092c26b8057012200440298ab1013a02ec3da87c11006011c17e8a21000210c41238245017e01744a4893d0e76153c1da893f059e274c4d385990e6e0d2c2e9845c80bb28843958ab280b32ae437b896d094208cc462861b0b52220c1628253027a17ec2be8199039a180404d83290c09015e07c804680a70024125824706da0134023805315721a0428480bf137a015c4f68ab301f20c1404980bb1561015e51082ad1565014e125800902a901365598a21030e1caa023caaf01762ac2004cab300122aec023845308aa18bc5584047940e0a02015c51f005500c604a805d041900ae1a983ca801300245108ab3091a089a004c00901962ac2014c2ed008d002600480b3005218bc558402980561154014825314422acc39582b90f220c52015ca21055a2aca014c07506fe002416080b3048e08fc2848a5d14b624b406281f115722abc1b1824b000210c412282ed005212a425582b70b02085448e8109081a2534558402984960004218823f048a0b6415b858104562acc117864d005500963898015944227f2004c0250a4e00243c484e10cf2237446d800100222524510870d0dd6117c4ea89a113f9002600480d3156100265588e6d004a149c27081070ad234a41c686bb054234546908d351a960ea435e80110bfe2ae40488aef0a46145478485931d7a3ab400084311c86091c11f8245049602ec557800915de149c21886ed011607fc317802901ae0a944c083d50062011400a8242801303b43978217042a0134129807500a60114027810b08e233841e48ce904b6237c15480810012186405a8791072a047c284892d09460ecc460837706e637740cd83f71dbe09c4422404d8e5e085c218862f0052035c152898104220114026889e80a7149c27085ff1572024457780010862015c000847100a6221417681d880af0f2415487c507ee0cbc19288a30565014e2188939065d0136026832e806310c4191814900e10096048824700022ac4012843105b62ae404e893e804b247c435808b01ae18ba00ac08f03e20e1c0f940118c1a2abc123824b004a01540088a21096a0ab4559401180222ac406981e709422ae41a884e480230164292824b048e024401280550c1a0b34000843100ae0ba400b8011002a2abc05f80310646014c08c811115720b14462806d0465014e008801500a5016629280250122091c00082450496017c1258025002a0da4227805913c60724181892e80bf0154218805f0e2616741818327144225244fe405f85d205d402f88df064d015600b80111576113c21640258002009444d8054804b009402aca210e26081a012c0f5096a036c05280910c1a2abc16680010862091c12280bf110a0b84018832d004a015408d88931565046e2fa852502fa046c2374055847a149402a40f594420ab455940db83ce2ac2052c0010862024455d80a50892118c0f1889b03b1029612480bf0496091c55d851b09ea183455780f51442220c44088850c2600042188245014a12d41568ab2814b2aec28d82cd017e00c41918025085a05f4223846f033a02940a086390539015e3898a2105c9014e029805701b50dfe38988fa86fb2acc2c6884c86eb1b1436387151bfd0b1611e84250bf9021e215809d058a) (ReplayFast.packedGroup 6 0xd2419583290e6e0a540a5434981160cf2194c32b065209321a3c1310259002e0b1800a862f25b445c895c8467065c119420384f22aca0f4c9850405068e28f809d0d3500d66f98e431bba15a4694894306f6390c01a81e90345033e13e80ce820b221408242ef84b60cfa124c1cf06a6147c177414994420522108c2110491061e18b87ab030d0abe36c807484ff130413f82ae865b2adc259833506590d165598a070dfe24921a0c3d7062d0c36535830c86671c244aa432986522ae2197ced3064d06c63c081b086571b3455c4329906624d436e42a19db20a8214fced9053d0c9e76c852a864b3b5c14f43239d663b02153ceb10d59061e0c382a6863715541534317830e1b4a052c0a51c710c3e4788e38858709a412f87ca844f1e04113413d8a6e04f2069c54101a50a1e50482c2827b0a1c09e400d834a215c317800c861b25cc501867e8613220444187fb0c5a1ea2045c36101150a4e2c4859f05250c0e4418ab912da22a42ed81f281ef2acc3ee856f01ee1b2a16dc2db157106c60d8824085ff18a430f422595662ae45038a6f04490b7e11580a6844b2ae42f282df01d6089217dcab30fce0bea17ec7cf072d08fe317823e85f71c2c42e40cf819e2ac217bce4307ae1e7a0d8c6e50ab5060e0c1816d0361016625c805882ff0274292817e85e31c3c35142ef8856179c1e542eb9572116c29d868a84f70f5c3fa4001800209ea174c00719a10b962938340851309f426b860b08a61154172833c84c72adc16688af065908fe177886e840f0b3428d846e83930a2455b41bf9c96098c33a40cf819e081a0a6cd290ad207244f441458c5a1f740df814c815b2ac402281450159034e069823e85cb18bc10341c999c20722139c12504e509c649f82c10b4d07a668a827103d10b6e458824c832b06542f742d98ad228ba0e4cab3199e198c0e442d786fa0902048c6fb0121091e1a78543048d0ace75982b285972adc55982c9944e21ec162ca07098d052650386ff13f103c62c980f0828305040a4416182c2215208aced71d623b04078811484630ad436c8a5d046102a655d88d1015107ae36c8a0703d509e6503827880af10ac04e8056858725ac3f4881e841f392c107867485633ac415842b98d563b5215bc3b90de10ace1dc8ec681e303c437842b181e23b1a154ce511ccd0a9e72786d6854b393c733415b82b60eea005c00b07750a86784855882a33c240a8429f9e16156212dcf0b02a105761538ab8808f2344023413d82ba04f2097c183025d05be0b78aae83c7078c55d40598a46016206dc2e901b508f611e825a853b1554369429782162832142c41d0b2109ce21082eb1265096e6f88ab70d3e096a138cd3f043a34f2135c02300420d1a107c18b031a083a131c01900360d1a12dc9c50c7e05d2125c5f10baa0e6a039c073078a1a420dac641036909260528e3684731dfc23a41fb847207ea0c4c8f10311036638480d8847b1a7c11e41759bca05d20cbc7b113bd05d60ba8196848f0bcc200871a83c706f4285417b80321b020b7c16f02f6078a122c4490ce508fe1ad8401139108ee6948569047508f632d89c4846b15a41ae42338ad2250a02dc05b0aa508be32a8e431c9508ae40287fb0419010655880b900810186010801f003209a43ec87dd00c22aba0b4cde502d1013e028804e84530f0c59783c8844f090414b89088423379c31140d7956e1934559405b80b6035a0a3c1470421083e459865b156d05260a4804d19a1082e166852508562512104c663138e1ce20cccce10331065e4e281970e2a37ea016cab1013a00b2103cab100960c320dfc1bf0d3507fe55b833308360cb20fbc183030a1e4413941f3957206542d94149829225c44bb88ff06e107c6293851d13ad07ae126873707a507a64c783490e71079e55b82eb0635013e027875283a30d4c062405d83a201720f1c6290fba181a0e6cabb0a7e083a062c51d037a03120e4c3710e7101662178058836b260c4698956834f00ac0cec7890f91066e38987c8827f04fc4b8897711fe271a0ccc0a119d225dc0268cd1138d065e70b898c8313385c4dd41879c2e18220bac8c11c0105ae3f7837482d31fbc7004163846a34820b0c2351a45002e11a800a82bf0a84690415b8542002a0a4c96f07cd05064b786ba827f065c1f34047808e2aea09ec15b02bd04be0c4822880bf1c4c02f408f85fe023a091c09d1071026e175809a82430cac55d411f880e0bea08dca7d056104661648aba822305a40b5816302c20822085c0cf05ee069c1fa401180222aea083c53d096d01ee03d8ab281eb1c4c10f407b80f61932050c1970d7501ee03d8d5305ae028400581070776348468a888b1565028615086bb032e317a03dcab70012333c15182a118be065c0da80f51a46134c3238d1f014201ea084c7d90ee60c5c29788870f1229fc0158678820f34a400585690d7903d60058d23077503be31681ea81b70d44091407f915227f203bc511125501be3ec8262801b004c006405f8ff618c201bc6e70a8d00ae558802b00dd00ce3ba88990c96183a015c02b0c5a2aba015c05f157200ac05f809d00fe2adc03b878909e21154229869d047a00dc0198ab310ae168c383407f80561bac07a8a2d00ee11244e7884306421ba4559407780be2ae400284d680bf0b6c015405b8d4e)))) (q (q (ReplayFast.packedGroup 6 0x288445482c4812f01cc4f4408994fe0be201fcabb0f1229fc462867880271e4418c400f834a003c009853f012d00960128105009100963c487fb0e260424012808302162aca012c71314fe1e2404487fb007e219c0db8a7f0276237446d87890cfa0314447894f044e26a4012410984d204244d88aae807f00fc0d3406580ca0b0a084c25f0211052e6ee865b00f61b22098c13f19c2198c098410984d2127455940cd956e2ac421582d510e2090a062c7fb0335017e00680cd021200ac062835b09c613cc55c88190f1e1e443898ab3155e017c51082030fba052c3e68ab1057620140b340c58406042406680c5001a2ae440c87910f1e0c645594109840609b4066c0cd02071c4c5578ab3006e07dc18c40e7801a1cdc07388470e1a2abc55987dd039d03361b280cd001a03545108ab9155e2acc07c8a0701a2071c5b9810281a32ae400688b9155e25b40c8819305b50336165820305e62ac420085070dbe034406685b909fd03660de800d0e6e09344f280d882070c1439b81f10ebd03664a981f1121d01c64cb810880932acc557862d001a01c40248103156501c655c85e512da22e41438071144207a4199831d0fe20d7c4bd80d905d5073e559800d155e071c0738761108e0b5a0e3c1d3001906fe1468300831b08f438a89c4830714d425c838880e733840394109864a1ebc084416f864a0426197810882cb3ab42c981d082730a342ae407f85ee01fa084c25b067d01fe3db8e4300fd017602e8084820b009c559810389920c640b681850c8204e2067c4af08c1027e12e826e804f009c04f81091565027e01380cf1572231439f8527036e0bc45598a21013e1caa067cab3019e104c51080270e261dfc06382311562041413e823902de040c0e28164819f2acc55b887b14421caa03fc171031a060a013c02704f22aca013c027156201fc55d8079019d06b602583c4819f2aec0e78ab106a6147c0678690804f2ac455b8713004e087a039cab3199e0822013cabb00fe06fc1a9853f0176073c28f80730d22009c12f8670813f281c53786d9100e0c843ec888311521dec16e81c70ede027c21c822a80ff2acc55d81cf03ae002403f81ad04f101fe03f8278835b15cc3ec8a210e2614fc24f872b0632276c3be825f07e103a628f809d0bf20ed4027407f95622ae455d81cf0a7e03a40eb87d914421c4c0ed8a6f0812281c26486d90e5601fc0d689db049607aa0edcabb0a7e021c436836b0165075e3268ab683a31ebc192832f05dd0416082882e837f075c2684057817609f402b419586d6177a035c13300d5060e7218e2d15721e7c15281bf0e0901ae01c833700d5060615d85ec82f322943ac41719c5a05d43db8e2d15721e7c152820f03b504c64e38232825b05f410340d39c860f5c2fb40b587de02a63fa822f055101c60b88049801a02a455882030a7e2acc0388ab301a60122038c1b7121a2abc05a82fb055e1d8c3b3812d00e2132418c85450c5a1df4559800d155e024c3c5818103f604c2096ca071442003453e88d10a5e29740968a5282e300344868ab911722abc4b68ab30fce0892098c00d155e043c1a2412d8f0601fa05ac7eb061901261648ab6805b1c84006c02d001a2aec5578ab30df600dc0fb8318805b003455d8aaf005a225c559402d836e003455d812d156e2acc01b86fb156209f421580490012281c510872b00fe22040c1802d02c9012655c800d15762314557896d14b618b41d780b50f1e29e455981790fba1bec0f68049052a04c41ac882d06fa010a0b7ca210dfe2aec2978a5d140e207403f87830629059604e842b04e1052e2dd872a825b0b2455941159d7a27347568593022900365578203001a14fc5598091037a2ac428f857905960bb4215809d0406124c32680ad033e169a006c1bd15660034085caaf06122362056cab7008a0592045c781032a0902024caaf0c5a25b42f0816f0b9207d40f9400d9562147c1018aaf001a2ac404e851f04062acc08582cb05da04b4056836b009216e4025808b015a184c557408b8116086410b83f7091a1182045c6fb028a2aba006cab903c6074426b835308a611541658405059e2acc31687dd0df60034361822d148e1bb451089ce801b0274101800d011608fc1244049815a23245588ab302160b2c096820300b20bb40f1851f0dee1a04282814b02e2012437d8aaf0fba18b44b68203140e07b419982d114421cac44088830b5608b440182b50dda04c401d829904c619ea0b8cab11566042c165812d013a1bec557851f0289052e3098aae815b2ac4559810b059604b4101805908560bb404e851f09ea13ec20285e90a0a0b3c0a58581009201140b88003155e18b44b68203145a077c40283b5015a240c12241df955e1bec4aa4171891a11820a5c6fb155e02740a2412d8406021c215809d0a3e09f4004820d025a0dac42b825903be1a042dc80ce825b027428f827d041a080c43684fb11fa079414b410b95662abc4b68ab1013a147c1018a5b02f20b2c176862d0fba1bec07c81ed0216184c096842b155e002450388210c8a178435985c8825b1b0c3e681450fe608b45238803042e1bb409883f7025a12fc14c410b955e07b437d87dd0c5a231452d896d080a042c36187cd148e200c1a3410b813a147c13e820d043a0ed42158203155e05c447e80030216) (ReplayFast.packedGroup 6 0x45c44188a9034e0b9c55980e3156e186c55c8e2f004a39b46f980c71bba196c3db867501a604541058ab0804b2acc062806f1a2a333c0718ab70102002408f80fb0902042c01f808901ae24140328ab90a1202ac012841302b9047e5598ccf054601343318ce106e2065c0a640eb9562317c3fc8282818b2acc075800d05ce0b8c06240eb81c61c6455b40e38c9a2aca065c3ef00e1017e02f8aaf12da032a024c32300923ab415c832680a72ae41be80ea805700ac1c740238046014a024c04901c60a8201ac10100690076080801c823b0c440d141198df606c2045c321011502c6058805e822f2204395409f836e027a089c28d0305044650181fc8007112400181cc820b000c0aa4103837a000c24a4027804e205a037c02700de2aea02fc05f040503f668a818a809303f419f4027804e0122080c105009103f60a8800304b5004e0098aba804b009455d4071800601c207dca7f157503b6001816481cf000c0b740e380060a7a070c00303c5037e0fb8aba806f00dc55d40d7912e2aea00bc003002d004600180108183000c09040558006015205cc00304d902de0018172815f000c1bc40ab93462aea04dc0030d010216001876a80f3000c2164077800613f2034c7911575019e4628aba80c71e3c55d4061956e19345594005921602740028135065a16042d380e100fa04a409c405d83aa08aa020c0071565004e020878f002501060018118806320143768051035e12ea001c0030405007655b865b1be637742b489430f6e19d468a823b006a107c32a8916800b006400e85ec8007000c0ee836500be00142038751156100ae43381008007035c00180610205000e38981b300c200ac034800500062ac403c85070a3e0274215833d006202e421e803c8007018401580691562000c53e81bd000a2ae417680fd04ce01042158ab0808306fc02e8019003600740228133087a0cdc020856d016e037c40585b9095e1bb428f83a7076e044403b806680bb2ac404e8ab100062ae407e82ed14fa00140df81b304ce01840158069037a147c02c85810b4e00f4115819d04ee140c376881b1016288402740598c92067c0288a21095e0b7c10a821b123a0f640c9403d837a0172001c061005601a40d981bd000a147c558809d00b210ac055800300c62ac4043809d085600f4022814f0bf20214402809a807b136c20282cf0856027428f85e900c200f40158069037a23f42c08805033a1f243768a471442273a031c0631562021c04e842b008a053c2fc8085100a026a031c06300bb026402e8ab280c7099c215809d0a3e06f403182c1044208a41ec83dd0b95026e030802b0f92094c04d40039572296c462851f037a018401585b512d220d450281c3063e26444d68201049a1f2c3e480ed0006201426d88fc81572ac421586a1013a147c0de850706a600c419e83b1017210f404c409b80262aca040cd530262317a030c00515620184040809b01a22acc01e8a7d1572206401b80aa80c300340308237010e0b2a055caaf01f21e44073409b838a2ac413e80050596020455c8595051e20643e08a2101d10206165800505122ac2030c0c1032900f60028449037a00f40408ab880bb01843f9403d80562ac40b3809b05962acc37d80690a3a06f417681cf007a05ec10c87f3100a225413480610eba05f440784db0f221e3c1278117023a251c05780aa807b026c0de816705962acc37d806902361474462819105da073c25a804b01c6047c07d87c90586201443d83f705da12d40e48299030200f4163811300b903ee3c8878f01f602b40e440698f121fec3e4404b88620bb40de84b50a3a112408d83f70302260c45188a5128e0b3404e856704520b7c025804500d204b421241cf8df612840e741918df62abc0c884a10c5a073e3ee889303c22ac43f98431057604d20d9c1050091026e02f82cb000a0d9404d8ab0833b21840ce889482cf06cc0b3887b156d059e55981cf0a3612d40d98885038a2ac437d887b044602b4028816705f9073e0e7800d0f762ac20e8c0030eca090c15e828b0b9d073e0d981cf11521b9c2a341cf859a146c0028449140e296c25a81b3110a071443d81cf03fe09fc0e888c50be219042e8879083a307440f782b504022644126800305fa2ac20e8c25110ae200425584a9123a048c55841cf899a0a6a0a7c14f156106ce5598a071039069e2678aba825f1b3c097414f8266053a07ec72901fa279a02fc0c90a7a017a0d2c25f0e8d00a655b84bd0051066e3318ab283272b140178343050906460068aaf110a0bb42d085a4811b106c046415995722abc4b688b915661d942b782bd0fca1b3c3158093052614cc12083550bb606cc2d9869508b504ee43d8a270e55000612f800082030e4c08087d5109d03ce349833901e503265588365019103ae07c8ab302b21a0c22286cf086a24ec12040c981922abc55987dd034a066c0648203001a064445c819301a22abc4b681c501d6239c39b813a834b1bfc559419b940e2aca09dc13b14b61b2a00ac6fb140e00520c9c247040506461018247157103263c6842305ea03220c5c19705b1059e3fd879a82371474485410f8d960b6c284811b021d055e55987dd0add03460c580d082772ae429e86cb05b614244fd883f05ca2102084c737001a2abc4eb81570f5902260448aba818b)) (q (ReplayFast.packedGroup 6 0x2adc667813f0f3227a40038072801f0714015853f059606b435085b90136140c1768009016e015409e84b500f20e7c42b800f03820812000cccf027e3454694856900021e6404b40119572020c1a9802b00122ae419d850707560042014ca6301b90096025802a803b00ac4f689bc801b354c6678c5f027e2acc33181b31a2a08cc018809107410026165802b001a00a40e280090a7e2ac401c802f001a2ac4350802b005214fc0e28025003a2acc37486fb0ff606b401a85b90dee0c6450382ab02da022c18240399572020c08281ad141900d600686a10a7e07140d685b9140e1bdc403402f804a007455986e90dd61fec01786fb0e4628843ad402f805e190418c402f803a1fec55986e90df61f4c3c383188053007455986e90df60c64013c16d030a190415f4025956600ac00e86e9001a2ac43dd804c803b00fc01582ed001a099c558842b0226147c0de8ab30df600743268034803b00740068ab1017e10ac21e801d156202fc013800c803b00ac0708ab9007e010401f801d005600340d98d15004a1a8404380b31aa6050401840258366345401f801d0056038455c85691a523174027879900e627a200ec713007e00ac012800d0a3e06f400e805d144200bc0148ab100b2270c44a402f9442005c0d981bd0a3e007402e8e4306fe00fc32d802b01c238b46ee80251be61edc33a8e4b02960bb455c85691a523ab468a8e6d156202742158057112a0b7c2c981410dda01443cc81610eb60b8451781a91d7a05a40ba8705008a01fc3ff85e307de0ac415b80ec803b085c10a821b0432009401f837f0056003400e803900c212bc25c847d005e054a030c0250056003400e803f05da02b4558401d805600742c0405984ea01aa02bc02b01c22ae40038ab2809f0664174813e809b025418c4049815209ec55c4017805614f41b28017010a114c0588060808f0acc756859301e20a9c07340458312061a021c87b156e00e42158ab7008628843958ab28087011419b888510e621ec2b68313120211f414040239562015c002400980120b2a002c023000900fe55982c9156d00f67178ab907ae0a72018cd29046900ae13c8ab2804f2884013851f037a160444a809d0b4e00c414681b30856049c27681370132157419a864d019e0ab2013c64d156d009643d8a27058a2aca011c0230c9a2aca011cab3003a281c3848a2113f1007655b80231572004c00e88c91172147c160886b156100765598027004a008c015801d033e2adc2158ab0803b39b400981b31a2a2adc55c800719c2058c3318873066237cc0a58ddd104638b413584b5091a11f42498497095e3af431d82b5021a3ab4766803d0862257436881410626333c1de8371032e03f44ba89c5053a178c37781030cc621cc13389ed156e06f404680850dee099410a8711135a1e7c41283ef01ca027c00e403d956e004c25c8493092e27cc4408883156e099c0de8ab10b2a0afc28f8035813a0162015c013037a079c24680c0804f00545594025910a2adc1768713144227d2011c0130826020c2838022800b2ac40098005020e080a00ec1b31a2a354c40a823b003a107c4e686a50d520122002c035004e00141bf8ab10e2628840158df3029639b432d8ddd0b263af400981b30b02345462f80a102be06f428f8719013a0174012819901d22ae471683bd04fa19546a9899b12ea2714756829d0bc61bbc6a98c5f033233846ee81b31a2a2acc6678663058a05144e38131102a0b4c0cb801d042202d40384035804e00141bf8ab10e2628840158df3029639b432d8ddd0b263af400981b30b02345462f80a102be06f4721851f0e3201740128ce1033203a471683bd04fa354c4cd8975138a3ab418d85e30dde2acc6678663058a06844e38131102a05c40cb8035019500ae3268ab2804f2adc3268ab2804b16040de8507010627040138042800b009401f80130a3a160455881bd059a0274215871300562214002800904fa252c0664005910a06cc0de851d023a205413480048057004c0d981bd0b022ac4389809d107600fc21582cd004a1474015890b0246169c121803d04ee0a3403e859b02520f842828a21117627d2015ca2113ea10ac375804f0989009601f8025002614742c08ab1037a21ec023887b0026289c0154047928e05fc04e86fd1076228c452871302f2029a021c1a5007900fe55b864d156500ae28e81bd130606d44ab88cf008e2892012c013007e1c4c5588013019206f4021880513d61f34015811b0f0a0092021cab1002602f428e8581037a155c1218177013a084a01fcab7017203d2015c0bd048610ec03e84070b8d0096064809506322aca009c043156600540128ab300262ae41a7806f007e2abc041840301c62adc441888112a209cc09281a70932019439680db107a06ec0154043804a013428481d9110622044a88042809b040402680670e02018c03488a903b10136012803f155e2ae40418407069e03fc1b381d9110622040d38065018606e40158125156500fe026803f05ce0b8c45480151565013655c8013156500fe01280e3156e2acc389800d0292005401b808f01be22a2012cab300de03140718df3004a198c66782a3009a34540af83bd19c20dc407e869f02b60ecc0368e6d156e004c51080c7157238bc6ee818d0cb61edc33a834104f60fbc1d282c5006e) (q (ReplayFast.packedGroup 5 0x3c07080d0801f003c126400b95661932000c00d038a243400282cb155e002400180d500020cc41fb82550032141c005852715121f3a005c1c712022acc0d9856f04d20742000c005155e002400180d500660034015853f00221234000883f002a093408280d0800300ac006853f002e002424680a300020dfc6ee8df30f6e06cc68a8ce10016058c0028c4702820ef426982cb0cb61b2462f82910336065c16c8169031200bc06a8ebd038a24342c98aaf1cda26d46948ccf02ae0c2c20f80a500920fbc1d286ef003a25b401d80af021d007675e80171cda38bc02d8ead00e1006600b890d000a28845578009157200b4079818f1566281c14a81ed02b201d44c286cf0c560c5a00ac90d000a055c5574011800a00ac0088aaf01f1004600880e101a100460068009000a00ac16582ed05320b3c4da827d01aa288405680d88007001400180d115720b2c015800d156612d422481c50a7e24341768aaf0012055c0a180f302560a64284846b00ed000e01580030019003e41f80d8801b001455780170c5a06f400481e91442003440287fb0fe2003c45c8111012614cc0088017001a00140078aaf02221fc400481e90c5a22e40498533005626f4441802d12da0c5c3898a210596009406a895312261b9c17f88a90f66072c0d5844501c216ca008c019003e00840bd81470a3a0c1a007c02b01c22ae2006c017000a2abc31687130f9a1f2400481e90056003c45c8317137a024c00e87d7069a07e4070800c801f00ac0708ab8800b00146a981c500222acc0078ab7001200146a9872100461f1c0978320801f2acc09d4005800a1934559400599c200141bf8ddd000206cc68a816318be06641de899b02d201ec0b58ab71be6196c3db8189005e00041bf8ddd1be61edc55b865b002e06cc7368ab3199e198c169841f061e01241f783a50052317c5598ccf06fe198c00b81b305a6107c0008ddd1be61edc55b865b061e3124736800f01c200aa007ce2d00b6003c00b80090dfe198c1bf8ab70cb637cc3fc8ddd036634547368721002a220c2b480271a5209840234029837a0042013c0270231003e00b8e6d00020dfc6ee8df30f6e2adc32d830f00b602ec0078ebd139a1bcc07640058c5a2acc0148413000a010c00a402f830e00f2014cab30df61f7400b862d157225b400488b9062e007408884ef01ee00a402940258012005c45c862d062e26f440a8024801b241c1814001956600340008ab901c200aa000c02b0cc62ac40d98001155e31243dd8ce1199e03aa000c0170012000437480ee8003317c01581b31a2a34a42b4802f005614fc62f80090366260c000805e805f) (ReplayFast.packedGroup 2 0x43208ab300060c62000c0010025000e01b800195622acc09d8003156600040158ab7000d000e01580e11571000600580050002006c12b800d005624345108aaf0012000c0ab800f001600240028aaf005624340ab80031566281c5108a8902120384068400f84fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a4080000000800800040000000000000100080200000a0100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a4080000000800800040000000000000100080200000a0100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a4080000000800800040000000000000100080200000a0100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 55, 77, 87, 100, 158, 175, 187, 219, 226, 229, 231, 235, 250] 0x40008a4080000000800800040000000000000100080200000a0100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
