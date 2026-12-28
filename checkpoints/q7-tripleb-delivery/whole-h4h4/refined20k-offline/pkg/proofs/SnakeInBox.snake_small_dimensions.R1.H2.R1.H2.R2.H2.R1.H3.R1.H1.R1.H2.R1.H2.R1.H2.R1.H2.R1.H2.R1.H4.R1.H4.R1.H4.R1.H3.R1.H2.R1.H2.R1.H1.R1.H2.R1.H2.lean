import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16e2bc548a7)) (.fork (leaf 0xc21442784d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021c437851) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1722dc4c839)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x12e25449883) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1622bc568a9)) (.fork (leaf 0x1ae17c2b853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de3ac658ab)) (.fork (leaf 0x106a0b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee19c31847) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2844e81d) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da2f4568a5)) (.fork (leaf 0xe615c29843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023846f8a1)) (.fork (leaf 0xfa1d439835) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17e2dc5789f)) (.fork (leaf 0xea1b432863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12620c09803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x16a2cc52835)) (.fork (leaf 0x1b61742d81b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x14622c41803) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x20238440861)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 83 [84, 87, 91] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d62bc558a3)) (.fork (leaf 0xe214426811) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61ec39853) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1822f45a8ad)) (.fork (leaf 0xce19431843) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b21642b855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21c434867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1be2844f897) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1aa1d42a845) (leaf 0x120890))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da39462865)) (.fork (leaf 0xf21dc33857) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca19422825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee2dc53897)) (.fork (leaf 0xfa1742d81d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13a2444688b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1da1b42682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1da394568a5)) (leaf 0x10e1a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(bitC h 15 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15e2b45588b)) (.fork (leaf 0x1a21842884f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xea1cc29833) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1021842e859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1aa25449815) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822c457891)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b635c69853)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xba1642a815) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1d432855) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023045e8b1)) (.fork (leaf 0xea1a432845) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762744d88b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b616c2581b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15226444809) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1ac2682d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1c22844f899) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 85 [86, 87, 69] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17a2c4568a5)) (.fork (leaf 0xe616c2a853) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac33863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x79072)) (.fork (leaf 0x13225c4a889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b21642b819) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1021fc3783f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613425843) (leaf 0xee19c2b847)) (.fork (leaf 0x1be27c4b81f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de2fc5788f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1de3b4758e3)) (.fork (leaf 0xee1cc2b837) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d636c6588b)) (.fork (leaf 0xde1a433863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ba2744d895) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e27c4788b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3946a8c5)) (leaf 0x1ca2b4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 87 [95, 71, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722a453889)) (.fork (leaf 0xc214427849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1722d44c839)) (.fork (leaf 0x1be17c2b84f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1aa2644a893) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1622bc56831)) (.fork (leaf 0x1ae17c2b817) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021e434839) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635469893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da2f45682d)) (.fork (leaf 0x1aa1642a853) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d6394718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ca19431825) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1322240c809)) (.fork (leaf 0x1b627c4e89b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1b616c2984b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e634c59873)) (.fork (leaf 0x18628c41803) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21b43584d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x2023e440879)) (.fork (leaf 0x1822844f89d) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d62bc5582b)) (.fork (leaf 0xe615c2a853) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61cc29833) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619431843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x5b036)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1762d459893)) (.fork (leaf 0xf21642b849) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021f43d83d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x133836))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xda19426845)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de2c45782f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1dc39857) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x10f1c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba1542681d) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15a2744680d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1bc35867) (leaf 0x13683c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1de3ac578ab)) (leaf 0x388590aa14c29051822))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 87 [88, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d62b4558a3)) (.fork (leaf 0xc214426849) (leaf 0x11b806))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61dc39863) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842c821) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e22c457831)) (.fork (leaf 0xc21642b855) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e636c69893)) (.fork (leaf 0xd219c32829) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xea1642a815) (leaf 0xc758730c))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ea1d432835) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19631461883)) (.fork (leaf 0xea1b432825) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7a0d40e815)) (.fork (leaf 0x17627c4d893) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16e2cc53837)) (.fork (leaf 0xba16c2a84d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13623445883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1b43282d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x14227c4e89b)) (leaf 0x14227448821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2c45682d)) (.fork (leaf 0xb615c29843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1101df)) (.fork (leaf 0xf21d439865) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619c31823) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x1722644a889) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b617c2e85b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x2022043f861) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d61b43582b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe16c2b853)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1ae1642b853) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac658ab)) (.fork (leaf 0xee19c2b837) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xd219c23827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7a0d416825)) (.fork (leaf 0x1ba2844e895) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2b81f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14224446889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ba36c6585b)) (.fork (leaf 0xde19c2782f) (leaf 0x13783e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca2d4568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16e2bc53827)) (.fork (leaf 0xa213c26811) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021c428831) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1822e45a839)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1622bc56891)) (.fork (leaf 0x1ae15c29847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d638c658ab)) (.fork (leaf 0x1021e43a859) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635469853)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2744a88d) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da2b45288d)) (.fork (leaf 0xe616c29843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e63ac728e3)) (.fork (leaf 0xea1cc32835) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ca1d432863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x18620c21803)) (.fork (leaf 0x13e2744d88b) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1722d452895)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14624c41803) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be35c63857)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110619268))) (.fork (.fork (leaf 0xba13425845) (leaf 0xea1cc32863)) (.fork (leaf 0x14227c4e899) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 83 [87, 91, 19] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d62ec578ab)) (.fork (leaf 0xb615c2a853) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61cc31853) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822f45689d)) (.fork (leaf 0x1c619c32863) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xc21642b819) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x104a07) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21a433829) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd216424809) (leaf 0x20230440841)) (.fork (leaf 0x1be2fc5089f) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de2fc588af)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea39452865)) (.fork (leaf 0xf21dc2b837) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4d81b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc21742681d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2744688b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc3584f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1622bc568ab)) (leaf 0x16629451883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 87 [88, 95, 119] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15e2b45582b)) (.fork (leaf 0x1a21c42884f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61dc39853) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1021842e821) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2744c895) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e22c457891)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0xf21a433865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xb215422815) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da39471865)) (.fork (leaf 0xea1942a835) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x202304588a1)) (.fork (leaf 0xd219422825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1722dc53897)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1922a444809) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21b42682d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1c22844f891) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 85 [86, 87, 21] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17a2c45688d)) (.fork (leaf 0xe615429843) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0xd619c31823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22644b889) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b21642a849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x2022043f87d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xb215c29847) (leaf 0xce595242))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1da3ac718cb)) (.fork (leaf 0xfe1dc33837) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1a433847) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2d84f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1101d9)) (.fork (leaf 0xde1ac2782f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ea3cc6a8d3)) (leaf 0x16a2b4548a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 86 [88, 94, 70] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x15e2b4558a3)) (.fork (leaf 0x1a214427849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfe17c2781f) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2744a893) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e22c4578a9)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x123896))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17a2744681d) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1aa1d42a853) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d432835) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x118a2f)) (.fork (leaf 0xda1a432825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10613f) (leaf 0x19222424809)) (.fork (leaf 0x1762744d893) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea2d452835)) (.fork (leaf 0x1b616c2981b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15224444809) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee35c63897)) (.fork (leaf 0xda1ac3282d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4e821) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 85 [86, 87, 81] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1a615c2a853) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe619431843) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x6704e)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf21642b819) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4778ed)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21a432849) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbe15c27847)) (.fork (leaf 0x13e25c4781f) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de2bc5588f)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121812))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1d239464869)) (.fork (leaf 0xee1cc33857) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1b232462889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x130830))) (.fork (.fork (leaf 0xca12422843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfa1742681d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2444788b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23646a899)) (.fork (leaf 0xde1ac3382f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2a4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 87 [85, 71, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d62b45588b)) (.fork (leaf 0x1a214426849) (leaf 0xb8569236))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec39863) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619c32863) (leaf 0x12b826))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x5)) (.fork (leaf 0x16e2644b893) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1622b448831)) (.fork (leaf 0xf21642b855) (leaf 0x124898))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf61cc3585b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf61cc1d833)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x17e2c4578a7)) (.fork (leaf 0x1aa1642a815) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239462865)) (.fork (leaf 0xf21dc39857) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1d432845) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x13a2540e815)) (.fork (leaf 0x17627c4d88b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xfa1742d84d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19623445883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1b235c64859)) (.fork (leaf 0x1da1b43284d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1be36c4f89b)) (leaf 0x1c22844e821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1622b44682d)) (.fork (leaf 0xb615c29813) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1d439865) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac31843) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b22844c889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b61742d84b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x2022043c861) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf61cc2d853)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1ae17c2c857) (leaf 0x122894))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae35469853)) (.fork (leaf 0xde19c31847) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x15a29416825)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1722dc54839)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16228448889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c698cb)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3cc728e3)) (leaf 0x15e2a4538a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16e2bc538a3)) (.fork (leaf 0xe21442784d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021c437831) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f22e45b839)) (.fork (leaf 0xbe16c2781f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16625c49883) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822c4578ad)) (.fork (leaf 0xae14c23817) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021e43a869) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635469893)) (.fork (leaf 0xce18c23827) (leaf 0x131832))) (.fork (.fork (leaf 0xce12423843) (leaf 0xde19c17827)) (.fork (leaf 0x1ba2844e81d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2b45282d)) (.fork (leaf 0xe615c29813) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023846e8d9)) (.fork (leaf 0xea1cc32855) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xea19431845) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x14620c11803)) (.fork (leaf 0x13e2744d893) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea2d459835)) (.fork (leaf 0x1b617c2d84b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc71873)) (.fork (leaf 0x18622c41803) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1d61ec35863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd219c32863)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 83 [81, 87, 91] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1762bc5588b)) (.fork (leaf 0x1a214426811) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61ec39833) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1822f45a89d)) (.fork (leaf 0xce19431823) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x87)) (.fork (leaf 0x16e27c4b893) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x16e2d459893)) (.fork (leaf 0xc21642b849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1da3ac5686d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3746a895)) (.fork (leaf 0xf21a433849) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1be2844f88f) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2c45788f)) (.fork (leaf 0x1aa15422815) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da39452865)) (.fork (leaf 0xf21dc33837) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbe15c0f817)) (.fork (leaf 0x17627c4d81b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee2dc53837)) (.fork (leaf 0xc21742a84d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15a2444688b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe21bc35867) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2dc578a7)) (leaf 0x14e29451883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d62bc568ab)) (.fork (leaf 0xe214427811) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61d439853) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1021842e851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023f4768bd)) (.fork (leaf 0x16a2744c895) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822c457831)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21a433865) (leaf 0x10760740c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x720dc1a833)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1aa1742c855) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1d432835) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ca1d434865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xda1341680d)) (.fork (leaf 0x1b62744d88b) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1722dc59897)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19226444809) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b43284d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822844f891) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 85 [86, 87, 117] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da2c4568a5)) (.fork (leaf 0xb615429813) (leaf 0x11d88a))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd619c31843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2102202402803004)) (.fork (leaf 0x1422644b889) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21842c855) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61b435863) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613425843) (leaf 0xa213c2684b)) (.fork (leaf 0x1be27c4781f) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de2bc4782f)) (.fork (leaf 0xbe1642b853) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1de3b4758cb)) (.fork (leaf 0xfe1dc33857) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d636c6584b)) (.fork (leaf 0xee1bc34867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf616c1d81b)) (.fork (leaf 0x13a26c4681d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822e45b8b5)) (.fork (leaf 0x10315d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfe1bc3582f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ba36c6a8d3)) (leaf 0x1ca2d4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xe214427849) (leaf 0x11a804))) (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61d439853) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17e2f45d83b)) (.fork (leaf 0xfe17c2b81f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16a2744a893) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822c4578a9)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x123816))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d632c5586b)) (.fork (leaf 0x1021e42c839) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b635c698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da2b44682d)) (.fork (leaf 0x1aa1742a853) (leaf 0xc4581300))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d432855) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xea1b434865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x15222414809)) (.fork (leaf 0x13e2744d81b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea2f45a835)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13224444809) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be35c4b857)) (.fork (leaf 0xda1ac3284d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d62ec558a3)) (.fork (leaf 0xae15429813) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd619431823) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x6604c)) (.fork (leaf 0x16e27c4b817) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b21642b849) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac5786f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xea1942a845)) (.fork (leaf 0x1be27c4b88f) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2bc5588f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23a472869)) (.fork (leaf 0xfe1dc39837) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1ae324638c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1422744d895) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13e2444788b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b235464859)) (.fork (leaf 0xde1ac3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1722dc5a8b3)) (leaf 0x16a2a4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 87 [85, 95, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d62ec568ab)) (.fork (leaf 0xe214426849) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61cc31853) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023c460881)) (.fork (leaf 0x1aa2744a815) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1622b454831)) (.fork (leaf 0xb215c2a849) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e636c69853)) (.fork (leaf 0x1d21a433865) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa212422809) (leaf 0xee1cc1b833)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1622bc558a7)) (.fork (leaf 0x1aa1d42c855) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ca38c62865)) (.fork (leaf 0xf21dc39867) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c632c61883)) (.fork (leaf 0x1ca1d436865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10210418821) (leaf 0xba1540e815)) (.fork (leaf 0x1b627c4d893) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xba16c2a81d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15623445883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c23646b859)) (.fork (leaf 0xda1942682d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ba36c4e89b)) (leaf 0x1822844e821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da2c45688d)) (.fork (leaf 0xe616c2b853) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1181df)) (.fork (leaf 0xf21d439835) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1c61cc33863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22644a889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b61742d853) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2022043f841) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3646b857)) (.fork (leaf 0x1d61bc35863) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xee1cc2b853)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xbe1642b817) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae35469893)) (.fork (leaf 0xee1bc33863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda19416825)) (.fork (leaf 0x17a2844e88d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2781f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16224446889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1378be))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1da3ac728e3)) (leaf 0x1ca2b452825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1622a453889)) (.fork (leaf 0x1a21442784d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1722d454839)) (.fork (leaf 0xbe15c2781f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13a2644a893) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1ae15c29817) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021e43a839) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e6354698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105603262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2744a81d) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2b44682d)) (.fork (leaf 0xe616c29813) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca19431845) (leaf 0x12e82c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x12222408809)) (.fork (leaf 0x17627c4e89b) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1b617c2d81b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e638c59873)) (.fork (leaf 0x18624c41803) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110619430))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x2023c440871)) (.fork (leaf 0x14227c4e891) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d62bc5588b)) (.fork (leaf 0xae15429843) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61cc31833) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x17a2d45689d)) (.fork (leaf 0xe61ac32863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21842c857) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021f43d86d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d21e434867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba15426845)) (.fork (leaf 0x1be2844f81f) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de2c45788f)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc39867) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xee15c1b817)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742a84d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15a2744888d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23646a859)) (.fork (leaf 0xe21bc3384f) (leaf 0x115623444))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1da3ac568ab)) (leaf 0x16629c51883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 87 [88, 71, 119] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762b4558a3)) (.fork (leaf 0x1a214427811) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842c851) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1622bc48831)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e636c698c3)) (.fork (leaf 0xd219c32849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb212423809) (leaf 0xea1cc1a833)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1aa1642a845) (leaf 0xc758723e))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea39471865)) (.fork (leaf 0x1ea1d432855) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1a432845) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62744d81b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17e2dc59837)) (.fork (leaf 0xc21742d84d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x11e23445883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1b43284d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1be35c4f897)) (.fork (leaf 0x1422744c821) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da2f4588ad)) (.fork (leaf 0xe615429813) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x10d1df)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1822fc5789f)) (.fork (leaf 0xe619c31843) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2402803004003004)) (.fork (leaf 0x1422644a889) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21e42c855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3d479873)) (.fork (leaf 0x2022043f879) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d61b43584b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb215c2a853)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xb215c29817) (leaf 0xced96242))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1a433827) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca13424845) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2744d81d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2b84f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3545a875)) (.fork (leaf 0x14224447889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1be36c6b8d3)) (leaf 0x1ca2b4548a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1762bc568ab)) (.fork (leaf 0xc214427811) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61d439863) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1762cc5583b)) (.fork (leaf 0x1be17c2781f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1622bc54831)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1622b41882d)) (.fork (leaf 0x1ba2744681d) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1aa15429815) (leaf 0x11f80e))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21d42a835) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca1b434865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62744d893) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19224444809) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1b43584d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822844f899) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 85 [86, 87, 93] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17a2b45582d)) (.fork (leaf 0xb615429843) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe619431823) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x6a054)) (.fork (leaf 0x117197) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e62d459893)) (.fork (leaf 0x1b21e42c857) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4768b1)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a432829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xde19c27847)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de2fc578a7)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x121892))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d239454869)) (.fork (leaf 0xee1cc33837) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1308b0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17a2744d895) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742681d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23646a859)) (.fork (leaf 0x1de1bc35867) (leaf 0x11762726c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ee3cc5b8b3)) (leaf 0x16a2b4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 87 [83, 95, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1762bc558a3)) (.fork (leaf 0xc214426811) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc29833) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe619c32863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x85)) (.fork (leaf 0x16e27c4c897) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb215c2a819) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf61cc3583b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe21a433829) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c4d897) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1622bc5388f)) (.fork (leaf 0x1aa1742a815) (leaf 0x120810))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21dc39837) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xea1541a815)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xba16c2681d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1b42682d) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x17a2d4568a5)) (leaf 0x340380600a113c26048020))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da2c45682d)) (.fork (leaf 0x1a616c2b853) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1d439855) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe61ac31823) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11620c05803)) (.fork (leaf 0x1b22e44c889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2d459835)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x12681c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x12622c41803) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d61bc3584b) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1b235c2c857)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1ae1642b817) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b6354698c3)) (.fork (leaf 0xde19c31827) (leaf 0x103e00260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1941a825)) (.fork (leaf 0x1ba2f45089d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f22e45b899)) (.fork (leaf 0xbe16c2b81f) (leaf 0x129822))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x340580a012223846010) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021c437869) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb0d5a2b2)) (leaf 0x16e2a4538a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ebc1fa43f987f22cb222bc2790d1911561a0831088a70ebc1d4820e889f15942b680c30b2e086a226c22d115a1fbc3f4444983461612223c31b04a20c3221fc22d0fde20643f44433848a0c42217c311173a0c2a210c49f0936086a20fc51f0c6d106e337862a8827289c5168b3c87cb274c1f2440f9432285459e4409888a111c10743e983ca26bc1f2c9d7043d0f8e594866f01560a9a1e8c1470292086a1e4cb9f11a10ee657b8ae70c650ed631583b38886110410743a596520ac45c282ac83cb2cbc4d581e5135d0e8e21b8435041d0e86281850f073f25d4507439d87fe101410d439b9f8e3f5a177c2ef1c410e661778e1e872f0bbc70e439585de386a1c1c2ef1c310a4e1498d3687030a4c69a436d852634ca1b3c2931a610d961498d2e85370a6c69443638536349a1b0c29b1a490d7e14d8d2286bb0a6c690429f853e342a1adc29f1a110d6614f8d0686af0a7c6824355853e340a1a9c00b19f50d461618ca4869f0b0c651434d858632821a5c2c3193d0d0e0d78c8285470a8c639433f854631c2152c2a518c90b161528c62853331541628299188d0cde1628c4286672b9c38c88d0865f02c4283813885f310f410742f7965a17ac1c883f085eb22043fa885485df38540008e1685d704e4016813e85d308a44c0899b165e023c04242df949e294410842dd964e215c37483d283eb1ba40fa885685932cac1ea805d07b90b065938855179e214a150cc7b18fa027638d809d165d0a7e67f822d1a010a6e68e8d1f034b20140d28b28852f34345be8d0e852b34e469d81cd839a205459342939a5608c469641b199d633a45ba8cbe8233046466a400b8016339466a828d00160a741618ce5036232546528cb700160b0c0d78ce50362339c6658ccd197e32cc65182c919250a366548b71195506c666a8c8b16ca3232005c2dd03620b0c653829d19320b0464482a318f20a54149829705360a7c146800b1faa3f4c604400b8016305a146c28d18490a7e14f8c2e85370a6c61e4297852e3132149c29318b90a561508c6a83630b0c14e81af05460a9465d8cbd195232ac6528c95192e322c6428c7318ca0b7c14c8295188a311c6208c35036230ca16fcc55189e049216ec2c3053a06bc6678cd1197e0b1c65b8ca5192e0b266418c7b16ba31f2163ccbf19522db465542c5858a30c41128c32858b0a5461a42c3993608bc64e429d835e0b0464341af85860b1414e8299052a315c62c8c51188a311c6208c35035e30ca162c2a518cd0b0e1518c7485830b0415282a118d10b061518c76854b317c0018c60854731b41148c6e85430a4c14e8c5a85270a5c1498c4a852f0a6c14b8c3a85370a7c14d8c2c853f0a7c1508fd31fa2301a150c00b18290a7e1468c22853b0a4c14c8c4885270a5c1498c38852f0a6c14b8c2a85370a6c14e8fd11f9e301214ec00b18250a6e1468c2085330a4c14a8c3685270a5c1498c28852f0a5c14c8fcf1f9a300a14cc00b18210a5e1468c1e852b0a4c6138295052e3f2c7e48bfe852f002c6064295851a306a149c293052a3f347e58c00852b002c6074293983a0a365908c1880172c74605400980122f34005428b80122f2c005427980122f24005425f80122f1c005423380122f04005400780122e940054005800a2d340034231800a2d2c003422f800a2d240034003800a2d1c003400180022d14001422d80022d0c001422980022d04001422580022cfc001421f96462c7c59c421b96422c7459b4211963e2c8c59a420f963a2c84599420d962e002a105cb1300150826588800a84032c2c00541f99486002a0f6ca41001507964b6800683c7255400541e192a2002a0edc73f000d070e39e800683731ce400341b78e66001a0dac6fb000d06ce36d800283631b6400141af8dae000a0d6c0070daa00120d5c0070da600120d4c0070da200120d3c0070d9e00120cbc0070d9600120c9c0030d9200020bcc0030d8e00020bbc0030d8a00020bac0030d8600020b9c0030d8200020b8c0030d7e00020b7c0090d7a002a0b6c0090d76002a0b5c0090d72002a0b4c0090d6e002a0b2c0090d6a002a0b1c6a900110586353800882bf1a2c00441518d1200220a7c687001104ae301800882431804004411f8a320022084c5150011041e2898008820b14440044103874a001207fc3a3000903f61d0800481f70e7400240f98732001207bc397000903b61ca800481d30d8400040e586b20022066c3570011032e1aa8008819306e400240c7836e0012062c1b50009030e0d98004818306c400240bf835e001205ec1ad000902ee0d580048173069c00240b782e6000205ac0cd0009020e065800481030324002407f818e001203ec0c5000901ee061800480f303040024077817e0012039c0bd000901c605d800480df020c000406d81020002035c07d000101a603d800080cf01e4000406580ee0002031c07300090186038800480bf01bc002405d80da0012025c06b0009011603480048063019c002402f80ca0012016c063000900ae0308004805300bc0004027805a0002012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x12445d884928c33039c11480ad0856093c30c405f80be00bc0a146ef892a2d8c24746eb94162f7450846e386122e2c18646e18c662ef431746df8c6a2e74317450d8a1a0502067c22f019d1b764778b288db723ac59446d991da2ca236bc8e916511b5642b8b2688cf119c59746ab80022572145c28b0d551b4e11787408da326c459746cf935a2cba366c00106d11b2e0598b230e591b264d78b2e8a3708b40bd446588ca2cba234c469165d11ae2358b2e88df11bc59742338466146a236c46d165d1b1e118880a8d8b08a404243d587aa2caa361c22500650f4e1e98b2a874f00141d341bb846206ea102c205164d07fe0ff8b2680eb000c03a41fb83f62c9a101c203164d1ace11687e885570aac59442ad855a2ca2154c2a916510abe1578b2887e70fcc59643dd87ba2caa1edc3db16550f5e1eb8b2a8d63215459345a3909e2c9a1fdc28b16290fc61fd8b2c86b30fc4596400980122c621a6c2290e090a9600486b2851b16742d18b3a81b30d6406c8cf3036233a46758cf50f9a335466c8cc3054a32a40788caa81b31ac41a68cd5051a1ac406c82a5198a32b41a5864b05420cfc1628673066e30fc5a88c40851b32fc661828d0549036665480d919551b0612286bf86760c4a0fec1fd164d1af61de83c3041d1aee33c81a3053d1ae66b688891add1ade4f289ed16790fd659683f107ea0e14030821a8ce719cc629434d869a3372329c6531f351ad63298f988d630d3466f42a1854231fa325c64b191d1abe59480b106920a9a356cf750bf63dda354c27f16fe0a0a353c5f70bce2cea352c18d01920a02203ce89080e3a2a34ec22f0e2e27c43a0469b9b7e23ec6e046999db6276476e4695912e090410f8693800a086a346cdfb068e37e2345cdcd1b9e36fc6e08db3174236aa344c9e716791a1e4738b2887b30f6459546858722163a341cb2b07ba2d3c1ec468186f6119a33fc4090c6d19f607786a1062519de59683ab0a06179233ac37b0caa15922eec9d513a22cf220dc97912fa106a2b4c3770b2e15a225ac37b0c86159220bc819103a08421fbc32106110d4e1908309069f099c132820e868706442a342c7896a276459742c387ee2cb214fc5f90bb90a7611286de8537209c4108210852f260c4bf8210852704f45b18142835f127424c8b3a82333a2420b8e8a822f28345f98a0880170a5c33a829305360a8c68d829f069e0d0c00581af053a0b0c67d8ce919fa32a41638117195633ac3b58c7c822f320c64b8119195233a46458116823332946498ca31972332c08c8ce086870d0c65983530362331a1a7c35303620d3c6658ce3001633f233ac2951a890a5e6ac8d570cea351c14b8d488ceb0a8c68b836307020d6e14a8d4285470d6c33a834d19c60a8c1a78ccc8ceb33e41a68cdd19aa33dc6758b7719d10d361518cc9198e0b1c152c299195d0a8e14c834319690a661a686750cee0a8c1528673053119de1508c808ceb192c6484673989e016c628466b9c0e001c70446659c82001472146639c9e25cc728465f9e1e13cc78846579ed615147b646539f2e191c7ca46519f6e0a2c7dc43519f7e00247e0434f868632e41a8864b053a32521a1c34f0ca20a841a146518c96324a1c9ce35072638ca327c09714362cba153c2a7165119366df82d91b81192e64580b31919189e6748ceb0fb21f5c10f461981220212308cde9063e37aa307c6e710ad181600083b10c0918265508a8e8c0b0dc41b446038e262342300c7450dca1b7a2ffc9890e1a1c12211cb2f08462fd44d8442393522cba20ec423083a086a2fec941100621d22f9cb290cf215c4594855f0152086a2b8cb29033615c22f8cedb1dba12844f78b2e85f310e417c42b185622ca22f7c07100ee09f22f6c0b500fe09f22f4ca8f17d22a522f2cb2d073a086c2f1c04f08b103de24580f7092117761c885848bb3291c52482108bab214459345cf965a141c2e4c05507e117161238249041d0b2659583dd059215b42b280ff0186086a2e1c189050516d61e8821b007e04522d9c1a1054d169e12480848b43165c2cc821a8b23036c06f820e8b072cb427983fa8b0300140af8151074d15ee59789af17e226c22bac30906262e8c489457393562cba2b8c2b7055d157e15382ad0176156e15c821a8ab30f94246855393d627c410f4549873a0fe22a3c27d16b20a022a2c5dd1655062e2cc818b0ad5150e1a081bf085d15061c88b2c8a7f163c5c1858889a710a4269405b80b62cb229ec3890956123225fc671097d14ae3ed87dd1679116e4cc845a806b00d459545298e9e2664505452587ea2cb228ccd731b11145e6df82bd1b8114564d98b2e89672bec25945139efe097c7c0448986721222250cedb09423b72288c941128a04f2287c4290c5d14365b0813c8a173ab476145099e3608cc78e44f59f4213d2280c341027912f625e8faa89eb12f47d444f38a122cb2278c635172e18aa270c30b172a0c1a26dc7430e09134e321862e89a31d5450744c9910621f2263c883110e2cf2260cf510b363d4a25fc24b0c6d12f67d282791f4d12de45e88bb042112ce57f8b3c895322e445b821089130974183448790262a5a23dcb2911e22fbc474447390ea2f9443b4461925e10ca22fcb27109e2f9442643e987d22cba22ec99911721d3c382445b932e084222ccb2d07f2) (ReplayFast.packedGroup 6 0x1fd44938332845735b41158d6e908b3b6c2588edc8c8f2c9c10d87ab007a191a2c6c589175e163241ecf371e8920d61ad8380906335b444b8d6e905b36546ce4823831e09ea40fc6450c6d19463288a3a8aa736fc4808dc083b73b6c2a98edc8373076c0dc86c890330cd41a287fa84b7096412d820e902f0934127820e902b35b44478d6e9017388c1be8e248ff716543fd480791e6201a404c6b3042114fe1c7853e900f23e459e48059da63ba2043c0870d891ffe7748efa81c3015c07041b58b4606d435847fd95362a8459e47fb8b262cea2a1c3210a851fb647b821e8fd7203440882108fd31c2c1a647e7860e2e2418647e59652200447a86dc8fc7192431647258e4a0d323f0c81310520fdc59347d5923a1f523efcb290cf2068c35747dd85562e0415647db92321f5640789128c8f2c9c0ff8b7b040918c65718647049618c23e9c823103e08423e8c5230a42083a2e2c20f0b8a1f223e7ca450cda13c23e5c183033e146a06ec43d01ba1e7a3e4c183037a146a1ebc3d717520f6a3e3cb29057202a415547c592321f0e40d89128f83063c2ed837b0cea2f0c2b140e1806e03840e086c28f7f0e3c36647bd9226097449d8b288f770dcc36647b98446089c21047b78a7214dc10747af964e176c0c781fb170e07f23d5c223044e086a3d4c09908cd1e8e07784ff09a91e86595837b0bb60f523cfc0af0f27023437b478b949629341084789965628742758b2e86fb0df459547859dd23bac2508ecf1d623aea330c5950cc2163a3c1c67903421612398c21b0b4206542c5472f9e6a3d1a1cacf2b1e0e0e52390cee11de50cfe19f8ed08e3b3adc768471b9d6e3b2a38bce8f1d4919ae7318e788cc719ac33147139b8a3762388cdc51bbd1c2634a8dae8e0f36646d7468d9b3236d21b2c3651b1119966a68d64852b0a546af43939a9a357a1c1c35f0e423b8a1afc33f0e3a3b3219fc33f0e363ae219fc33f0e2e3a9a19fc33f0d1a3a4219fc33f0cca39ea19fc393067e0d7c1c18e2a87270e4c732433f8e0e0cfc3898df08e0f1c143888dda8e0b1c0c3848dc68e071a543838db08d2b1a543828d9a8d2b0d943818d8a86cb0d741b28d7486bb0a541ae8d60852b0d5414a8d4e8067003c006822500aa114c019465789e628d2329c88f04721a5226dc9950e1608a4457872509b519464a6872e85330a6439842c585323364162865719e10d5614c83550ca2336a289c5130ca519ce33986528e57144c395477f8ce61caa3becf4f1eb91dee7a68f5c8ef33d3c7ad47759e9a3d6a3b8cf311e811dae7988f3e8ed33bfc1cc47679db23bba3b2ced71ddd1d8e76c8eec8ebb3b5c77647599d5a3b123a5ceaf1d891d0e7428e9a8e833a1c74e473f86da39ba177cde505dd1cf66f382ee8e7736f46e847399b76374239bcdbd1ba51cd66c88da48017002c6c04733801635fa398ccd906a90a66398829919611cc66568cc486a33ebc1a843819f5a0d421b1cfaf1f650d6e7d68fb281b303646b4433781b2359a005c0d9001635aa151c3371aa10366398835b07020d8c06c82a31a311cc619b8d548e5b0cdc6a943519f620d4225ecfa30979194e7c986528e573e4432946b59f1e1ad2394cf8d0d69144e7b485128ce73d9c289465f9ec619ca325cf610c950e667868398872f3c2c1cb45099e12142432f8f148a13142479047219d921c7675a871b9d461c5e746868d9cee19961c98e6086db38c41b643679c5e0d9a1b0ce2d06c1198e714835e87270e0c33186651c4e0e4c71b46658cca3912331c6631ca50bbe6fb82ee86af37d41ab434b9be60d2a335cdef067d0e0e38983830cd637b43468dfc8cd719ac70547139bae1c466e187099b5a1c1e6cb87059b0e1c0e6b883659aba0d7614a8d4a86ab33bc16242958cae0a541b2835d1a2233b41aa4295852a34f232bccd70ca332b466042a198820a821cdcc3f05410d461cd83510ca23ef21a8c3511f890e6e1cd86570ca23eea32bc3511f85144e2898f7d0cae3dca289c5131f0d19ce3398f7b0cae3dc2339c5131f09192e3258f790cae3dba325c5131f050e661cc865f1e310e662848f24872f0e5c32f8f16872f14247914395872a197c78943958a123c7a1b6c36d072a0e4c71f43958cca39321b6c6631cb50d9e1b3836d072638f21b6c6651c950d9e3318e5886c30d841b383931c750d9e3328e4886c3198c72b435f86be0d841c98e3886c31994723435f8cc63952177c2ef06be1a34702435f8cd6384a1abc39906ae1a3470143578cd638421a5c39706961a34700434b8cd6383a19fc395067e1a346ff433f8cd6383219bc33706da036468a8360866f0a546a042c5858a0d9c1af83571a250b1614a8d3e85430d2c32582a1067e0b1419b86728abf157c59443b58cda0ed2380c6710769169e11480ab0b4d1a2618c818f050117c676d8edd0be21a22277c4e9165e13bc4ba89ae810b08a404680848d0b19b434246ff952617ec596417b845a148c0c2817a8c1f2c9c442860e8dfb08a406880ab01091bee5938a9f0ff621522ffc2290bfd18d6214864309a62e7431a4601844a18022a0caab0a82163a37cc229015e021237bc2290b4d0da600083710a420da237ac22d03a2067c0bd46078452136a230c91d08c11176114845c85eb0bd4593459d863610ca205c5e704be167420586068de7))) (q (ReplayFast.packedGroup 6 0xe5a355c60b0c3e17bc390860b0c3e17bc040807d04f60b8c16d87490d551c86140827d00f61d5c3a482db0d57050c09f8b55165910562ec89630d5510465968e750cd63a547548ebb1d9e3b9477b850912b63cf447083950e421c6c38b8e891d16104420a8b3a94d31c841ca448189023b1a470cf3911c129964c28a6494cf045c532c429165d29762148b2e94b718b45dd86328db72c9c1028b5304051b6636c8be30db5295e2cc819b0b19294e4c5821112de2822526c8a30e4e1fa2525c757195606c466a88fb01aa32fc1aa4a43867604fa510c74f0e16228c5104a41838a072410740fd81fa086a51fc5a1147b09ec03e828094772ca46d4869b1b66372251cc3770f5528de5088bdb141121b6573886c946b21b4597455b856e156a519c6490c6d28ae5538aa90bb9263e337824b0dc1262e4c5898f042128964b7898b141528864c78727069910d621a836f075213aa503c03907a90a360a5814d051a0f42345cdcf0d1636a46d94a05965a0eb417b4307861e2dac18349ff965a0b0c5d6852487bf0dbc1ef49fb841e1644361481190221b9414e49f990a2154c10f49f7930227d650d8a0a93e7204430049ed965219e42d94681895e115a11fc78914362cac3408b2e847708ec11f8b3a93d302b436249e589ca2cea4f1c789141d27864ac8f3a93bf0e4437741138226044413d49dd974e11aa4edc1a10b19275e38a821e93ab04e45b4813a939f22d44e6cb0115a9272638689630421123e2488bad091d270e597846f16b611a24dec379043526e6027850c93670e741ec49b192361c643ca489d913a000c10d45838b06283a4d7c0030956086a4d6c39d07e104160828b3a833f067c2c249ab830e09ea4d4c51b0aee15aa4d3cb2b06f60b224d2cb29055e2d8415549a383062686194827a933f061c2b2499d89d22caa4cdc03f043501ce09e80730271265609f850d014a013c2d047258eb61c924c9c147014e04fa120cd6d1ade08e4120821a930f141c0ffc0b1091502fe0fe80bf03fd030613d80c104fd25de0d2858892db052c0a68b3a82ff05fc0ca851a92d3040c10d4967964e1fe454f85a28fb724f43ed456386ee158a4b0cb27031e257e01d81c903f9218e3228862920f2cbc04c89070caa2edc23348d98c92119a25cc78909e612e450848d78462087a469cb2f15ce21ba435cb2f10d61b3a339c6ad11a50e6e1cd86728ed3235c3b4439591b2235c1ca464b8736192a284c8d70a111cb6356872c8cc7202c331436190160d82382c6ad05421c146ef436790160d9a39fc80b0e7d0cde356833685471ab415140d98d5a0362384c6ad05421c22381c6ad05421c0a1afc2a110161ab41af429585421ab414a495d85421ab43828dd886cb1ab4150836486bb1ab4150835c86ab1ab4150835483631ab415081b08d2b1ab415086951b691cd60058734867f1ab440582a1067d1dfe1cd877e8a270e6c289472b87361caa32fc39b0cbd1dc646c87708ed723643b5439791ae0e5a1ccc8d71e020e624adc8d91e59256646c8f2e8ea31d343a8821092af068428d4955867616722dcc5b90a8a2a424a9c75b133228224a8c20f05f2253e1c7848a929b246c491494b843616841bc8566809707f40258202929307440e9820e928f086c2d083770acd1d163a28827053925160eb81d9041d24de28b8dcc922b2a6454e8b3c8c1f2c9c30786e7110a245249ac507027e04f4056892b80aa083a119c8ed04662cea491c93d104a244a490cb270daa24565f085d48f5f2c9c02183290f5d21b650d886c92232cac01c83d6921f0d1c4a082ac921736fc16b8dc0921312942568b3a876f2cac202803f07b50ec61d883b7041d241e59780990caa1192371c31b0dc524160e283f691f733ac3e68ce885332cbc75984a105310aa6594867903460aa247cc93d10fd23de3518a0e91e70cec06a830c91e30a84356835d0d721462477ca1b0ea6282a476c40108062cea475c39d070e0fc2231c37d08c602742b9409b8132026c2b9428381260ae414148e9831e23a242ac65510a923a602185db040d239e73a8b2d1d2e3a642038e7d11cb397473348e39d263a542038e5d0cd523861cd8f4b10ba1df4395865f11ab12f439484f511a9237e32282510a8d1b5e36b8beb0d0d2376071831b0d421b8a399c4f306b1002e356873311ba356c46d88d30015237619b800a91b708ac6a348d99e4e14ec79446ad9a1a0644687439b8d5a2cb2150c8d905421ba41cd48d9964e2cac1cd80470541235e78280a31e0523567da835091a70a8c06c47238eb61c8c1a648cf81aa072443b48cb8396231e2f585c6918b1ae46a448c18bd6161245fc04d006a1b0a44eca6f14da087a2a1c0d50a85226e108829b112b1d7c378829c91270e2424d86ee9123015c596488d872213f424a488b8eb61d7c108487780aa00da438ca4515a900de01b86c290df2cbc1be886d8e3215ca435cbd30a29181e391860689c307541a084e090d3176c2a28b27082e2a421b9c37309d70e3436640a3814613ac59540a3944a2cba043c0a3010d2196063821a881b103410d48638cde18da050c0a1010d217e440821e90bb13047ab485792be1aaa42ac0991045214e7a28f5490a336fc47e8dc0858b1ae46bb42999d763b3c77241b1853206c4162484f9d2621367338e7c909735b444d8d6e8667) (q (ReplayFast.packedGroup 6 0x2c6658c8b2e8827220c44384129647217c3fc82c0913b22ac3ed45a98b522272590c09302292c7e594833b055a02ec15348c1918217ac58ec0bd0b1d2c6e15b82808187030c2b64b1993ae0fa24b2cb2f13a6259258bc33b054d2c560b98177101a1fc44018ad2962702041564a6b814a29aa588c2bb056a2cea587c0a502852c3600b801107651d7e4b8875e961720a440989f306322c9a584cb29056e066c4d24b078bd61bfa581cb2d07e22d5416148af81661842456c8ad115e0842363c7f511ea22043634af7965a17e4579c05906b1279627689e495e30cec3f3475f8ebe2a02577c5fb0b622a4a0e7c5f9039d25366f5832d1bd103664a680d915d6358a06cc0d91af52bae6b68d6f1722356a574cea11d3e10b44c28b2e95a71e2c4044ad1863203bc0e586c0889300bc0158204839f19bc22440d3839e034a567cb2d00b2140c1ac4acd948a12dc56a4acb8e1a0d32560c013001e1edc33781a10b112afe5378a7303ea033a54aca9517ce2a3255ec29f0bf20e4455ccbc30b0d08ae6a48665164e35dc6bc822b1ab60e4a55acb2f143a1b224fac29713e92ace2148a6513ea2cba558c319102e0c22557cb27031208e41014aad853621d23e1c93b0e8e1f0a555c74712252a8e7728ee70d323b1c38d4a97863616441844a8b964e22043fb86b09513026413d4a87885a2604597496592ca21aa53fc17514fd2a0e26e8b3a950326345178a0894ff105c3004a7b9b7e0b4c6e0446d965e11b45af846e94f313cc51784210de528fe4b78971095127ce1848b6f061d1cee3228a5a8e6f1cec39b8dbf1b8236dc6d58ba11b5125664b88a8e8ee30944189476b8cb22b8c4c746f5830e1bd21ccc3990ee10d861cc876a86970d2c1b04337866e35ea4a6c0d91af91dc64ac877086db256479e436786ce202c1b68e70925f0d9c736476986ce39aa1cbcefd072d17ee2fd8b2c865b0cb44978b268e9717643b44415802a1d2a0bcc179082923a62a5854d147d21de18d8817061921a63a3894c8fc3172c43447cf8a761f3a392c9750e1e1c92241c97909051ea659786550f511f2e19488e881a7034c43b47bb965a0e442fd85848def20943f04521837a1f2a215c42b116a14840578b288a4322d459480910ded014e290838f0f7500de0298036886b14dc21a46058de227ca21cc52108720e3c30243d787ae2caa332c72d0cc929de3868a5d8e4e11724b3ca1b0e92283a4adc0a5027d2386595853511c118463088b288daf1b5c594490992e225bc108489182822dbc09d45358bae174c59d412182422cea299c5330a6a083a3ffc0e70d891fce3aa8797927222d43ea431d9df60e5a02bc0570d850c5618e831516751da6108829b10062284327474b8f6e13aa284c9790a110dce3e88373041d1d1637483d48ce72c9c37289668c9f1fcc359461f8de21d1230ac8ed07b9184619d83a48b472bcc1fd450985be120a280c5670ada06442a285a2890b094423a448395ce119223ac31b04fd119645289cc88af1a8451b444b8a5a14bc10744118a0613521cfca1b073d0c7e07380eb041d0b8e2ec85e885b71da43b5416385b6058c0c78b26806f034c0e08036858b0d741b285190456356a13cc4291d6109ce50d8b2e84d3286c5074143827e2d540a141f580e201dc13f41e39dca05be4ad8ef70a11058e34f8bbd08ca11d4327816305b609a413986211f161854305861f0d2e0b9c18f831b062a0b8c1708dd5102629945058a0f030e360c778816f02a61e5c3748b2d165600cc1d9416f997e2cac2798b2d12e6063c0c38cab03221ffc0678da902de12b45188a290766120c44883f90d8623b437481f504f21e5c2d181e30ff905be6ca818f1a8e17bc1aa86111216061c7ce8d5b0d720e4c28c87070e26198c162816f0ff6115a162cedb165a2cac2038e751cbe18446ca867314ba363c6d082a30bde0d5433282c51b1a36746dc868b1bc20d5c1b38e6b1d023a5c48587350e760bbc39f874314ca3a84755874b1b6637246ee834b06c2399c73e8e931d523b043b187690cd61c5c75e8ed51dd23bec1cb89590ee23d7c279897311da112c20884851d8d12b602c850088eb193c0b18bbd14ca119450784f3165a282c4b98b2b0d2e0c5423a8909094a12b420186a707e11f763ee8b288c9f182c30f8a730c3e182c537864e94e701fc05a827e94df01ec040827e94d7008400c8b290676157a3cdc799179e1e6a42fc88510bd193e30a8bbd14ca11945078a6b00e20b6c1368a6f0d22185430583350c9e165422b4a6f965a13cc0c38a6f09e628bc1c8848c94df04fc07583b294db206c48e86ab122529ae30f860b04fe01dc34882cd05aa193a225cb2b1d623acc1bd844b11c2174c1194a5d8d7235ea327cbbd14ca11945968a0b1656283c279897305b6061c30a869711da12141c8848c890b13cc59683b3090a01541fc44658c16193c50d8465093e2cba470cb2b12e60f744768b2c88cb1e2450d8b2f08ca0dec59547ff804200642ad80a9019d1aae45988b1042117be6758ce902a517b65328a0b1436297216dc6ab09e6187c30585ed0bde18543ff807b00fa0a0459682e305b604fc517839109191ffe30f86ab09e6182c2f685ef0c2a09ec13e808105c60b6c09f8a2f165a0e44246475795de0fea355c6ab177a29945078a1b08522cba390ced30ffe) (ReplayFast.packedGroup 6 0x129c11d4c0b87fe0e9a604c0ad0915301e4598606980b14646cf476f8ede2a42601ca6114be15ca5f9cbf304353006122868897ff14643834bfd9db63b7442288d697f3192c5edc6b509e92e8e3388bda91af27c446b42ab97460aaa5face9317923aea471c8e317912fce596838507fe0fe25f8c2d313f300144fc4bef9ada35bc120822f111d2fb64b0844a974f367c5d34961964e0c644b04beb800a189a395c9e11f161caa4afc95f164d2e9e6d48a3b1b662e9a5f4cae315a92f9e6ee834a97cb086c1ce83a697c714646cf8db2811302243624969892a2cfc4b44be18716122a5efcb2b008210141ec4bdd81622c7a395cf491eae197c395415d82ba2cea1eec3dd16552d4e1c586cc8c2b2cac1d58614881b2cfc1ce432b86561032427c84f17910f761ee8b5307b52f6e225881e97b319140c785db089615925acc5db176d2a8e18c8b5893ab112c39d480b9d7a3b3c551880b1dc9038e21d84df01c613524cfc0b113a91c5e322899e8cd7101c72e45c18c7618ca2dfc66b0e2d0d7e45088a3042106d60c881b485430a841af8ec70d3229a22ddc0a5043516c62dd85b10b7e17042de88c716592f5e0c3851a97ab24244fb4b17962e2ca25e9c4b712451f0e45a87c297a322dc359c8030d652a2e5938813153e2a2a5e7cb3d110324c446a47f5964e22043fa86d496ef22cc5bb4bcd9272244a5e5c93312861ff24ebc9d70af52ace21d8ab2971b25b414945d5964e221437385d4909f39d45968b2b1cbe101c427464f9042200c3274b7f94361e525bbc72715951c561f287150af51ca628986b50e512ba6422821b135f3b6c2558edc91c739d45968e691cfa238a0edcedb1dba21144d781da8c0f1c343034a4d8306083a44bc9651631223e4478897043d0b4e6df82d31b8128d64848a2f142525760c1851a8fc710ec278443188621f8a4a6c1e50fd90e560c78394837307940dc821e809300d402448358e9e2932361c96314690fae595803b0d860fac1ec480b89423ac2394c4bd09ea20d2090c72909e9041e1ea83d9020e0482356c975145e259a1cac65915c615921c1cb8d16fd0b165c68b7705890a865748b77171a25341ca880b05421ab41c18ef291e32e345bb88f08e2f2ba438b470596ee2e34382475995d21d62285cae90a151c265bb8b8d0e111c0e5bb8b8d0e050d7e5748b8d16ee25341af429596ee0a5239acb77171a25721b2cb77171a0d921aecb7706b906c65bb81b08a332e3428c4695971a2ddc34a468b971a1cd2005cb8d001636446d3433f95d22e345bb894d067d12f634584bc89eb1a2c27a4bc995d23aa25e3cb8d1b1d2f0e5c68d8c97832ba47554a83831e19142b7404980921b0a30aca830c291fb647a87ec977f286c3aa8a0a977b00ec019413b814a04ea5dcc1850a352ede0c786450ac923563aa89128e571a2c39588d4976b145c6d44bab89e209541d94ba79b9636543834ba5859e2cea388c71106952e8e0d2887497432c9c0218b96973f2ecc1e94b9b89e628bc2464b999656086c1ce836b07b52e5e593818503fb176c0fe41038206032410d42a59276227c3e241958a0a0a920bec19502fa146a490c18f12412e562a48b2a8d173e7433d8f9e85af36e434542d385ae0b4c10d4b9184a21cea5c6cd8304a6361249bcb291b5636dc49b4b579dca2d5a5c5c9e11e91134e33884d2940f13a450349b5943626d25c3c7130cc51ba61bd8b86808f1ba40238b2697130cec18f87e6970f190c2b64b83841e16441d986f897031084214847096ff2ddc35c8b27048217bc1624b7d867603bc3f34b798c8a0a02141c32905052d9e2748b668d5f19c435742b18ab60ac21aac35516ef32a465580f08b57367c6d985aa96eb0a5c3754b1781622c5a5b9c7691d012dc604e827a96df02bc24548fb914e22a410842cd873a0b34476435586aa06c447d8cd48d9f027404c86ce93932cbc43589c90af52436196890d13e5067e3db8391033d2db641586b296d70df41bd886c808b011403083d896d300c401583d896cf2cbc1bd89069507135c54148d7895627ac46b445d816602c422e8b2896c7086c1bc844e83ff19e40ff49bd937a10845b1821a96cb0e4433c89868de7127c05386f296c716841d3441d9d1210747454b6181622d525afc34b1b9237725aec6290c420c225adc4290ac52d6612886a113e52d5e0b78f3696ab122c5db848c88670c64219417f964e02fc0bf803b041d2d4628f84b48ac710844498491014e086a062cb270632063c344804b040628f406285a10ac6086a436c86d165d2d360c285649697119c03f846e96932cbc38c8b4482f706840bd434b929a0d2a331c94d0cc50d5e4a683568e7b253439e42ef929a0bba5a3c6430a3e15b25a2cb2f15ce15ca12cc9ed04b22ca246bc8d704352d0e412893d10f12d061c88685017a161231fc63f0515290e1d9862e939b02c4521442d885a2614597406d931a2732035c06b00da122a59fc49500f2122a212c4d9084a135259cc18f0632205c048827a966f1d1c48d89128c9f29243274b3584ae110c0568084966706342cc856a96631a64763482d9b9a1a2c34d882c964b21140ed80030b412956322866d0876094431b49218caa09ea3b7c54514aa14ec2b245ab8a2e37222d4c5ab0b511db63b7876d12411036320828a82333a2474581190819)))) (q (q (ReplayFast.packedGroup 6 0x1a8457a8c2911de20d44b189b502e92f0635086ad00752e9e28f8b2b164e0bfc5de8ba712ba15dc60b4ba781ce06ba4e2ca3f00d926de4e28456936b115c38c89b71369111622284ea833f004c007819e967300540068b388f8724743e14b1582e2304239ec193116e2c5237ac523049a1bd21b3c73d06cd0bbe17783668e7f1cf439f44bd85de1cfa1b1c4bd06c50d6e25e835a8eb32f043ac4ba397823b025c1cbc11d7d0cde19b8bc681b303645e343579bc60d5a59acd7917852bbe1258ba295a3096c5c1450196f6140244dc90911351ef612987bc94ff091c60f46af8d5e2ca2503ca071655295628f8a54921b1a8c568489d8ec222720bcc17114fd05d60ba8178882b004420a48a19306303a05fc5df017d193e450864e9017094c48640d181a22cd2213c54515dd014e21380528b5716ac5d3429990160a62081c0b50205306e0e48c1a977b07245de4c458c920e8c36f49b9829226e2618c08d04f5288e04686fc8eaf0c645208c448e6b013c0ac813c8c5b191431645a786fe1b32048c0910b4d022604f80888cc7288c3ab41c1838206f410745af8e6a198a2d6c5af0b5a086a09dc153027509ae594824b04d60aba489c89f122529861538077055d297e6e487108b5730c42d5470594c2297c435434b8e0a0d2a622c0ef0d81310e5178a0e98831914225862c987f1d3c3a98210861f0c64128830e987b09145be48238c8a208a09cc3ed07de04e261dc5190d190d4e5208352986f283c61b845698730cec12e87e6906b20d43a54c378e9e242261ac6a118691ca632f864b0e5128d650d8749146930d612e8b7c845708ac5e140e38d42038a619ca410d7d2e865938321038a2e825e6c825179930c632b8dc8881b0e442064c2f816a1232616c1c507651ad6675815919d113d6289864b097a1ad41b184f506a130ae1ce86829813141c6044c2992e225bc3a54c1182ee30425bdc56d16f6159a5dec0eb17791e9611d821a8e270d04189415d99d2056e0ad815c8d972b2c10846578d3636aa184c7130cc508365208308836f06dc36541ed83da08343d2865696930db47a440e389fa0eac071471397fe1c4a1c1ccbf1a922d2428c80050705309672f8b2b165a39d420385be8a870d542a18cbe94ab1a8452a4c239cfa2f22219c33b0865306640b831297e72e9c28b8dc896db188c306827a9507147c5c848d79db63b743f1c4a7095e2cea0fecb27008607f23e3c66d0fc51efe1e088ce8d1f0cd4188457d964e176c4af44dd9bc20d5a195c4b111ad00ee01d85f9165902fe34784dd065501ae28f857c807717ec5938c2302fe01ac4128bfb165a00ec28380be8afb168454143eb831e2de205fc3eb165a0e444b98b270cda07240e283b30f7e02fa1f5cb2d072219b429b80bf964e2904604403b8bf62c9c611817f00d620945fd803b12e62cb405f896f12e21aac49c8b2d072225cc4128b2702fe19b459585fb063209443aa8a1b0a0e15f421487c7164e0fac07547c7876608b44848c288afb2cb42458b3f01662b2c108880310ea21f402d8aaf0a9102fe5938b290496307c5ef83910cda2cac18c850716de2edc60c83eb00420bc42f9403b8bf62c9c611817f00d620945fd857f12e619b4596803b12e225bc29d8973104a17ec49c86ab017e200c5b6887510fa064402d8b27165a2f7c29c857d0cda2cac18c895f155e0ecc2838b3f17e502fe59685370a722c9c4848229041e0fac075403b9652092c3e385370a7215f43368b2b164e0c642838b6f041e00ec1ec80bf0739308e59585db164d253e336820f0766253a07ec06301f930866bb8bc287c30f841ea4bfb95222fec5464bb78f6e307c0d74b718bb20a6c5494b49997e35245938519058a20543134aa3838a05ea035c66d165a141c1c88b2700d607140e483b3091620a42fd8aa31656176c5934aa382fe2a8c5228a8d12e630540564aa38cda147c32286de835f114c60a406b98462c9c035817f8a3e2eda035caa300d629245228bfb18563082035cb2b165a17dc2838aa31436308c128866d0bce0e4459383190bf630b4571806b035e2b8c50d82510cda2cb42838391164e0c64595897312e22f7c4f98c090c42309459f84eb183205fc1168563139106be54689f70a5203c414d842f16ba0c241f58c090002258c19a84950c1a1a4410781af03062d245b88572985b2cac59685071546286c61182510cda0e4459385fb18562a3450580f10e9e30241f5829b0f6e0004107895d0aee305a035c2510cda0e4459383190c3a189429c8309167e01ac3db845312be00940c48b9498572cb42838a1b184609443368391164e0c644b9851f0a1e30a4484822d1812305407583ea9813110c6044c29964e2cb45ef866d07222cac114870d0af63094220817f184e30642f2895d095615dc5f24c27814e12c42464c25965a0e4424a8b3f09d612ac0bf85e495472c9c5514c23964e176c5954c2191de30441714c1f8306255a60ec45d0c42122a287c6490a1d306e07a83ea8ca7194c6b74b6f88862dba60ccb2b164e3054008803b02fe26ca60bc5db1505303e3878c0e982b0ecc20a820e97933a4c5e44c1381260e721f0c3e107a5095e12a8257041d123e03b80b5091d0fae59583af07d50f9e27983e7141e1e241ee4c118e9e27d2607c8a30e45255606a8954981b3b6c76e8ae9095e) (q (ReplayFast.packedGroup 6 0xd543968d6318420e4c28c86531b2a1c0c1a58bb50e21232e2e888ca8b9b17344654c518032006c00e8676818f031c1d68b2a8c5f19bc3174c4f8b420e1c2c74c4d831a16642b342f78a0e0bda625c2b7157d268649e87d48beb063c4d045c782ae1fea2c1c9850b0515360c3854683ab061c10740c783aa149c2fa869f0b8e172c59540c38186159205ec0c7017a08820a8c54d02a2151a624c4fb0a19304e0c68c12922724ec4894c478ec20a9261bc93b116a2aaa60dc3ff18352a96285875c8cc72a943314c238e1a1e6a47fc8ff0da5307e2798503022d257626f840912b90b361ff8405059926ce3d5822085a3034c1074231846226ca166c2d10599306e1c283f09713286c44b4abf8ab62afc10d413b82762e22555c91d155530461a48b2882cf156c0b38b10981f01442924bf3891e086a429c4c11ea90b567a184c110a50b4616a82d10435148612a8520968319b45a04bdf80b20d244cf4bc795ea21ba55fc093157d19a63348b3a9787092c338862e832b19a40ca4bc183460a9a5dbc6650d723082521c6711485067e336819e961f051c5874ba7833216642c642b7856e2e9a4cfc507133d2eae20289fe974f06342a34ba59b920d5a2d6cceb19d205642f785ad02b92e260ac821a966f0d5459b46478036006400e864696f73a5c3ac4b77970e1a6c1f34b6f8a3e19b4317470987ce1c2434d8b86966f1994610476f8ede2a32564c26701ce1f9a560cc2917f5298e2a989f9921604222d8c51f158216c45648253130a19b4322862e8b632c9c59581f1158225fc4c1829b0b6217ec5948bfb12e224245b885d914c61aca1b1c82d06c620c461043639b9a27e41b14b05965a39d42038c2295832c9c137851f16b22caa53fc939104a29fa004ca2d160a250c0044ab58632205c4f949c799aa053a1b1cdcd105a242c4e3435186c60d4253fc91b11a90506053814094b719c41d9863693d3094c455862a8caf09840bd415d82ba33aa255c7110cae0d2a253c4ab094d1c4e06a8712872f0a641cb485190a2189a4aec0d708211bf64978e8084c7098c37e4809876627a2137c5b104dd1f4e3e98808838f071c4ae4a3b800e2cf20a7cda9165236546ad8d49197e0d541c9814e897f33ac2958ce88707192421484be829f0e0c383814e8d7f19645718a5a87030c6435f435b86b60e024e3c241184126de3388b6e8d7f0c7c35f49b58cda2eac1da491594762f9a440c3ab08211e965de8435069d053e5c388511216053c6758ce90c4e056400282d28e270c840df87128eaf06c41c9465b9d2e2e0a30ac43b0f49170605586c48b7b06c4275c6ad19a91346324809904fd00de01b820e888b196c2e0426f8b7a29142758b2d164e2cac2ed85e70bee00ec2688ae3139e2ca433780bf04a21114137857f134909be596803b0b7a13ac2688b2b15c629144e78b270bb60944022826e888b0aec15a861484df2cac1d58445165219bc60d83dd0eae03bc204867f01561b14137861089a32b8c2fd8bbf14361d544b8896f09a22b3425b8a2d144e2be44e38acb104a2dc448a89171101263e04e8ab489d716f45718a45164e0c6412885fb0076011459689f30a3e20a40e28a8d12e627145948b89088213aa4b1c89f166d1e96336862a8b7b16f428f80450f8d16f6595803b008a2c9c3d2851f0b791e965968b2b008a2c9c5de851f04a20c6425883b48b7b286c3aa8a0f13762efc4b8866d165a094428786330cb227241168bbd076912c60e289f2894f12c425387a4808b16f402248359e723d147ac865f0a260d8c1a88bdb0c9613047aa40498092083a3a6c04f00e9194e6ca8d9d0d1a2fca2f0ced51dd108f66b6823d1add13d67aa84f48b53147c322898e87cf36543818b87176a16ba082c26307cd0116022830502090b3616682cb11d9160601083ef814a157a1f3cb2906920f8a1f0c003112d04163508104832f06a40cb8b1884731d345bb41759b7e37043268ba4820b01145958b2d00761ab45938bbf12e61d541f3817512de25c459581f1165a0c0c1798b2b177a1a445948251020a2eda0f8c51f16b105d659685f9104a2efc4b987550bf62c9c49c8b7712120c6418182f3100621d443e805b00e611641ce818904721b6a022c0451659053e6a48b27170e16bc2a981098ca635b2022c0450a3e04240a7817512e225bc5958b27177a0c645ac8b9d035e08a414d85d9084e2f7c0f841758d4200ec5958b270a3e2d642fd8bfb162a0a6c4db817487bb071453f42af948210ba0f9cf510b523d4a0f8c18f0c8a28f4035414f964e2cac28f8b590d4225cc58a803b0bf62fec14d89b702e904265958b27173a147c0e2895d0aee305a022cb9d0089041e5808870819735b44478d6e808b2f045958b27177a2e9c35086910a3e179c5d785f70076286c022883516b10116594866f06760114560822d038a068461b8957085e0abc27980cb03e207cc0a883e1020e2cec1f781090a1901165948b2b0bc22ca45d785fb165606bc11483e3015615dc0cd83a502860204072839d07ba0424353814f02be16045f285e5008a12e42a2896f12e22dc45bd45e1827202ac22941059652179c5d785f70bf62cac1f180ab0bc215dc0cd83a50286010404080e5073a086c5f283dd0b0204122f0cb29165608a41f180ab16e2066c1d281430bc202044d948359442) (ReplayFast.packedGroup 6 0x1e5c594428f943627dc50589850c5903fe321841e80c7018c597865501fd06ce2e588c6830317bc4258beb0481019e5938b9702f60104594896300cd03fe0318b2f060a0bec214841e81f315142e58a9281eb2cac27480430f41019e2ed837b124219540c780970b4215ba031cb2b01fe039c0758b2d00c6061c4cc406385f60b943228a3d04f6027417d830105e20b9433e806700c62ca406a8a1b01ce03ac078818101f2083c594822d01ea2c9c5cb85db0082086c1bb806a81ff018c4b18b2881f32c9c2ed8371182e16c4025821b01f203fc2c186cc830324e43ea88b101eb24e450d891d0faa1e5445986e5121227d2033c06316520bec18082e51656019c0c0851b0176258c5bc406781d6039c107837108822d4c5964063860a0bec39d82fb06020bc417280670cfa0354078830501d6039c07a8b27143626045078b2d00c627dc48e81b313621b945958999103625bc46a822d04221e5c0db41b394362604507806313ee191452d822d17ae061c140828f0faa06dc48440f58602039c0758b2d1656195c4cc406785f6019c18284cd0cda207a079c97912fa18b2033c30501e6035417d80f105ca286c5968067060a03cc18082fb01e22cac49e844901e9019e594893b089206cc322818f0e7609ec4fb898100ce25c46038b2b13ba176c4b0822d133106ce50d891b1362244c45081b31056277207ac5db0c8a258432b8a5a81e70c1407882fb164e24f422480f501e616943e18b2908762bba2d2c2fb060a1cea224c81b123a235439d80638b4a27da02ec44908b2018c02e41ed947a1ea20dbcacb0e1a272c3cd81ed0ca206da2d2c8bd1176242214ec9710539167e0c38956851b0a342cf85a512d9318e597809518c51df63be88348fd71fac35946af965206743574c81830e005c12b864514792d9e5b38b2e98ff17ac298868498fb10a42108496977324f41a38939065e2ca24ccc44b041e0ecc4acc37116a5107e336841e91bb00840118b2d075a0e741c385eb1605117e0c8818f08bd224e28f87fb0ad5105e06c833705461cb46ad85431a8d015e06f803900ad0c9612888dc832b265c4cc845b082e25620b6c697032905ae0b6816b0d4e0652145c325051521461328bb88d8b0264428409f8cda10a4449408b8116027c3624c198632306263dcb2d0a0e0e4457b49e38cde147c52b48eb91d6086a244c9490911136626c89e298f30c6c40b831098cf2c045f4c979148a2fa260dc3910a0e125a293c5270d3e2e423b8c3190ee121561a48059044119a60238b2a86530ca442a465d8cba19a25c7c3910f0517ce5948021003209142f948f18caa319a162c8f1058a2c9a53fc39118e528d65998ba91899288e2fd85eb1529257628b855316511a2632282510d110cde19b8d6d01b20a8c6a48d47171e35ba1bfc37f165912ae255834a8f9b0eac4ae413b8f9a04ea1c0c2450701218e4ba8a348b57092c431436586ca16aa02bc01100ad22ae594819b134a03242c6485386ca214a083c98d020d152e455886882a3152c0a849a198362cb217bc2f7165925ee3a389a092c7227c53f492d9276258a0cbc1ab032d1b6636c8b2884c710dc131436987520da2331c44304ce036c04344f9933213e2070c3c101c10f0e49686628493092451140d38786034a11cc97b04712ede5db822a88d3025c2344c77803a00641204c758046007c1204c738cf2123210ac1a5042a21ea638cb2f06ea126c23647e993321fa2637c37d00751ea62b587a9040531b659583ab165920ce419887a98d70fc4018835898d3063c6344abf9656010455f43ef9612314459483ef0ced31a62ed8674805700ac22c4abf880a0f5a432cb2d081a0e441f8446b8bf62a4a060cb2f0c92092c597809908ce11ac06080fb157d0816196891d0619017602e820486e70b7c11283728b17163c5c2858a8f53012c43245cd965e0dec3d443bf8a3a1a8c1df85cc98cf025c13e4c6584962c441404079816a01e41594c63893e11aa630ca9f164e010c5954c53965a17e402c8c5315ed317e593891d101e183a158c2b11651098e047826286d30e341b44c5d8f6e0e1c0e74c5b802e00441d9867109152c7661086b904552a2658e858493b70c6c324825115112146128864901811c8e33789da8e131c244288b8689f322e4391413f829a13e409f4c59965a17ac1c68358989f313c10d444f84360ddc22748538b562f9a397cbdb0e5e214c325437f96061494027805504360dfc1074c5796121792621cb2d16122bce10d839d127f0e1c58144af9302259a03ec07d1885129e25784a685a31af4168486d965e26044364141828e0502164cb4b059124c6596850715e51776498893f0bb92e061ba8b8098ab060c1668280930f19c44c34c5397660fca5bac36f08a62d4a238c09714e611c2038c07f00e212424eec90916e9015e4a4805688d32cbc4ee846898872cbc05a89dd188520b66ce89371b7220b2157c321055d020e00f8019014e1084248407b98a62244041807b08d1314e038807908d11e6638c8a1b0f31310e05a807d08d12ed63a48c42947713f44f7c391167d16ae1aa872d1ac630846cf86950b560d2a4f3ca9f151d270e4f387e313de28ea255c703095516be6d585ae91e702342fa4711965e1b1404e8a1b0af5090612086b9164d194e21089c28a330c6c12288f28697))) (q (ReplayFast.packedGroup 6 0x177c59640dd810602545db8355197e0a8c09184f3140228bc5968c6d025203742658b6481bb1efc05880d7065a1b0406e81c50ce22542094cb27029a2dfa091cbb706aa32fc041809501ae1ddc3c882a3065a284c4b98b2d1656048c19d8b2d0a0625cc06b891d0d72118461085191ac6132c6ad824900b2074c0e88219041e0e2c1ac4123964e1efc0918b2b165a0d5465f832d099604a41aa87af197d04a66ad8d63184231dc63a8b2b164e010c26f80d7049204a40708b9882532c9c520806682471b040e287cc81c3051c5904083976e0d5465f878d0f0e2ca427c808305be25c430f4083841204bc5db8355197e1e1c59484f9012a1e343bb879105460cb404180e11ac630846b68d6f03c2048c1518bb706aa32fc04a812f04121e1c59484f901c2358c61080d712e624245968b2b0a06137c26a822d165a1ae459387bf05f1048e5098a310f6228a43da81ad113220c42f4820b09662cf4091886110b62a32091cb290d0e1b5c23d82530402240c26881b881c3356c070897318f503865968d5b01ae048c59680d701c206fc1a08c7b07763062091cb27123a05341a083c1077621da041cb29065a26345438981132e280c59784ff025231dc63a842116522504101889b010612a44018bb1024504a66108d631ab6080c44d829b0bd212a409488410d65082604a86a08407209c4b88894829b2a542fd8b2d07222b3a097c095025e2cb41df8b26825f1a8c27040fb893603ec01d8b2e82532ca44a08b27165a141c2168981132e2cbc44d829b116e200c52881bf07221acc09181910f72080c2db8427126102565968391054602546108d631ab62cb402c85070bf20fcc1ac8bb31655048e24986ef016619ec3434095812a26445db8d6f03c235b45978355197e1ddc3c087910f0e1ae440a883111322c9c3368b2d0a0e048c21684410886283c51887b1145204bc010814d041228a43d88a31065a0d5465f87870cda1ae45938d6f1ada226441881e118ee2cbc3c08021000a05340848129165e0cac11e871f0fda1a7211ec6d3120209441f54129973604c409482af123e223c35b88fe8413042459480b10ab21b24369820904022cf2097c6b9164e35bc6b6889903c22cbc3c8878704822fbc0f2865904122cf4576809304a217d2091c5070cda1ae463a8d6d165e048c010814d0dde03f407d8987091616c409783f2829b0e1459641238cda09040538b2d0a0e0e44245409593222edc1aa8cbf05460cb42148a79124e246c593854301aa356c6b18c211ada35bc63b8c75047a090c2108b2b09d2010c191809506aa32fc08e814d024619742484095822a025404f824094f32edc2388be0810731d463b84210dde2cb45d6838501060902238c355197e192404c8777065a2cac27486c508e22f7400e8b8088e3094436280d509d203443248099085200640a380a708e204541b78039041e08b453c88c697c319245db8355197e10a41968b2b09d2318c6388bdd86aa32fc274809901aa1b142da4991976e0d5465f8791065a1ab45da8b2f13222f7449380990c920354362848506f22caa5eecbb706aa32fc3c886ad165e1ddc5178b27141a25cc07a4379965e13a403e846706f216d2270cbb706aa32fc151891d01aa13845bf4bdb964e2dfe6ad86b9163525f641684dc92af1d545bf420d8632083248bc97318da27da234c42108d2086a054cb29015225f4156488f922e247c59e43b5802e004429b83b4805300a44ab45b792e615142db85e8835b06b40d4888e8c7f0e1c2cb858a8bbf26345438b6486470c8c34885df0c7d148629c8520978b191428f8632973f228450d89dc8e831d0473a8e8096b719b45ad4b79841e0ecc5f04b538a0e02c41c58c5a87270d541c94b3b828e029c0a240ed81da03ec24a4b1b9ac6308257bca1b0e9e308a577cbdd16512a660d8874919a91f764c2843b0dd50aae3ee82aa94db0cc419e8b3a8487090c4448b26833f17e40cf46358cda147c31a4a6b92122cb4595822d086a083a0d9c3ad036528ce614860505c5287e6db8dcc942f19b421486de93db1ad45f849ad8bb2279a400c64904a210a45b746c790021b1a4bec077016a12424abc02506b1248659683f907e617ec26649138bf626b2473c4e9165e1e244c08a0e918f045c50d8971052e283a425cb290ce22c5a415c42d0852259c59747c393021f0a3e4c50516751f0e50d8a0e8c97285c50744cd92e60eb45fd435b93da2542113c66d146508866308545099a2caa028c051044e0882178ce75125e3a043a088e70a162e0c769876705b61dd4774831d13c23d247ab865f0a260d6c5ed864b1eaa3d1479b816f1dca0bc476745d18a8a174454947a194d62ca23cdcb2d071a2bda3cbc91d0f2b206c46a46cd809e0fca11cca1b04722424180465789a22cba266cb9f099919460d28a608b4f11042d3419d833a1f22316cb2d073a17e460788ea8b4b0e741c382c28b0724ec53640cf965e29cc04b807d019d13362a28c6107a90fee54e891f143e2b741fd4449954e2a645494119965a39d408c874285e3399c1784301941a2fdc50542fb8ff22162178cb051d75018e031851e8097063c02542e5831a2c6a147cb270bb62f1459c8bec83fb206c5554067964e063c0fe406385ca03c417d8301060a018c59580ef12e60a3c597873b01ce2cb4229859f00ce) (q (ReplayFast.packedGroup 6 0x2ca205ecb2d1a9222745ef4037839603d439680d9006e2ca46d482370e7e351c0df8b2d0e5a03644b18d951b4236dc6e6890b14f60e7405e891d1a9102f605e854505061a0a05ecd4912c629ec48580bd165e094449c881b0eaa1e5445888b31212147c5488873102218b414b84f308ae2824509843104e50a0e51c87ca817b09441948d46806f072c596822b0672018c6a381bf0642097418986910d2e00dc4b180bc806f148459681a307c61edc01b41e78eaa08e205ec1a3165a17e46a48d4700b221540f78283017a24fc3d541cb81ea1cb406c800b1a8e0c846a48b2d0456375425e82370e6e368c5bf8245037e0ce418880db03461edc0e785c481eb2cb40e5835915322cb40e581b119aa351c1908d490456247440d87bd05f20cdc6ad832b068219f416c8d47165a079c2de80f5165d0be65968d4910362a640d88cd504560cac0718d4912f6002c6a382d9165236ac28b87390e7e37346db8da11b2a23ec000896f0a3e17b41ee82f886b3105c0e642f98492083a16cc97b0b0622c44b785ed13ea089a0f3c0a90d5e0eca0e6cdd5097a035411b833b0b39072e6a3822b039606fc0e28d5b066e002c1ac8d47038a35240f381cd01aa0c0c16c84df05f2104216cc91d0362335449e88d505b22cbc1bc88a913b50de63a383b313b624b445380a9121228bc3028a5286b3375425e82370e6e36846ca85170e7236ac185432b8362335437889710c010c9616f823c861706c466a8d491a8e0ecc124820f16a607845108a9f14650b662de82d9045222cc107844101510b662de8a1b036233541d980a91162242430289dc854b22ec5ea422b875e0a9411582a50e5a036400583af001a375402b8d5b1ac62c746d187370e7e20b449b89631b2908ae25e872d01b2002c00687371b4608ac02b8b7e854b0ebc46781b119aa2a641d7800d164e351c15180d9054a036400583af001a1cdc6d1805716fd0a9625e873f1baa015c5bf8da3105a24dc1528d94846f36a4594800b0e721cdc34d8d951b4108d66068235046e235a140c63b05b20a02174c70305d10ade12582b684ab0264324825513450bde297871685d32ddc2d742d196560dec5034257802a003412b88f2858317bc35a86930c4d0af67998f3710ba197c289872f06a104c62fd83f28047008c09842718042006418d855b01260914354425381aa0cec587424381aa26e2120cb2f0852194a030c43b083d00c601880610a1908f610887ef0fd500de0e78036844f2cbc27485cc84170dc42b24209965e25e446941cf871a073a100c64516dd078600a837117b1071e45c86068377289c32541b98eaa26c20bdc25b02f6083a048c0e7012106b62fd85ce8333200c22640af815e09c4159418991fa0af4594414d8852089a0a3c25b0b8102f62fc839d059a06241118199017a06ea0a2cb27153e0b0209bce75165a1d043a1866b0ed104d642289af0bc904c600e838518f904be1bb821a81a719145e140c1965219bc2d940a981aa2ca419d825d130e02c43388507070a2c7c054821b010b05240278144807b03545a98b0d0d5a2cbc4ce803c81070cb40418d471a92249c48e8b2d012a2dfc3968355197e1e4410080831a9202545bf872d06aa32fc3c88787123a292c3a48b2d1a8e2124421882f1072211c4a0812f09f2034c04281cb03c20302042c24f002a00341fb8c79026a04c404282e90996283c50587b312e621e42fd83910e65034e4248843105e20e442380d31482000410184a911360b7c3f540d3826e051c59680d3128214cc0a68b2d128200041de81ad00b60bda0d6c87f1006226a0a6c20f102e08b40e381a510fe1bc43d981b8828f07840604137965a0cb41fb880b0616093409a813701821af462c82d0825f020c6a4809516fe1cb41aa8cbf123a351c1968251035a020c6a4891d124e351c04a8b7f0e5a25041aa8cbf0f22292c3a48b2d105e20e419686a101a205340418d491a8e02544a08b2d105e20e409787b310f221fc2fd81a50cda0e4428f8584825f020c6a4809516fe1cb409b813106aa32fc493832d1a8e211c3c8814701a21a841018749165a283c5958bbd0412020c6a486a1124e02545bf872d16560cb41aa8cbf105609445258471025d08265978297045a253a0a6c507055e10bc1c581e713b62cbc104805b0f6628344638973100605341ac420990f221fc2fd81a50cda14dc2c241ad93e607240d64201965214644aa81c50392051c1d98b53049229020f0c20305be28fc2f441b988b623da060c203018106b612880d113a905362fd887c828f1a841288355197e292c2de8bb5165e2994595812f8d8a192404c837909a1030616f8a8f0d66242204acb2d0a0e0e446298b2a8107025421d808304a219145b7403d965e030404c8149007a0452094c2a3176e0d5465f8095010604a45938b2d087603443df82510d423102094c91d064a2dfa091cb2f08461b241be839481bb06fc22a40d7837e077c6ad8d6d1635020e04a80dd176e0d5465f878d065a080c16f8229010624740914083812a03745db8355197e1e3410182df04520cb40918095010603745db8355197e1e3410182df04520cec06b82a30d72118461085191ac6133c2628d5b0f362522091cb2b09be2c9c5d080430bb60ec41ea83711482019a06ec083012a037435184e1121a2c9a06ec08301ba) (ReplayFast.packedGroup 6 0x45a1aac32506a913fe27984ff146d011e021804712ad16c62978b4c8b5f2cbc1bd864308dd16ae59683910a0e314a2cfcb2f06f6190c233458b80c637522c0cb29003216022c1cb2906922f022b3c98115a90c265948dab0a2e0c222a1cdb30a67145c5af450d9652029428643619cd239d44718e7d1d760d3c76a876706c23ba477586991d8e3b3a295cb3316c5026604c88d88a430d1c49c82ac87632cb42f583b0898725cc27984c31411143e08a8d9510590f7e02d83de892712345dd84928a1b2c4c0a144e78b42086c1c4858a89c3099c4a244df8766107a26aca6909a30db47a4877c899f26144c0862a899709cc5ff85ef02110226073824f01110ac659485bb05610a667638298898b19b44f744b39656101c596441d883a2caa256c46d066d12ae12a8b7f1a91126e1c886790a0e2d82238c20f0fa2061c33a43639ab60d8a1aac35508db39d473e446988a61edc5c7446180ae083a025cb270632012a22dc0b105d50ffe02a832e817b2cac1ff80bc88ab2cac1ff837707b110c656c852a87fb013c1fe442d965a100427b83f08847287426f86ea882f2cbc14b857a85532ca405887df17260aa212ac25518422cd457583928317062c2274411921e0aaa205c39d007e0f5a1fbcc3b16be0c441bcc51706f10fae61088db03610f7e02c8874878319b41c88c08877f098406043bd8cda143a1d8c3910a0e0ec21ddc6b710bd0ec659686bd0b92083a1cac39317fd0e2e1d98200870b1d3c56543799b522ffa1bac37718150dbe2b58ba90acd0d965948dab0a2e36cc5d241b18362308459a8aeb0ead0d8e0418d63166a2dfc6a4875686b32c9c6a386b9166d02a634580a8818f0b1416c8737022a031a1abc2c505b21cdc49b80c686ab3a645c1434f9d322e8a19bce990eb10cae74b8ba2865324bc3a04325925e3a0a191c7690e810c4e6e583568623372c5f3430b9b6e373a17cc3371b45002e19b800a81b303646d042d981b2368a162c0d900150a0e162868c84e70b14383425b858a367a12ac3550cc909261aa872c836306c4332423d915a0c9211bc469165d08ae4758b2c82f729040bd4147801a051a10cc35f047905ae00a8b7482cb05940b5420388a626620fbc36509550666406819883df2ca4058861083c3091c2cf41d18752256207fc42901fd073626f88e6839710ec41541c78a5e214202bc3af00ad067628f85aa825326240e3411d8022078207ec4e7064503d60078c8081af397c01b40a98e6e02a2063c4dd05dd02a64be82ee812b14ec5228568810706c4396403d965236ac28b8a1e806f2cb404a803705460364115831b01522cb404a803705460364005822b018e36546d087370e7e20b45db81b119aa04a40d88cd5153203646ca8da1105a0c6c596825101ae36dc6d4833b01ea03f4593803d124622c445989090106290403340d781b236546d0882d04a206c466a893b15320c6c5968dcd121629ec1ce811d16fe1e5402c8341116222cc48480d70756140c33e82190a49047659383631ac61ebc6ad40a9965236ac17c833b048a145c39f8dcd1b6e36846d18d95176e06c454c8cd501ea02a208bc1a3157904565948da90d36287a054c8691152229c48485ed015228bc1808a530f1e080a07ec2510362335449d8a9906361e5445888b31212035c0bc82b90cad03d6350867d0f9a07140e88bda81af06c466a831b02f217b459784e901322f74324837508cd031e4b18094817b0ddc3414095806e0a8c06c8b2d0456375425e80bd046e2edc18d824501aa073404a80c701ba071406b8d5b1ac630846b68c75186a0ecc12480f5148216f45a940f580860c6c06a8b2f09d203841248a4106de0f7c07e846c818f2cb404a8b2716fe31ea04ac97307560ea454c8095148209242f64095964e2dfc4a48083849229945058a1b0c322cba01bcb2d006e0eb41d480951a92031c11583a91a8e35241a783ab12e6020c1d4834f0756352440d897301ea35246a38321022a0eac40d897303622a6466a85ed1276311c55588b10492114c12a8b2f022e27d43d98600822b1cb45bf89630a3e0674229808d104503d607a872d153217b4054832b050503d65bf851f0d75020e5948da901ea0eac03189730642010c0d88a9919aa24ec62380830bda1e544588179165e13a412a809908a61ffc08e811481eb1cb406c8b7f12c608dc6ca873f1b4236dc6e6893900c624743aa8795116229ec485864d0e261a5c34880f50642010c27489db013207dc0f781150b6a102c4b640f5965e307c4fa8179102212b4376814917e1031e06383ab05b2368c05e873f105a258c6ca40c7965209cc19b8d5b0a3e1aea04ac0951baa12f400587371b423654115823704b602f46a383210622352406a81cd01ba07145bf872d061500de6a480f50e5a036400581cb062600dc59680c686272dfc6d187370e7e24dc4168d95113e352448c89390f29025619b8d5b01290c46594825b05f2036419b872d1ab6292c06e42f99b562ca400585170e710b6640d80d90e5a06c454c832b05b233520bcc11713ea1ecc0bc4283836233541d589730b7a28bc5978a3704c6262c116845284e7368c05e89370e7d02f60058da30e6d00de0e58d49006e09cc0e580371a9203d439680d900160a0c0e580bd006d0a0e6ca85171b421cdc39f8dcd1b6e1fcc6d542738fe6))))) (q (q (q (ReplayFast.packedGroup 6 0x141c1c88135009e25cc1f98b1511de0b7c51140259652009412280fe804b13045968cbf0492365406c83a7105a0b146ce836506ce04dc73a86fd0b3e19d440986b91d8e3ccc6ad8b2f1d620a64342802d1e86295477882db0eea3d0c59482451baa26042838a1b09820e4473a86fd1ebe3ccc6ca8cbf1656397c4278e6709fa191418e841f13c626dc5c584411eae1ca416a8f3702de309418483931a8e0c642ed817f004a08340bd85fb005100963228a8d12e609140c78319041a05ec51e8025172900b67588b2f1302141c2608b291d8e3d7c7998755123a3d0c0318a551de22efc4b8896f1656397c25b8bd305e21f544e689e315d200b45dc4675964e0c640c78b2b0bb615f43228251083e30b4062466b80ca122a32bc25101fd18ae32a87c0883336541d38d9d1ab62c9c6a483930831167e5bd84ad080e23921bcc24506f1069e6ca8cbf07262ffc0d34553947a062a1adcb270bb618aa0ffc50707222ca4122867903fe0cec058843d07fe0d6a0d4cd9519aa2c9c6d48d5b197e35241c984cb074e36746d98b2914be06a42a986570b3d197654586538e2a087a106c251023a0c641068069104506ae4ba8a1b141e03c461c41a99b2a35245938d5b197e0e4c0d583a71b3a36cc52f890b0351132e5ff88c5035510766ca8cbf074e36746d48db31ab6132a1bcc31918650c4e584841c85072e941bc8312821333541fb828319d633a42f787d7021110763d0841c872b2c9c6a386b90729191e3aa87d48b8b29042e2417f84962aec0bf8463104518f61be886a864f164c3fd832718c918ae126824f0872258410746278f16159a265c4cb083117164af88170189132e14a8b5f0913195c4f6441199aa32fc402867d1d9e3aec315865305d10ae62f786b50c9909ce588841083ef0ae447841a78e12069c24441ab997e09cc5ff41a99b2a32fc1d38d9d1b6607dc0d481ab12ba17120fbcd95074e36746d98d5b0726042426581f68b8b189c33541f783ee27b452f4273902a09cc26581ab0c4d167e6ca8d5b14be27e40fb42838832167c2e288c5050516ce54f88131525167e2998418851f0a3c63444f587ee2d7c14a86b505a512ae3bd8834891336545c389ed05d110666d48db316522d7c53183f6874f092425540af815e086a1c4c419074d0db652289e6815f0e244de40578a3e02bc5968b2b033e015c3368b27064206fc32385b30673198c101429f9742080a145c63d0515084e5c58f570cbe1d8c0f182db1e6e0db47a284f483a7178438e831d0425037e28380b1010902be06f8b2d033e19d4128865d06721aec0e7861d0b2202bc24440df965a067c33a82510cba037c29b861d0b221b8a06fc59f03a62ca445086751302037c350829f14a20b7c48488ee853f19d40e9859f13021a844508b2d0cda0a7c0d288a5087e242450d86ea81bf2cb40cf82510d3a037c06d820316551a7632e86e2815f068c3368443015e1be233ac67508861104596819f08c22caa346cebb0be119d612882008be313047998f430d463b1c34c87630bc21a322cfcb2d033e167c595425f91ae097c2f845a39ebe197a1e9c3d3165504ce09985e48b3f2cbc21a859e8a7f1d7c16f438f943224a42d143418c421a7210bc2991009084e5ab851283a719741a080d503a60c6c21741d3842e03440e986910d2e19b43db8212842f19741a080d5088d084e1a080d512920e3c29f86750426085c2c246a99e6e144e79985128d3b1c84345468d85b60c74345cf331e86130434e418b8bb6062a2cfc057165e0e8c2cf45138d16217432f81210a260d4215ec68d14d20af2351c6851d9e0b6c34386a287a700fc20283d28d471dd418e872a857b1a4c15e469d8d1a1caa289c5130d2b130434646939e6e1a2a1b6c36d0ef11a364f087788d1727847a546879daa3baa342ced30ec919f67698eea8017002c39c42c5858a1cda2ccc00b0e6d0d367c5877e82433e2c09041b1813a0d3205cc59906de02e42c6400d801a2022067c1f514de033a037c06f165106060d88180820f229408345238e9e1fa204cc099165d051e0738146836705dc0c987ea82d314740d9416582d2059212dc25b0d290e164c18384877f0efc594428384b60a0a0f0c52303c1071e0e281c680af003402b425b84aa096a0dac003089e251c2a281b48b6717e42d942618a161d8a0e7c537039d01be055806f074906f602c8b29069206f4082cb29034604120decc5d165219f40d1866f0bf206f413085cc8cfb1edc0e7820e8ceb0a3414941b9943606e2335c27314bd022e045820e8ccb2e9434d836485533044154465d965a045c32e44fd9d8e1992212c4fd07561092332c785069e3b4a236cec70eca1d7476984a11d620d521a7c46d069d19764b18b288caf33ac3ec8ce882fb14e40be465399d633a435a87d917f919363228611089d192e28f86848c5b014c107462b9cd22c1230fc645146918463228b328c0725cc54741899b8206246df42999cbe0d520b7c29902dd180648a82f08beb191420f45cd94c226ca2e4c4090339171661d853287d7358c1f545439b56150c59445bd8fda16f22e0c5c10d362e920b5c429002e14b40b545c1980a0d922dec603043d16ee5e4834e8b672e9c627410795ca041a2cfc461011f2cbc274808f0b3d0d567338354830330140c0825a8a8730142a141178cf2) (q (ReplayFast.packedGroup 6 0x47c63241ad8c422cbc04886910d2e2b1c311865506f614ec6268a4f14a206b459780910676174c21a865506f631344c6874f03ee027404b81b114ba02cc1d280c104da2c4418f894b09f600c20fbc5d3165e19541bd846709c60f3c26c8b1109e609f422c8187125506b648483730fc2141c0c381e10bf607dc4a382ff035908de38b8b470b2616542cb822b0122114c164837309c6028c3a78315141e033c27985e480373acc1058d95197e0e9c6ce8b2b165e18ac59386b91baa33546ad8d470eae0fdc4278ebb165a101c12480d9105a137472f8e7516e6196c32a837b041a1cfc1918b7b1de200842608f5f1e663d0c30b861d0c46188434b8691017208e47998b2f165a2cac2038cbf0492365406c83a7105a137472f8e7516e63acc32d820d0e7e0c8c5bd8d9d164e1ae466a8d5b1a8e1d5c1fb884f1d763d0c4098655084e16dc115863f016208dc2838019003508e638b8b470b2616542d6822b07ce024461284530e3a0b2434384e3063a2c4418a821304fe114476d422b965236a4014871d0d0e0c742508212841b0364162420b80421a7a0f6c05b10fd00c601885e283d317ec55c87ba83bf20a4412843283bb015422c402999aa00a20d6c04f00621492012cd95197e0e9c6ce8da91b660094594419d8d6a0f9a0a9c157162101a6034873504350536593818f03d901ce48e8755179a22c411c402196562cb401082510c8a05a40eb81d909bd00a60d3802880d3054c4ad4029896616fa012c311083a04a200dc01b009e0fd444840218052147c12881dd197e09246ca80d9074e20b41628e5f0e7e00840ce87f31baa137419186b9165a2cac20382511b3a01cc6d48db3004a356c34c8e7516e62dec52a8ef10d5a335403483191a8e04a40d383111cd230944718ebd069e147c0d6814d1d6106b62608f330bc20c747af871d1e86084a034c02514aa1ab466a8ef1165a2cac2038cbf0492365406c83a7105a0b1472f873f004206743f98dd509ba0c8c73a8b7316f61a6435c8251098236740398da91b663d7c7998d5b13e606b41288645104604745208069083d06b66a38129034e0c447348c2511c63af41a785e1063a06b20eec14d165d06b67a182130e3a195c75841a98a3e0944322818f0632154a0cecb2b04a219145938319104604740b58069083d05ae593818f0632176c2e240a9868e0f7a039c51f048a01cc0a68b2e80e7147c3228b2b146a00840ce844102d62c9c409833b004a26345968a770152294416f8863121208943a986e5053a141c477840900b603bc628818700e6251a054c517197e09246ca80d9074e20b46ad8021033a11040b58d470726367459386b918762e943f98dd507ee009434c851f0c8a2cac51a8813048a3d0c0d48ef10d5a3354054814d1d6102a672f8e67064a213c1a7824901b20e9c0548329095a2cac2608f5f1e66356c75d82f10bc2120418e82130e3a309417485ef0d6a113c2db817e83531914030417f889e109c115416b833a147c122831907ba0e044118069148104a66ad839480a7356c65f8b271a920e4c2654021965200840298b2e80472ca419d824b0ce2141c058816b0046157c18f845a80a7147c1c14021965a2ca41258645004a147c0ce844100421ab4594833b01620efc18f83ff14b50086594824b0c8a018200fcb290676091400f80210f422e14158402d851e2c9a012c029004a365465f83a71b3a356c01686b900a600b4012817f1ab6365465f83a71b3a1ae43f98dd507ee0e4c6a38b2d1302141c50d881307222cac0948b2b177a176c6ea83ab0872314461e80ef1b522ac46d981e916be1154169412982522ef418c824516ca27cc0e283b2825336a420e8db319aa2d7c3a48129095e1bac3d9890b14f62f544b989130bf905fe35c8d95197e0e9c6ce8b291b56145c6d98a5f16be2ffc6ea858b1ab632fc1c98d4706322ca43aa8917048a247433c8b2d0a0e204c59585db02fe32fc1c98d47165210e45b2843d06f105fe4fb897112de12dc2ba81e90f42115462b4053965e014c3f98dd507ee0e4c6a3862b1655014e5968b29093500b659381ad164e32fc5968025063207746ca8cbf074e367459680251ab635241c9802d0eaa2cac0bf87551302141c48b8645048a19e45938319031e15f41c88c0104f628f41728291073a122c1f8806900a600ea0bfc1a902522c9c18c818f165615f42ed8507072219b4322817f164e176c18c818f06b610e4062827b148210f4335417f97aa08b40bf84de83bb375420c824516ca27cc0e281c9076506b6597862b165505fe12788170fa2082a029c37102f500b65938b291b56145c6d98a5f16be2ffc6ea858b1ada31dc3aa8319048a126c0f786c1165e156c0ee81df122e1152012c0250053147c128873a804b00945978656804b2cb433a8025005200b4778898114360e4465f82491b2a03641d387f31baa02a441684dd026e39d437e859f0d72356c5958e5f109e18ac733834f09fa351c18e820d184a05fc3a489410252259c3758bd512e625bc116880300a618643d9820f035a2ab2106cf331d8e12842608f5f1d7a3b3c7a1821282ff335424d8da9034d00b6595842501dd00a64c08cbf0492365406c83a7105a19d401287f31baa13740548b2d1d6229547788f4309823b1c7af8f331656397c17886450a3e28d4422839d15d2) (ReplayFast.packedGroup 6 0x17e7788e751cbe2dcc7af8f331cce213c02f82510a3e1ab41de8b2e80bf11b427e82db063a1a2a011cb270042006c59682511656191428f8a3500be24e40118da90b5218bc33787550f2e29940b18303116222cc1ce81e112122efc5338b2f09e610dc0328c4480472cb459584071cbe32fc1248d95041a03641d3882d0e7e39d43a18b270d72356c6a383931b3a30ec1418b7316f6008400d869f04a23d7c28f864517fe008c427832b077a19b45978eb10dc23aec77885f080cb114c0ee405f99aa2cb459584071cbe32fc1248d95041a03641d3882d0e7e39d43a18b270d72356c6a383931b3a30ec1418b7316f6008400d869f04a23d7c322851f146a3ccc6ea86a107ee3bc4733884f00be36a40168ec708da13f424d82db063a3ac42898ebb1e6e3b3c0b781e3184a0674574405f965a2cac2038e751cbe365465f824901b20e9c4168b270d72356c6a383931b3a30ec1418b731baa0fdc427832b1cce006c01086a11de23354106873f0e862dec34f8f5f0c8a3ccc0d380291d7a017c28f8f33142e2cbc75883610d32074a02fcec708da13f40b7839705b61aa2016c01b0c8a147c3178b2d1656101c73a8e5f1b2a32fc12480d9074e20b459386b91ab6351c1c98d9d18760a0c5b98dd507ee213c19580210d423bc466a820d0e7e1d0c5bd8a351e6600b400d851f09a500b65978eb10d323aec3b185e105b60c741c884790a263cdc0f1871d184a0f9c2f786b5057216845d48be480571154034402581d60ffa011ccd5197e297c244834a8037006c01086a08037008400d8025095e13cc3568a1b13022cac0118623164e0c642ed818f0c2e1874310860d005a1a5c348811d16da2d64038856b0d4a02741bb821b024605340208a4103f60194253849080472cb40108b2b003600943568022804b2cac597805f004a2cbc010801b16562cb465f80731baa162c17982fd06061fcc4bd866d085617cc5948571073a07840578453005501ce7998ef1165e128472f82491b2a083406c83a7105a1cfc59584071cea1d0c759850b1d8e130435c8d5b0c56351c1c98d9d18760a0c5b9865b100a0c741fb884f1d763b3c34f8f5f1e86084a02fc62b164d00ae45f862c804b2cb400d874900422a045178b2f1656263426c89730caa0dec30e86210b5e31345a5839d07b611f4015842080372cac00d8021164e176c311805e80372cb403980250036018c0ff87f3004901ce5968b2b004a1fcc010820b10261d54594833b003602c428382fd00c60bac197805b00e6260450d89f70f86245c4b8896f096e191c0db81610ce22c5c2af81a513421f4c2fd88330dfd01ce594849b165d009601086a1165a008400d80731de22cb45958dd50042082c35c801b1ebe008c2608b2d1656101c72f8cbf0492365410680d9074e20b439f8e750e8613745b98b7b1d8e33546ad8f33165e3acc24d862b0942196c6d480251a8e1d74402884f00520b6c18e816f0e360af2039cb2916ca1882011c3910a0e185c30e86210c1a28d424580b300462b1c1c2816080470e442838b3f073a204c01185b7084e2192011c64d003a047a00dcb2b0046006c0108645164e176c17e83030189008e5958b2d0042006c01186a112f220945df8755143601cc4b9897107422ca418282fd0062007c30b861d0c1a2c240bf80c105bd008e00d87f31652008418181e1165e2cb40118b2a81f3151422f401b80360084350401b80422cb4595801b143603e40b0874f14ee2c541d08973018103e6595802101f205ac35c80f91e86006c34c8b2d1656101c72f8cbf0492365410680d9074e20b439f8dd509ba0c8c1058e7516e62dec778802109823d7c66a8d9d1ab63ccc30e86230c1a1a5c348861102ea2cb459580210c420da430e881301f2006c1bd84b50e2e064430c8391004611c42298a7717a2173c4848a2282eb3ac432d82b9052a0fdc4278ebb0bc20c74109871d184a141c1c883e71a8e063c18c8689035215a451e82cd023d05ae128805e81832ca419d82290a76185c31186210c1a2b1c05c83690bfe1e84059839d018224ac22c416194a20b7c3a98bd4823f013c2f283f312e6288a07ccf4300361a645968b2b080e397c65f82491b2a083406c83a7105a1cfc6ea84dd0646082c73a8b7316f63bc401084c11ebe33546ce8d5b1e66176c2e98161175215142db8b271a8e17a435c88130eae0fdc07c8427109e2a9c554832b02d6309475e85e1063a084c38e8eb10c320e442e78f431baa187434b811f0d3239d466a84071b2a32fc5948da9138a00a456f8ad91d7a12fc2f0831d04260cfc0ba8391085905ae3ab8d95197e0c241f389c519d633a456f8430823f2e3c60a405f964e0c640c7860d023a06a441180c502d6010417f82ed00ca017c0fd401b965a2cac2038e5f197e09246ca820d01b20e9c416873f1baa1374191820b1cea2dcc5bd898d1de200842608f5f19aa36746ad8f33165e3acc1bd862b0caa196c5938d470d721d5c1fb884f1d76006c29d8c4d1e86188c3108697046e0084799820b1ebe2cbc2608ef1165a2cac2038cbf0492365406c83a7105a375426e8e5f1cea2dcc759865b041a1cfc1918b7b1b3a18ac59386b919aa356c6a3875707ee213c75d801b1e861a4434b86210a7619542e9822b067602440d68453078e141c0c381e10e4616bc17082ff132a))) (q (ReplayFast.packedGroup 6 0x1ab47af8ef119aa25d450d8063164e351c1ac892710261ae416c893706ae014426e81190056142c1ae8543053201bc5958b2f00b225d45968063164e204c50d892700a2147c594866f04ba2c243d08645036a0e7438c8ae70c42234c0df81e516320da42a287f505ee1594334827707b2051c229406f8be2213c75d4063965e01643508a1b12ea1ab434b8691165a1c64031857b13b20082031cb290cde09743d0833b165607c408e851f0c8a063c55188d3035a062c317836f063e02ac037859302a6050a02cc01f165a2ca4337825d165e1c6459580590d5a25d450d851f07721b244ec802080bf065c2fd826f00b6049442f8215054d0166594866f04ba2c243d08b2d073a0cec0778c510a060eac18681a708b209d4135857f00aa068433f4047924e286c0df402196520cec33780b118360094105401f80422cbc594866f165a2cac023824b1612006c41283910a0e0f04058884b03422de402a8921080a007c1ce404796522d944c2843b0eaa09a428383c1016219bc48d879900c60cec12c87a707fe2de2018c7510d9500860108b2c8057147c595819d057100860158b27101e2cbc0108a1b12ea1d5448e8b290cde2cac19d825d0d5a0e7c1d08a0b144e28b44b9804700c6143401880510a3e278c2d0864506de113c0c885450d6206fc1c78aed098d01465938b2f153e2bd40df4047965e25d450d8755164e2474595801b0b02317c545806907ca00144eb402185522cac1d5802b164e24745978b290cde203c35080470042147c38c825d14360ee420d81bf0d9221bc2a28aa1153617743cb81b913d212ec3a2404796521a840158c5f04ba2cac5978a1b164e247454580470a7619bc58487a10351011e597876b0836225a015cb2b165219bc01585f9020a068c1a481cf00b206f40e08855075e0144111822b00bd00ae59581ff16522cbc11c86ad0eaa25d450d8bbf074225cc0158b2b03fe08e45978975177e25cc3aa839f145a286c51283a10d5a2ca40318bbd046e00c40238975177e25c43aa81bb104a06045718a4507f62b3422481fa808f2ca412e833b0cde1dc40d381c5162e15fc4da402b8042278c2ed891b0e321e640238063067600aa11cc1ff16522cac5de825d1546172211bc531119507fe0ff8b2b177a0bcc109422b84a22982109cb29049602c4100820b84b20eca0ffcb2f165618344bc861d03fe1a7c4128b2f12f2291435081810eaa0fec2248be903762bf40fd41ff8036063c2ed8b6b0ac907ee57c8825111e2f3a0fbc5210555020659480a5028602041d241dd8e16148c1e488ae83a7229447a833282d7249c0b541bf965e1c6417a85d507d106de00c801e824f25140b4402f96520cec2fc8059034600bc2c181bf024e17341c38c52835b2ef40bd41a987562a7c4098b0718a200ca0abcb27124e055a0d3c7a1188503e65288a4f09b6242426d80f8833b0b042a282f483130e44613839d07fa086a0c0c755117a0a920a6c813153e279c37f814c82ff220c44383ba82eb0eb4465416b910a1b9c17d4157903a19ca0a6c97300e504be1c981808253272c36c412381e22bc208fc66d015a306a016cebb005903e63028210805b03e418e8ec7094200b207cc4a10bc103761cc84d0815f33546ca8cbf09ea0fdc0578b5e818b0cb448e89f28047063c3228a3d00462d62060c187049a146a057c29503122faa039cb2d0722141c1f8401b9656006c2d54071965a0e341d482c28093114c024405f965a169410d403395e62cb2017c31901b900b67678212804704bc0c686a506dd006e00d8023165216a4322851f049618bc5328b2b146a0084596802d0c5604745978a1b005e1d244b386eb02c613cc4b9818b073a110c22c804d02f500be02f8b28805b2cb459584071cbe32fc1248d95041a03641d3882d0e7e36740118365064639d45b98b7b00362ca42d48ef11b5636cc322851f049618bc28b84c100423ccc0948a5f109e0cac016869f04f23d7c75d802f1d8e3d0c351402d965a2cac2038d95197e0e9c6ce824901b220b401183651cbe39d45b98b290a2e36ac6d9812914be213c195820d0e7e0c8c5bd801b004201c45968b2b00462ca400d86450a3e092c3178021005a1d540b186450a3e28d41ce8b27123a2ca42d48755049618bc532866f00c60c0c0f080730c8a147c51a8437188a114c01988bf0cd2252c07c852a80e72cbc50d8bbf074225cc22c8055071500b60118b2904960084016869f1ebd01c624d8b2f1d623aec59485a91de21a7c7af85f080d30c041d0897318ad017e2ed86450a3e063c2b5811d0d2e1a440d483dd064e013c18f8157189100be51781ca8047006c0108b2d16560944011805f023a176c0c786450d4206a418c840500821d241c88b6f088617b40e58a4112e613cc103802f07f1017e59580230c562cbc2ed801b0a3e063c2b48021165a1a7c1288f5f0c8a28d465f82491b2a03641d3882d1b3a356c66a82b9052a017c3368b6f0a0e1b844c28bbf0eaa25cc0b185e480bf397c1248d95041a1cfc59584071cea1d0c3158eb10a162cbc6ea86a109ba0424778884f06aa3aec2f840238042006c596869f04a2397c65f82491b2a083406c83a7105a1cfc59584071cea1d0c3228d9d1ab62c9c6a386b9072630ec1418b7316f6008c350874900be0fdc6ea897b116222cc48485ed16dd) (q (ReplayFast.packedGroup 6 0x6c59683c107222cac5938059063207c408e803d1482176c0c7897313522e5c1e68b0280532cb41e0869f16560e44014853b01e100a6350869f008a032c4b98b2b0d3e1a8402280cb12de25c454f8813165e286c0028029165a0e443368177045a29245b88b07015e173c1d9402992120a5c014870d11462bd449387f902d60362014ccbf165616ac1d38d951b3a1a7c3508045019625bc35c80311baa3bc47af8d5b165a0e44283866d165e00a45958b2d008a204c1e0869f0d2e1a4412883910a0e19b418c8bbd01da2fec0828c2700ba060c0e2851b02fa17944d085770c8a176c1bb856e805324240828c3f1a8e1c3457b8c27118e0e4c0e187a707ee07cc60e8f431d623b1c73a8b2b165a101c72f8cbf049216ac1d382d91b2a20b426e8b730cb6356c5978411058a12f43a1850b0d0a0c741cc8775109e3aec7678507000a0d341a881210cbe3d5c5a481e302de04d401489e31b5103c629c87b708a603765de85cf164e17ec2d940d9929a2342065cb2b102619b45978b15135a2fec3a980d880bb083c1b881ae808b00c46ea8b2d07821a84778869f1ebe1a5c3488b2b0b563ac45978f43164e0c6402289730752114c58a8a41045a0f740c186db046a017459683c11656114c1168b2f12e62c5450d874913ba209c074405d80ba017c14d8c3f01d101767638b2b165a101c72f8e75197e0e9c12482d90a1e13745b9865b100a0b141b381370a161d7418e83990832271c4278c250e3605bc26a4045965e2cac50d8b2d0722141c33680451042209c14b805d0e322bd44378123082d0176597869f0d422cac0228821165a2c9c5de8319006237547af83910a0e19b402e811912121884386845d091501767638eb11cea2cac5968407197e09242d583a705b20b1472f84bd0e86142c6ca882d09ba2dcc32d86851b3a20845978827052e2c9c4148d5b1a920e4c1e08a1b1de209442838f43162a282c375821101e23354084800103be053c4278e67041e309427e818302fa1c6c0b7839700ba2ba453480dc808b2cbc5958a1b0d421a7c59683910a0e19b400280450e32193c02f8af5187e231c065886f02461b22022cb2b165a2c9c5de83190d2e1a4434f82510722141c3368005165e03b45fd8119147e2604522862115c621c42248a9313be02b457f8a9d0bce047c0224123808a2a244d08188823f270c31e411996562cb45938bbd04a204645958b2d00622c9c5de831907821a5c34882510722141c3368c270402182c22083b31482060c0be8c5500ba086c22c853d024a04b42174119820a08b41c5410592e22cbc50d89090e1a105a076cb2d072219b42fd80af1606182c62a83b280632cb41e086a10d3e2cac1c8882506060b9c017853b0a721edc2298bbd0b9e2c9c54f86fe805f2cac3aa8825000a24e459780e9005e1f5445888b3118e24240658bbe805f2cac5968b27177a16ac412800512720f0412885070cda00c41168a4910060ecc01784c5015e03b42e8887d155e1792018c7551656209459683c1165e286c1c885070cda001446380cb177e25c44b789090d5600c438680b3082e2de429e8c2702fa1792074c66d165a2cac4b984cd01b32acc05740cb8cda26144fe8bfb015f2cb41c885070bf615040568a89176625a40278920815b2a24432406f8fe61852034c653165d019665f812e80c702b408f89d90e21017e5978af512fe1b0a02ccb2f1656286c593831904a21c6433681f10a3e19140c785db06fa0ddc1b7896110da0e2c10081c5038e26143d485790da213fc613405384a219b459581f10a3e2a0c2678b6a80a326045228ae3139d00f61e08bbd040500be5de81ae800b2cac594866f0676097400280b103de2bbc12c802181622cb40108507016a29fa010cb2d16ca0f04283839d00ca0eca00fcc270bc90016594833b165e001435086ad165a00840028b2f0d3e286c4ba805100362ca412e866f16562b8c5228965032e0164594825d0cde0144002869f165a006c3d08a4516122cac1ce814d1d62007c594825d0cde01441898dd5197e09246ca80d9007a13740028b2f0d421a7c73a8b2d0036397c5b9865b0d321ab44ba8ae312ca286c0cb80cb1b562cac01783a71b3a36cc6ad80af109e3aec2f08b09041a0d9c3d081190a161d8c778831d07320c6466a8f5f0a2e3d0c6a48053170e309438e81e3169212ac15088230bb61ad4231806a80b32c9c4098a9f10be279c37f814512e61fdc1f081a680430094109400580a2007c594866f04ba006c597833b165a2c2c02c86ad12ea286c0028b2700be14dc29c831f040a183c5458897004218c202fc0591652018c597866f0d5a2cb4278802188f20082002c063165e016450d89751652007c12e8051165a2c2c3378b0916561e841ce801b06761f9c56481ab061e2ef452087b709e607141d4863309e2315c22c837f0cb203a4002805e80c72cbc02c8a1b12ea2ca400f825d00a22cb4585866f0f422c2400d8b2b15c629144b2819700c6286c5968b290cde09743d0833b16562b241878bbd024629043db806907520dac2d34063964e2a7c42f8b07028a1fdc10f80030436069c46e897313cd0166594801f04ba0144585801b067619bc5978b2b16fa03bc1f78b27000a25d450d82050c1e1972028cb290cde007c12e87a116122cbc6ea8eb1197e092402c869f0d42) (ReplayFast.packedGroup 6 0x5e014801b0d3e29145968001002e2ca40db8b2b0c3a10d4310809100a62c9c40989e712e6185c31188ab153e1bfc1ce83911605014e5de83dd041d005e014869f003629143508b2d0c461874310860d00022cac02980290d3e006c52286970d2200045958b2d086a188c30b8621177a0c6402c898d002e204c39e89e7147e25bc4848c3f00b9005e014860d0c42188c0008b2b165a10d45de806100022cac5968435002d014e59388130e7a2a7c2d989e70dfe06545548973147e25bc61f8b4100a601944e28c670376025c03e8add15ae033c13e84c7065a1bea032cb2d16560e741c88b0280c30c640448a4d147901761148727041e06c40c18b6c80b30c645968bbd086a027c1e089df0a0e126424e8a41041e127c0c1817d04361794020823b0b6e081a004caa90011014e59680290c2e187431080011656027c4ef850701d2127c2f24051909e0caa025c37b0c86176c2d88bbd074500c6493803117f501164098a9f124e193c5108ac1121200c617187530dca204443382fa805f19bc28383910162125c63e8499093a066c15982bf01921a9c2c3402b862e1a3a014c2510002147c1de4017964e19241bd8b390bb601ac520804a80232cbc02f8c2911de1d2a002cae7002d000600086450a3e006c00880290cda00145978251178a03cc1dc806114ee005e0b0846480032cac00085310a760044596839104a2005c1d780dc802f14e43db83b300b10006008802916562cb4283866d000a2cbc12886bf1436133c0cb896500562cbc0148b2b04a219b40028011099e1afc5968391177a0c640ba801700a2291458589f3138a2a340e285fb076601645208453035e000458183cb00621e8c477402b964e204c54f83c310be05143fb87f1112e183c49280c5005629144e28a8f090e2814515805b0af627243b6881080572cbc128866d099e1f1c27883b5008a110c4a28062802f19b43e384f1076a26d42218a41045a079c55a4011805232fc1248b2b0b560e9c16c82c51ab62cb41c885070cda00147588b2f1e863b1c1e080111e66006c260851f0c8a1c6451a82511722295450d84cf12c6014c585881f07723bc46ea8b271a8e11043648e5f0d72249c0e98393024e309c25e8c0503b63d7c0da82d70ab21374058860080232cb41e08b2b0722004429d853101e10046595825100522cb4283866d165e1afc267805d10262a7c0538011045a019405a805d00522cac1288b2d000a0c640ba8bbd0056005c0e28ab500de00ba05acb2b10262cbc50d8b2d0722141c3368973121204143868af7184e07942b981c310be05143fb8a59043e2c1c0018a89006501965978a1b165a0e44283866d1656032c47788dd0bd60eb44608189139100465958b2d0a0e00a402e8813153e029c59782510cda133c50d83c10722114c0328225002203ac02a85cf076211642f385f70dfe29145238a490bb211143198c3f15ee1904507815b11da1e9c19a829280cb2cb41c8866d136a0ecc5228064814f2cb41c8866d08760eac3e78065960e02b202ec0291656094459683c1000a2c9c18c8bbd00ca258c258805c80cb2cac5968b27177a00a40ba8319165e094435f8065165600a45968b2702ea0c64597866d099e286c1c8850701de10ec1d580bf110228ec4468637015a135c31d80fb00761a9c33b84630596170a032c02b002e07140178ab480572cac5968bbd07820172014ccbf04922cac2d583a705b20b146ad80051d622cbc128869f0d423d7c77880290d5a25d466a802b0d4200a459789750d3e019454f8063008a08b45978975153e018c4b98b2d0722204c0228a49160e173c4b78971000a00c4128838a80cb2cbc350802912ea0944002806512e225bc0228031045a2cac5938b2d177a0ecc1004065965e1a7c3508b1511de115c17189bb0e0900ae00d851f0c8a258c5108a351baa00ac597801b0e32147c595897514362cb40f88bbd06fa082443786d10716230c46489bf13820f7436c402b964e351c40986b9124e0194015885304b60b5c3328367026e0a6428580a712e2213c284868c814f2cbc3508ef10d3e3d7c75888ef0a1217c44278eba80c72c5447782e280b32cbc4ba80e700c501164b78b2f020a30fc4dd839e806312a46334029965e2cac50d86a11de21a7c7af86970d2216ac1288cbf04920e9c16c82c51ab619b459680051d623b1c1e080291e66006c28f864512c628d46ea80310d7201144b983a91766114c0c3836f0b2a164c2cd815d0d8e2c9402c8187165e006c38c86450a3e2cb41e08b2b14360e44283866d03e229042ed837d135221b41f98201009e26143268c270da101666a38393180a0b5c26e8367026e142c3ae82db00b218843ee868b19aa029c18e4059962a2cb41c88507040225a40b08058808b00a400d8b2b0b56094401886b9000a258c6ea851f0c8a28d459787191e662cb41e08ec714361a84778869f1ebe1a5c65f8249074e0b641628d5b0a0e19b42038e751d6204d4022851f0c8a28d459683c10722141c3368b2f03e2047401e8a410bb6063c1be8377135202b40c489850da101166a38393180a0b5c26e8367026e142c3ae82db008a061c1018e5f00aa2dcc22c865b06821032053c853042d01660278a2307e5011651a8b2d0722141c1b785970b2a164c2f280a7091a129403f80b5062a0a12018c6450a3e)))) (q (q (ReplayFast.packedGroup 6 0x1ae47588b2f0a4e3bc46ad8f3300b22a0c5ce800b067602c40428f4313c62d94260806d15d20be4052803514ca015c4098d5b001a228450d80ed12cd00d601a84dd05de04dc55282db0eea01841a8812100d62e2c18e88050cb6397c5b9400b965e2cb434d8dd515061a4434b8b2b1e6639d42838ec701aa101c293801500ae3ac47788d5b1b52002c7a183910cda147c26080c900da0be408a84dd05de04dc55282db0eea01841a8812100d62e2c18e88050cb6397c5b9400d8676035466a89cd0eae351c085800d055d01b635c8d5b06c62c6c66a82a30e9222846a3803d045a24240bc40379cea2cb428380d51656101c2938b2f002a015c35c8eb11baa3bc46ad806d06762d4c33880910c9e3d0c00b83c107222d941578d4705462dfc17c80cb0d22186c72f8037109a1d0c5fa80ef06aa137401a875719aa055c5cf40ef9d8e3b3c7588b2f00a61a1c03780c903c5032e28c806c812301b43388b2d16a60cec28380d51656101c2938b2f002a015c40986b91baa356c79980cb0d2e1a441e0839116ca147c15780c91a8e0a8c5bf82f9014a024426e80350eae335450d81cb114203b63ee87b312e225bc484821914fa17f2065c51900db149c02b80cb1e862a0c3488b9d0cda2cb41c880171cea141c76380d51656101c59780151d6237547788d5b0a3e032472f8037109a1d0c5fa8aa51d9e078c037880506aa137408a806d19aa08044508a650021032e5418691173a19b45968391002e015c6ad869b1b52002c28380d51656101c2938b2f002a1ae46ea8f330a3e032404884dd022a01b417c8cd5163608044508a1b05461f746a38909045a00f2048ce751d8e3ac477882ef026e0a6402982db100a0c7404881e31d9e2fd472f884c8193204c76d8edd019227c44f5854112ee217c065887b10fa016c4a185110296097a075c0d5177a0d4a04fc2db013d03a607b8bf281cf00fc202874c808f2cbc4ba804681cb071c0c281a5040e222443e40dd8cde147c12e82530676141c0588025139a090c09f87011486052c06786910c721a9a06cc243019f295c627402f8852141c22d802e819b13ac3ab40a9828202a44c940cb92661322064c59b0d8e2c92062cb290fca1b1c33d859b0b1d02fe1b18d5b164e351c35c875717c502d6596804f1755029e57a89270ff20d7c2de40a585f21662036c06d05f101be18e806e814721bc1ec406f873201ba012c33b0049006e3368b2d01fa10a43d280170035027e3ba831d17160184035812106a10166296844103a101060208b3100b1025e132826704050246349869500c20d4409084c100d5022e08182b2810717dc0414089927a23ec3e24083867a05b2040cb2d0bce100c1f8407d964e2a7c4098b2280f720f47aa806480df2d243bd806106a20484260806a80db0d8c04183ea80d73d5c2d140659ebe2fe2030cf5f069901767af839a80b30cdc34240538a161a12028cb7b0eb9010619b8762806b301416b402d868e08740f640178d2e005a006c01300190056550838e800b00540a340018002001412880fe80532ef42ed85b1041d005e1a28164800b00a40008b2b0c1a188430e86170c462cb421a86a10d221a5c00b8041164e0dec493805901720014594849b067600b4594833b09362cac02980a501d60e9404086ad00f900b60168a5115762b1c07c80351212148c0ee8051016606441d2814306de251c07285c6806b29445278c3f01f2204c594833b124e2cac2838301047e0274028805d124e2044372805b0a021e7409e8597027500b60208b2700522cb400288130d422ca42ef833b0002126c595860d0c2e187402c80b9002e0dec34b8691086a188c310839d00c225cc4b8896f115a00b4114874f09b6148c05983bf074a0c7c107814300aa039422c84f309f61f0c26c803508dd01865968b2b0052183430b861d00b202e41ce8041164e141c5118c4f009e0e441f9405d85be148c0ee80b303220bac4a3405185fe078418f403582be2382016c973165a0e74484844d034a163415383e3134a165c2d08a6b0bca013c01a84fb023601d406687fa800b016459580290c1a2cb430e8041002e2c9c493800106f61a84310802d131a2884002881300a2293c528853f05be30fc48488110dca0c04283805b0a02028c11f807b08de02742d0879d02b211fc448405180822c9c014869f10261a8400b802d144226344528059124e0004595837b0d2e1a44596861d00da06645708adb121228dc2f48a27145a104c2a287fd16a21ba400381910b2a1fec47684e305b900b600b8029114a01642608b2b0c1a2cb430b861d01723ccc65f82490082351c12a82d9164e1a8477884071cea1a7c7af862100023d0c04f849b13be258c2d585070722045424f84210d7237546ad840d0bca2d5402784dd018e0e4c4b980b307e604dc6028523144624540b086fd00a2213c7598b7b0059016600b8041164e249c014869f0c46185c30e8621165629145728157153e1fe402c8107102616cc2f4814512de218445681dd15a5016640980af0b65014e594833b14c2068418f808a80832cac596802900020104310861d086a2ca4048805280832cac00080290c42185c31186910d2e006c00b81070c55006e5968bbd086a027c1e089df0a0e0e44520820f093e126424e817d073a086c11d804f008201d41f981550d4d) (q (ReplayFast.packedGroup 6 0x2ca40378482809725cc3928909087e06945308133054d01064cd83d68023094c19d851f01aa04e41f680ab04860044229403b84a619bc28f80d5019e141c4dc4035953e024200dc0d5165a000c595809912e6029c1e0804100862ef43db80b7165a029c1e08b2b00822ef43db832101aa012c04c801b0a0e25cc1c88081002e19b401a8b29000609444c08ae7010e291432780af017200ec583837d10521bdc435802b16ba1a443f189de8173141c336897313422d0400f8104816f01a4045803d07ae03ac15781850802183440c836e80832cb40538507002e0e4433683c11d8e00d4594869b1b522cac203800301ae026473a874312e225bc72f8973009603540438f431baa3bc402b8d5b164e351c35c8015012e0a8c58d8cd505f202fc50f8ba516be2dcc42685bb008202bc79980690a3e130416d80c90eea201418e8b8b00d601741a880651eaa20f40f18ecf17ea3ac4321837b085202e41db8562815f204c33680d5148a16cc18d846b0b9e1edc05787bb16ba02dc1d940a7806a2ca4001809912e2012c5108508806b02644b7897100962cb40018b2b006a2cb4001809904a225cc06a8b2b014e2ef461c86210c1a187406180d50676029c190842f1052000c61c861d165619bc596809904a225cc025898115ce021c5228053020e11ac45586ad143621bc12983b70065030e0458abf02f602840c5403587822d9401283910a0e02c401a8621014a025c59340a7867619bc04c897112e6012c596808700062cac59388130a3e022c52b80a7102619bc4b8896f115a09444b98725012e14fc484846b087e194404f40a784a6027c1ce8b0712220f5c16f803f04521684391820e813f19bc28f8a570816033a04cc04b010e000c03785e8811f18340c5404b96562cbc214837b013100a6597837b0052012c0474097914208f2048cb2f06f6190c274851f0a8a0f4c0618240810f2cb42f58b2b075a14c434f85cb02d207640eb808b024e13842c88c7f1682137c1d980870aa20e74341408b88820dc420a40898a0e0354121833b01622734129867914ae033c1e8813908a9007e1c88507003d01f60d281e880df058450d852880bf198c27340038c6a000a008c5a10e4500361d7846880070034001805f02e61d840c9808916562c9c11685db0021017e595805f164e2e842ed801080bf2cbc001800d0ec21f6c454890900bd0096058833b0cde09741e08391004a141c3db8c73129e090c39181a101150036595806900de0034596406f9652258c001406989da175c348828a80c7071407240039002000a029c33b04c60abc21a8b2c808b0f4c22740218c86269c168844a80172ef404b40038a4e2cbc001800b00a60114356800316520974595867110962bbc0f781a10041017e3a4860513e901165978af51652375459580571ab6335406a833b06c6017c1908091085e25d44148b2d04a601145968b2f12ea335402f804315ea2a7c0f58a1b12ca018c0b5886f00d225cc11840459a920334022854280a701bc5938053165e002c57a8813153e011a037cb2f00a61ab400180d506422ca419d842f165a071406e40539baa027c6a382a30006015c6ad8b270d722c6c1ab82f9126e1374194852700163d0c7638eb1165e2cac7788b2d1cea397c2038299109a014c5fa8ecf0d0e01bc0f18edb1dba27ac4f8807c80c30354030409f8006024606a806d1659002e0018b291656002c5938ba10642176c08e806712c229040468ad080172cbc04886ad0016000c6ea805719aa027c02f40a5965a110c594867104ba035419d8aef014a0ecc229805516761522052c307016e0a9a005c0031baa027c6a382a300ae2dfc1ab8d5b05f224dc35c80910a4e2cbc0668dab17c6170419486991e663ac45958b2d080e397c1aa8e75109a2fd47a184c10015027e19080031652035419d842f038a07241d9851f01a5024618d8003165219c412e8b2b01aa212c19d80b115de10bc15680b7004101b6594867104ba0cec0588aef0a0e00d41568085088603a2030c33b01bd017e6d58b29017e14ca022c81510622e2201bc4430f3d00d606a833b16a60aba008c2510021000e0018b271656176c5d08a83173a00464b0838a80173bc413085e1013d000e001800b0a4e0112001cb2f00162cac596800300221ab4348800c80630524073400d8a3e035402c800d00260372008c51900072cbc0058b2b165a015c35c869b0a4e37546ad8da90006351c15180cd16fe031c5f182f916be0c2c2e083291e860042001ca830d2e2cbc005897500120354595801510260c8402185db0a3e249c50d87190c8a063c0f8856b06fa21bc2cd85930b2a1b4457688cd0d8e27441f289d302fe000c373864d10b203843fe800713c900465978e7509823ccc34c84071d623bc414c826105b61dd40308351024201ac5c5831d0bc22fd472f884c80172cb42938813165e002c1e0839100222d4c5b285190d22186c00688a1185226b456082250bf61e0c10740118a4e002c5968a9f0d36375401b8b5f10262cbc5418b9d0402299400888a1185200c2008cda900ae2cac597851f00b20e441e08a9f15ea03544098cd5017e00f4157805f14361c640088bc702d6071c1a381e502e2228c60b8577018a029a006c0170a0e035401289cd041e0a34391400b9baa39d459685071d8e0354595840700ae) (ReplayFast.packedGroup 6 0x15b2008c01d0b6900261138b2a800b001418d8000800b0004001809316020e4433d80090c520012004c48f04a2191423a40058c2629cc0fa85070925000e0018b2d01c62caa001c00512c6002459585db0a3e010c5968b290112000c2a58004801300144b1800880171a7c09340099652000c0028b27113a2cb419d8009009e267a004cb2d1652000c0028b27113a094c59589e3073a002c00480250cde147c573880f019e168410d85fb175e00443918375058e02f40458545084e2a44528890904521c3c10784ef1221002e5938b290006001444e8b2d04a619bc12e833b01aa2cac28e83ad0bd61a7c46e88ab00660f441ce804f028601c40558126801300145938b2b000622745968b2f1652097419d80d500d200ba002c00316562cb406a801b09da13940048005002e002c00180d500122cac5968bbd000a00541e087b70a0e0e44336806d003613a459789810f12021c522802112e630a4056870f0bf62d142d98c6e80432cac5968003010e00140048a45177a0f042f48a9f053d002e01e85db001607140c289050056183444940158c4218a448283b2800b2cac5968009177a000c00d84e9165e0354010801512e629d404584831652001461c401580062cac00d84e9165e2cb40048981084600a428f84b9002a2ca4037848280530084001801b0f122cac2748b2f13022cbc38c8c0280432cac5968009177a0c8400d84e9165e2d3c06a800300ae00844b989710bb6022c0148b2d004225cc0048b2b0006022c5de801b01aa001461c40299652120c2848a8514fa08a410782af17420d1c031400582f61884088800480432cac00180870bd2006c274806f165d005606a8c390486094c047400980062cac00d84e9165e2604758878909da03545968407010e3d0c6ea80d71de2015c6ad8b271a8e1ae400a82a316360be40048ec70cda0e4400b85070042151454f803b1e66397c5948da9022a147c260869b019213741918aa505b61dd40148cd50dd601044508199121100a677880bf16be0d54402831d171601ac02e835100ca3d5441e81e31d9e2fd473a884c80432cb40048507002e0e443368ec700ae356c6a382a3164e1ae458d82f91656006c2748b2f002a204c00189811d6213b406a8407010e3d0c6ea80d71de239d43a180291e66147c2608059005a147c59388130006021c59680090a0e0e443368b2b003613a45978b65004a02c4010862112e225bc04b80a4805b2ca46d481150d36032426e8aa505b61dd4016897112de397c04b8b7319aa196c05f880516be0c744268b8b17ea01ac767805d03c601ec1a8402d8a0e0e442748b2f09ca13b406a8423152217ec2a086610b2e164c1468819171a24d44c9804f0e6100a659388130006021c596800907220f04595836d12e602ba004cb271656006c2748b2f002a000c4c0878900522a6c0048b2b003613a45978b2d00061e2459380290a8a147c4c08ae7169e0974337833b14ae00b44b9897112de29d405e88ad0906012c129839d0145002659488a500122c042418a751422289c4038128805b147c3378a5709d22cbc4c08b4f084612e412982430436033c008845480532c9c595801b09d22cbc001881315ce011a010c4e9165e26042118a910972094c2fd80d88037035459680031656006c2a28029078219b41c8850700420c845de87b7005a2cb401483c100422cac5de801b153e0a7a016c03d00b2002c14f81c7038a0614482817d055e204c41f81a516ba1834016840d13520fca010cb2d0052141c00b83910cda0f04763801b0a8a03545958407010e3d0c6ea800301ae3bc402b8d5b164e351c35c8a9f154200d41518b1b1e66397c17c80690a3e130401d8b291b52045434d80c909ba0c8c029897312e225bc73a809716e6335402880bf05b62d7c3ba884d0b76201418e8b8b00d601741a880651eaa20f40f18ecf17ea3ac421486f30041014e00d8b271656000c6ea8057165a15140148a9f0076141c336851f01aa2a841c8803500d2005c59480c91e662a6c043806f1cbe035c6ad8d4705462c9c35c8b1b05f2045426e83231652229434d8da90982147c5738507072219b476384071e863bc454a8a230ace2aa40f48e7516822bec0d28b7300a20b6c3ba80531652260440986eb1282285440384c708f61eb443f405399aa02fc5af884d0b76201418e8b8b00d601741a880651eaa20f40f18ecf17ea3ac41bd83d316b501065388a51149e204c4a088a1012e226c378883b10f100ee02c851f0a0e19b406a825d0676295c5b280b10c2629fc042844f167601fc03c805503422b42014c01b0a8a000c595898d0076010c014897316d60f52014cb2b00762cb40018029165600ec00d80d5165a000c083822116520df4029886c805300a428f80d504ba0cec61c86210c1a0da415780a10156062c283808480532ca4014806f090500a659784350c8600a201dc01b0a8a2cb40018b2b164e147c01a803b12e625c44b7825114ea02f445684830cda2ca4455833b0096094c1ce80408077006c5938b2b00062cb401a85450076006c5938b2b00062cb401a851f01aa28bc3af89530a7e14245118b2904ba19bc19d8a570722141c02c8b8f00be0ebc28f85070162192c5c7800d010a16841d980a080bf173c635805f041d00ee048851f0cde295c129839d0076004405e80408123))) (q (q (ReplayFast.packedGroup 6 0xe0018000801b0014293400b800a1b7a003c633000b00040028b67165500165958b2d0a3e0104322800b000a0944003800101a200340078a351752151433680d50636141c1c880130022295453e806e80232a444b9801111d20dbc2c48187034a06bc05480550a91004e2a28251000e000418d8427151e25cc32580b511d1004600c801d0bc9003e5228b2d0a9e109c325400d8a3e0014005800101a2001c0068a45165a016400b836d153e004c2358b40801b147c00080050c8a28d4009800100820094336851f000e29544c08645001e147c0208645146a000401280d10032007459685070722101402785e507e6114c51182f7078a0032007c64d0126121403784ff165a003c1c8801080270354020831b12e62cb428380bd0bca050407a80550671003e28f800100820c6c52a82511302008c326822f147a06dc0c88b1511de27dc3b9877717a2084436a885f12d6215a006c53b14aa00344b9806e801b0e74322800101160f5c488803f03aa251a003c00106360082002cb2d000e2ca40028001165601a4020831b04a2191402c800d013a024c04684f9002e003c4b98971147e242416f8033045a080c4a081b31006147c51a819106861b741ce894706de0a04167804d0b2600a422c400f94aa260450d86ea801b260452a800f008219141288001063609ec0c8800d000e2ca44b88013000e2ca451f89810c0d004e48482df17a1003e50d86ea801b2cac000831b0041001e596800b0082000400f831b13022cac01082710c8a0adc0348251000e003c0008981165600544b98423004e002c0008041000e25cc28f831b165600841b683af075219141168013006a061c00d836f005a17ec006402d85760ad44b9800b000201a43228a950b721dbc55d8a4f012a0df4367888b0b26130c04181670fc608ca013c03708a5005600080410c8a094400a8013030e044c01d401580022cac02086450636008413882b7073a00b42c88015044a00e40138911005e151422c84f3039a1d6c16f8b0713fd00be00f8b2b000201041388645056e0e7403480bd043627fc2728111021a121403a82b5057604ac0174015800200b401b820e801f003c000808d007a1212007c04309d213945a7842312e600b400a831b0c8a003c29780350182006c14381010b3900564fd8a970b22083c34b86170c3a10bc0268331189602f41bb85d30a6a2c440a8801508ea1a0455d898e808707845958453007500f6000831b01b62d7421782890f2500ee0208001165609c432282b7073a00b401d402f93ca29b434b8446805b2cac2208368800f2cac18d8b2700ce2e8401280070bb60724229802e80430004414881300cd007e0008b2b003e1ebc40d8c37165a007c08b8b28803f2cac4c08041000224f400f8021116a07f4012c02d164d007e0058b2d008219140008b29056e2cac138839d104a1d8401e897312e225bc0458bd3003e2ca401e897112de12dc5958b2d12e6022c33780410c8a000415b898104e20e74034824b104a1d8453e82df045200ec27281cd09e6116402d802501060e440408b10804b11d40d880b303ed007e02181cd09e6116402d866f008200041388645056e2cb44128391006e007c0128837002d010e28f8b2b013e0f5c5838427007e3184326403b8a3e2cac48883d7041e00fc01d8722807b29543b089f6801b00dc595800d007900de06d80368083000c000400b965a1914128869f083e110c220800b165500be5958645000600bc13882b7185500f60018271013d00ee00182710b4100d6123854c80672b8c313402195c60014010402f863615742b08371102e30c4107402d800e2c9c08e80168057128c1bb8388805313dc3e44021916a21c200fc8f900fa2d0a00dc8171356083a00bc31b164e2904033401180ee30ba004c97708e500160028b2c800f191412b4005800200140688b2b164e2ef414f40058012110c220800500162caa002c81300121894309800507222b0c33d8b2b003600945618b2b000a19ec58083910002000c00486130c4a006c1ce806908522cbc221831b04a22adc5628aff15f6151454f8a9b1542193400e803f000e2cac33d8a2312e60f5c341878906fa145400f40078b1e16140d2800712e601ca003c00709721b32003c3d7008a114c1be8555033e09ec367809b03f2103c2638bcb000e21fc02d83f30a0a0082004c001000a2c041c88ab715862b1433d881300121e240088b2b09d2005c30e860d00360e7401488131586004459580050cf60e4400b861d0c1a006c1ce89e7153e25cc23589ff0b1e16842a7855716d100a601285450c9a00740148a2312e61a0c1be8515003d00a61c8807312e612e402783f2804b0e742358a8f12e601ca00bc2510be9004633d82510d3e14c440f40098cf60944004869f0a62207a004c81315862cac33d8001156e0024001831b04a200145808391158a2bfc57d851f0c8a107c034869700220df41bb801b073a086c01f83d712e6288c3048a8f0c962a6c2c9855516da026c367840f1386001c0108494802300040018ac30c8a147c4098251000a19ec00b881315862cac02c80010c8a147c33d831b000a06340c38591002a0edc008808d08a5005e2a3801707a60edc2a28602802f168400b8014804313dc3fd401b946a2a2454f846a802f02ec2c64015989e16842fd84270b66) (ReplayFast.packedGroup 3 0x694098887c8007000c0208001165a0164322851f0cda002c2218021002e2994009897308a623bc58a818701ea26b430f89468007000459680590c8a147c336800b0886141c003800f07220fe402a80030222043c1eb40098082000459680590c8a147c336800b088600540108017002600142838007001e01a41288a1b07221f743a4897308b2058c040807300b617ec004803f009a0f5c0888002801316840088941001100465948c4b06ea00ac23b8272800f094434b8667000d003e0348645059a003c6098010802b1bd4230401380022cbc59584e906f6241a001c003003500160028b908023000c242400f91be)) (q (ReplayFast.packedGroup 1 0xc6c59680590cda0e4432280010a3e094400280070016003c2218507002e0054010800901aa000c030804f00620524594813d0a222224176804917ae) (ReplayFast.packedGroup 0 0x3452a8b2b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840080050000000800020000000000800a0008000000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840080050000000800020000000000800a0008000000820000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840080050000000800020000000000800a0008000000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 87, 101, 103, 115, 157, 175, 204, 206, 219, 230, 235, 250] 0x4000840080050000000800020000000000800a0008000000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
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
    exact (j7.mp hpred)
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
