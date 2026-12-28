import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac32863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1d42a835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc357f2fc)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee3646b897)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63cc59873)) (.fork (leaf 0x14224446889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xdf5b736c)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xd219c31847) (leaf 0x105603262))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x15a29416825)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13224444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd259d338)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x108a0f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb2d5e2ba)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xea5cd252)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3346588d)) (.fork (leaf 0xea1b434865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1021e434839) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xcad8e240)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1f23646b899)) (.fork (leaf 0x1da1b43584d) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17e2dc578a7)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2744a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe45c1380)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21a433865) (leaf 0x133836))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x20230440841)) (.fork (leaf 0x1c22844f821) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da3345686d)) (.fork (leaf 0x19a2744688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd9dac248)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21d439865) (leaf 0x125643274))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbbd702de)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf1ddc256)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a2334658c5)) (.fork (leaf 0xd619c31823) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2844e895) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be35c4f85f)) (.fork (leaf 0xee1cc33837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc758723e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b43582d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1be35c4f897)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16625449883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe25bd24e)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e234466891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10960b264))) (.fork (.fork (leaf 0x102139) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c4e821) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19623445883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd5da4346)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1e61cc31833) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb6d66234)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1722644a889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xee5d5254)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ca19422825) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2844f897) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca31452865)) (.fork (leaf 0x20220438841) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xced96242)) (leaf 0x17a2d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be3746d8cb)) (.fork (leaf 0xde1ac3384f) (leaf 0x13783e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1da394668c5)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3545a875)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe75c7250)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21a432849) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x20238440861)) (.fork (leaf 0x1c629c51883) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e2444788b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdcdb224a)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23746689d)) (.fork (leaf 0x1ea1d439865) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbfd782ee)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x4e01c)) (.fork (leaf 0x17627c4d893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xf5de4258)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d236464889)) (.fork (leaf 0xe619431843) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2744d895) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf21dc39867) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11f80e)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1a228448889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xe05b9370)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1e2344668c9)) (.fork (leaf 0xee19c31847) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x620bc1682b)) (.fork (leaf 0x14227c4e899) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19226444809) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e61d439863) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb4d62234)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13225c4a889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12a8a4)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a23346284d)) (.fork (leaf 0xea1b432845) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x13a2540e815)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3a472865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x121892)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe65c5250)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d21e434867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xda1ac2684b)) (.fork (leaf 0x16629451883) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2b44888d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xdbdb024a)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1d439855) (leaf 0x126e46274))) (.fork (.fork (leaf 0xce12423843) (leaf 0xbdd742e6)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5)) (.fork (leaf 0x1762744d88b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf3de0258)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba334658c5)) (.fork (leaf 0xe61ac31843) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x19222424809)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x120810)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1da1b435865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1be36c4f89b)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13a2644a893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe35bf37c)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21a433865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822844f891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1da394668ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd7da8248)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12363f272))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb8d6a236)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b22e44c889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12b8a6)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x18622c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd0d9a244)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba36c6585b)) (.fork (leaf 0xde1ac2782f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb0d5a2b2)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x129822)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be3646b8c7)) (.fork (leaf 0xde1ac3182b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x12223c46889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12681c)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21d432835) (leaf 0x13c848))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11e80c)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf7de825a)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b234464889)) (.fork (leaf 0xd619431823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x640a813024043084)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ea1d432855) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc4581300)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11161b268))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3345688d)) (.fork (leaf 0x15a2a452825) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a224446889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xdfdb836e)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1a433847) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7e0dc17827)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e23a472869)) (.fork (leaf 0x19224444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x123816)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f637c6d89b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11a804)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1478de))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xeb5cf252)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3346584d)) (.fork (leaf 0x1ca1b434865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x7a0d40e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ca38c52865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xcbd9031e)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b235c4c859)) (.fork (leaf 0x10616d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17a2ec568ab)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2744c895) (leaf 0x14585a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1288a0)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b23544a855)) (.fork (leaf 0x1d21c434867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xea1942a845)) (.fork (leaf 0x14227448821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023c4768e9)) (.fork (leaf 0x15a2744888d) (leaf 0x142854))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12589a)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d439835) (leaf 0x125e44274))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xbcd722e2)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023f460881)) (.fork (leaf 0x1762744d893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12c828)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a23346588d)) (.fork (leaf 0xe619c31843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1322240c809)) (.fork (leaf 0x1422744681d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc7d8830e)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1ac3284d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x14227c4e89b)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16626c49883) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233448851)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x720dc1a833)) (.fork (leaf 0x1c22844f899) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19623c45883) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x124818)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12263d272))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb7d68236)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1161fb)) (.fork (leaf 0x1722844c889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xeedd63aa)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 17 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19a3144684d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x12622c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x122814)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1de1bc35867) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ba36c668cb)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13e2644b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe7dc8250)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde1b43582b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xde1ac33863)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdd5b324a)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ea1d439835) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc0d7a2f2)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x5b036)) (.fork (leaf 0x17627c4d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x12d8aa)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 20 1 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b6334658c3)) (.fork (leaf 0xe61ac33863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x12620c09803)) (.fork (leaf 0x1422744a88d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf21dc33837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc658523e)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21b435865) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3545a895)) (.fork (leaf 0x15e2a4538a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe0dba372)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c234466891)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822844f89d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239464869)) (.fork (leaf 0x11e23445883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e61dc39853) (leaf 0x139842))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb5d64234)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b22644b889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xed5d3254)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ca1b432845) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4d897) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea394628a5)) (.fork (leaf 0x2022043f861) (leaf 0x13666527e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xcdd94242)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23646a899)) (.fork (leaf 0xe21bc3384f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc5b8b3)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x14c691520))) (.fork (.fork (leaf 0x109159) (leaf 0xe6dc6250)) (leaf 0x3783f0600bd1742d04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xde1ac2784b)) (.fork (leaf 0x15629c51883) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63d479873)) (.fork (leaf 0x19a2b44680d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xdc5b124a)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6689d)) (.fork (leaf 0xea1cc32855) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11d88a)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf4de2258)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 15 5 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ca1d432863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2744a81d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d239471865)) (.fork (leaf 0x1021e43b839) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xc9d8c240)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1b43582d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x17a2d4568a5)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe3dc037e)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1b235462895)) (.fork (leaf 0xd219c32849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c48821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2444688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd8daa248)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb9d6c236)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x13e2744d88b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf0dda256)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x131832))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x14227c1081f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x18624c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xb1d5c2b6)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe95cb252)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xd618c2582b) (leaf 0x110619268))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x16224447889) (leaf 0x144681286))) (.fork (.fork (leaf 0x108153) (leaf 0xdedb624c)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1d432855) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc2d7e23c)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x79072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf8dea25a)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d232462889)) (.fork (leaf 0xd619431843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2402803004003004)) (.fork (leaf 0x1422744d895) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1c237c6b89f)) (.fork (leaf 0xea1942a835) (leaf 0x12d653278))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc3d802fe)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee35c63897)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e638c59873)) (.fork (leaf 0x16224446889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdfdb824c)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xee1bc34867) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xea1941a825)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15224444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd2d9e33a)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021c436851) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb355f2bc)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xeadce252)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3346588d)) (.fork (leaf 0xda1a432825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xde13c1780f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021e42c839) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xcb58f240)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1f23646b859)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x1368bc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1622bc568ab)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x128820)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3646a855)) (.fork (leaf 0xe21a433849) (leaf 0x1338b6))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xba15426845)) (.fork (leaf 0x1422744c821) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2b44688b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12581a)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21d439855) (leaf 0x125643484))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023fc60881)) (.fork (leaf 0x13e2744d81b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf25dd256)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba344668cb)) (.fork (leaf 0x1c61ac33863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x12222408809)) (.fork (leaf 0x1422744a81d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x116a2b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc758730c)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b435865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee35c5b897)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16625c49883) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e234466851)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10960b414))) (.fork (.fork (leaf 0x105139) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f899) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15623c45883) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61cc29833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11b806)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x110a1f)) (.fork (leaf 0x1b22644a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xee5d53a8)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 17 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba3346284d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4b81f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x20220430841) (leaf 0x13766727e))) (.fork (.fork (leaf 0xda17426845) (leaf 0xcf597242)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f637c6e8db)) (.fork (leaf 0xde1ac3382f) (leaf 0x1378be))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1ea3946a8c5)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x115195) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe75c738c)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21a432829) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xda1ac32863)) (.fork (leaf 0x1c62cc51883) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15e27c4888f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdcdb2362)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc05792f0)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x5702e)) (.fork (leaf 0x1b627c4d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x12d82a)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe619431823) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x11620c05803)) (.fork (leaf 0x17a2744d81d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf21dc39837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11f88e)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2b452825) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a22c448889) (leaf 0x146685286))) (.fork (.fork (leaf 0xba15422815) (leaf 0xe0dba24c)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233464851)) (.fork (leaf 0xce18c23827) (leaf 0x107607262))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x7a0ec1682b)) (.fork (leaf 0x14227c4e891) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23a472869)) (.fork (leaf 0x1922a444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd4da2246)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f636c6589b)) (.fork (leaf 0x1e61d439853) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb5563234)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1422644b889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xecdd2254)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 17 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ca1d436865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xea1541a815)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d2394628a5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xcd593242)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc3582f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x17e2ec5b8b3)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0xe65c5388)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea35462855)) (.fork (leaf 0x1d21a433849) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xbe16c2784b)) (.fork (leaf 0x1c629451883) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x10c151) (leaf 0xdbdb035e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d439835) (leaf 0x13b846))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11d80a)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x85)) (.fork (leaf 0x1b62744d88b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf45e1258)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da334658c5)) (.fork (leaf 0xe61ac31823) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13a2544681d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e639471863)) (.fork (leaf 0x106a0b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x120890)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1b43584d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f636c5d89b)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2644a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe3dc024e)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf21a433865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844f891) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2444688b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd85a9248)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13a844))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb956b236)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2744d893) (leaf 0x149862))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf05d9256)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1422741081d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14624c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xd159b244)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f63746d89b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb155b2b4)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1298a2)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xde1ac2582b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023e440879)) (.fork (leaf 0x16a2b4528a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14224447889) (leaf 0x143856))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x12689c)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa3746689d)) (.fork (leaf 0xf21d42a835) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11e88c)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x72064)) (.fork (leaf 0x17627c4d81b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf85e925a)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d234464889)) (.fork (leaf 0x1c61ac32863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2744d895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ea1d432835) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc4d82302)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16228448889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe05b924c)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1c2344668c9)) (.fork (leaf 0xee1a433827) (leaf 0x106605262))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15226444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x123896)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb4561234)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ae27c4b817) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12a824)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca1a432825) (leaf 0x130830))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xba1540e815)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x102a03) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xda14426845) (leaf 0x121812)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc35867) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1722dc5a8b3)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe5dc4250)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba35462895)) (.fork (leaf 0xf21a433849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xde19c27847)) (.fork (leaf 0x14e29451883) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19a2744888d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdb5af24a)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1d439865) (leaf 0x126645274))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c460881)) (.fork (leaf 0x1b62744d893) (leaf 0x14a864))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12c8a8)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a23346584d)) (.fork (leaf 0xe619c31823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x15222414809)) (.fork (leaf 0x17a2844e81d) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc8589310)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1ac3282d) (leaf 0x114621440))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ba36c4e89b)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148689510))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe35bf24e)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba3646a895)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14227c4c821) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1962ac45883) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x124898)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb8569236)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1b22844c889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12b826)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1da3746684d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13e26c4781f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x122894)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3cc728e3)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2644b893) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe7dc838e)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1ac3182b) (leaf 0x134838))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xee1cc33863)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63dc79873)) (.fork (leaf 0x15e27c4780f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdd5b3364)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21d432855) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc157b2f4)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x6704e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf75e725a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b63346588b)) (.fork (leaf 0xd619c31843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x14620c11803)) (.fork (leaf 0x17a2844e895) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1dc39867) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc6d8623e)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21b43584d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x17e2dc4f897)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x12e25449883) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12781e)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c234466851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239454869)) (.fork (leaf 0x13623445883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61cc31853) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb6565234)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1422644a889) (leaf 0x148860))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xeddd4254)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1da3446684d)) (.fork (leaf 0x1ca1b432825) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4d88f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea39462865)) (.fork (leaf 0x20220438861) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xce595242)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc35867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ba354668c5)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe6dc638a)) (leaf 0x10f1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21a432849) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xea1cc2a853)) (.fork (leaf 0x16629c51883) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x13e2444788b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdc5b1360)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba36c6685d)) (.fork (leaf 0xea1cc32835) (leaf 0x128649276))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xbf57723a)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x87)) (.fork (leaf 0x1b62744d81b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf55e3258)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 15 5 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ca19431825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da39471865)) (.fork (leaf 0x1021e43a839) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xca58d240)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1b235c64859)) (.fork (leaf 0xda1ac2682d) (leaf 0x115623444))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da394568a5)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe45c124e)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1b235462855)) (.fork (leaf 0xd219c32829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822844f821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15a2744688b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd95ab248)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x124e42274))) (.fork (.fork (leaf 0xca13424845) (leaf 0xba56d236)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x17627c4e89b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf15db256)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1a433863) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x7a0d416825)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18628c41803) (leaf 0x140850))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd1d9c336)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xde19c2782f) (leaf 0x138840))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xb255d2b8)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e27c4b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe9dcc252)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235c63897)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x110619430))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63cc71873)) (.fork (leaf 0x1a224447889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xdf5b724c)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1d432835) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc357f23c)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf95eb25a)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x60440687d710750c8e3618aa30d810c664d989b714110bfe4fe81d305fd0c4e0b9818085e727c43cc82f2861b25644b082f113f50c163f4899d126905ae0b589f886031f7c41d42ff89de136a17ec72b0bce165a17dc9f705f2299c1a342f9869627da09fc13f0d1627ea17bc2a504e90bd639382d885e727c447685ed0c410bc61fc848485d30c2c182817a85c727cc0a984b303510b0e18882c285bf15a437786ca82cb22140b2888885b326e43a342d582a61132169c1cd04e906b60d689f285a327144cd895f13b50b364c489fc859718944f842c991fe241450442c591220b12163c8e511be28220b5c16b10e20b1644a818085870c340bd42c1821a043c0bf42bf9362268c26d416b93f221b40b58870857b0dc41b6817a85770dd41b9817a85730d3c1aa817e856f39f47464227844e336215ac22719ad0ace1138cd48563089c66942af844e33420d5c1ab17e10ab60d58bee855706ac5f642a383562faa14dc1ab17d106ce0d98be2851b06cc5f0428383662f7a134c1b317b909960d98bda83a307445e2426383a22f0a12fc1d1178109760e88bbe84b707445de425780162ed212ac21716bd094e10b8b5c8483085c5ad423f842e2d6211ec0a71679083e1078b2c8477083c595421384262c7a10ec2131639070e587821d03862c02117c21d15f905664f68158828327a40a0422d86121222115c6eb0d021b22114c6590cb62822113cccd0002333a10ac7550eae1d643ad8181041321344288a08835306a44f941f7966a2cdc04ac5ad012a27e20e8cbb9030e2eea0d9cbd717b20556349815513e506c65e38a41179106ae5f2818b17cd03ce5d28ba316f228ec5bd40a981e62e3a005c00b173e2e3c0d2800b03de085c5cf80a9169e2d7c5b8800b042e029c5cf80a917422e1c5c48b7916f62db45ae8227169906965b18a3916c902a65c78b45145e2d1a005c2290152085c5b081ef16a608545a1820f166606c40d581b303a207dc0d2800b1d163a24561400b80162b420d2c1a515bd07de0fb8ae883a3074457b41b383662c1a0d5c1ab162d06c61048b248153085c0f780a7041e084c5ba8b7716ca2d7c5a78b51168e2cfc5968b1f0456070c0d88aff16022bec57780a915d908ae5878635161508a610b81ef014e2e2c5c68b7916f608945b88b5f16a2089e59e8b3514522cda112cb7b16f22d8c51a8b64843b0874575818315d908760d88aee842f2d540c48b5683df029c10a8b40814f085c10e81ef038606c45888b1316162bfc5808afb15de029c576421d84262c8210bc20f165d085610a821304122c8a10ac20f1661084e58c80031635083e5938185165108260d581ef162906ae0d981ab160906ce0e881b315e907460fb81d115cd07de0fb82091d123a1c560420980162b3a0fbc1a515b907be0d581c3160506ae0d981ab15e506ce0e881b315c907460e881ef1d0e3a1455f41ef80162b320e8c1a515b5070e0d581b115e106ae0d981ab15c506ce0d981c31d0a3a0c55e41c380162b2a0d9c1a515b106c60d58ae1036206cc7408e7f157106ce0058ac68363069456a41ab835606c47418e81157506c60058ac883572b5c0d2c9ed15a5002e4f48ac48013002453f800a8343002453e800a833b002453d800a831f002453c800a831b0024538800a800f0024530800a800b001450c80068317001450b80068313001450a8006800700145098006800300045088002830f00045078002830b00045068002830700045058002830327bc4f58a0482ff27b44f48a0282fb27ac4f78a0082f727a44f689fe82f3002c4f3800882ef002c4f2800882eb002c4f1800882e720240034171900e001a0b7c805000d05b6401800682d7200400341698ffe001a0b3c7fd000d05963fd800682c71fe400341618fee001a0afc7d3000505763e6800282af1aac003414d8d4e001a0a3c6a5000d050e3518006825b1a84003412b8d3e001a094c69d000d049e34d8006823f1a64003411d8ce6000a08bc6710005041e3368002820b19a400141018bb2001a07fc5d7000d03f62e9800681f7173c00340f98b96001a07ac5c9000d036e2c8800281a3163c00140c58b16001a05cc589000d02de2c38006816b161400340b38afe001a058c57d000d02be2bd8006815b15e400340ab8aa6000a054c54f0005029e2a68002814b001c2a580048147001c2a480048143001c2a38004813f001c2a28004813b001c2a180048137001c2a080048133000c29f8000812f000c29e80008127000c29d8000810b000c29c80008103000c29b800080ff000c29a800080f70024298800a80f3147400440778602001203ac2ff000901ce17e800480e30bec002406f85f20012036c2f7000901ae17a800480d30bcc002406785e20012032c2cd0001018e164800080c30b1c000405f8582000202ec2b90011014e15b800880a305b4002404f82d60012024c1690009011e0b3800480830594002403982be001201bc0b5000900d60598004806702b4002402f80f60002016c06d000900ae0348004805300bc000402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x27f226ac4d513f9156e26e89fc8ab3001c3e545578dce27ca1c9c39313f1155600087d48aa724dc4fd4529834214a2075c0eb13e1154631089f08a9f188c4f8454d90e627e22a5c86f13f105660aa8158859f00041674549800616320c6c18d1229151e0c3812e87230e444fc4395872a27e21cbc39713f10e6e1cd89f887ef06341fb4399873227e22a2c18b0d5901f60c2807c81cb03944f840ef81de27c2073c0e713e103a607489f081db03b44f844c5830600c20d7c1af13e50c0e0028302887710ec4fd4437886e27ea21ac43513f510e621c89fa831f063c2624543830e19d21a2c34513ed150649d89fa8a7f24f44fd453d8342276a1a6c34d13ed0d0e1a189f68a7726244fe4539930a27f229bc93313f5148e4c789fc89af262c4fe4467930e27f2231c4d713f9097e0c285968483118c2338a0684272ad441f40c184be03045d68baf174a2e8c079821301822eb45d186511749084e4f88115171e2e4c5bf8213034b2d8c2fe8b648183148c1208b8f034a09045c785370a4603041098b8116ce08fc26981f704760874278822f15f2287c57d453784822e3c29189f116f62dfc0608212834b2de45bf81a5042503065b180c116c914d60e6829f04ed0f3e6c783cf1b2114ce18a831b02f50dfe4f8856b06fd14c64698ab511ad14be61386f318510c1618289fa8a5b10140bd452b914e22b450444f189e22c32120c241172d0d3e1a78e528a4b0d3c728452384822e620fbc1f71671134e2698b48888f27dc17784bf088d14860ff8a430405147e3f4887486af34fc1ab8d408a3b31dc3ae8c788a37363c44b8d908a2f31dc3b18c788a2b23b41f788d5101e05f2289c9591085143618e831711a9071e37f81c7030200140bf450b99661f1465844f7990a31dc63c8a5e89eb27c40738a3101c912ee25d89f686cf10441a4c4b304af121c534847e84a727c40778a1d01d508f613f8272844b171416c42178ac620ea0f7c28504d907460f681eb02f506ce2e2863a83630e9444b89f8835715dc06ec34913ed02a60c18558814f34fc1b38d40801706c427a81ab0366083c5ea81d104a608f400580a703de085c5da8ba3176e2d8c11280a916ca2d8c5d28ba3166a2cdc06e860313e102a659e8b5101522d945d2862d168d02a65af8b4d16ba2dcc5c380a9173508f611e8b6d04ae03cc5c1425384ae03cc1298b87173a002c5db44f597e62ffa0d8cc11181e13d40d88c0089eb083c5e8828d055a098e5f98bfc841f098c27a8241173a083c1298b8889eb2ecc1208b97171e2ec45d28a3d174509061078b8517060894109c1c316d1083e0e1823d16dd070e12084f509ee083c10984f1038513de0fb8b3a89eb134c5a544f193ee13c45858577161113c64f98b0b00b62c22275ccbf000e3302273ccf9000a33ea271cd07063a3422270cdc51212370a255c4ab13f638944ad8e228957388c24c8e24869f0d3c727849b1c990d3e4fd834f1c9e12ac726434f869e27f212ace6d034239ba004ce75001239da129c23d16e6095426981ef169d08f612984e103ee08f2270c4d3169907de59a81f713e2024459b44d993ee33b41778cea849b31dc1268c7889a72d142e38b46899f2e8c5d286650cc60602265c98f13f9131e476856b101a20ea261c9fd133e1c5c4c644bd8aca1b2a0b0c9fb02ce058449944b7907a210c2b48161030112d62ee855f0ab1119670384651c1112b64fd8939156624ea116c4b1045912ae27884a5893627ea251c4d913f9128602a83428937268427a89fc81f318fc07c848f8c96060223ec48f0936281a23dc62713e111e6160817f008603c223bc4fb046e07fa219c9fb092e100c219447588ba117c0bf445b8186031c0bd444b883610640bd444989221274503444793ee24441a64445909621540c0444393f21fa4471899d08790c7618e89f6887f27e44388ab310e503e631f80f90c7510f643689f8885b24d44fd4429846a05fa213c08f01cd108645588af0301105646c8a9b11b5101e2438a6d09010ff6385870714110fd6384870f14110fce392872307e320340be43ef901a23521a7ce4d1c9e0d3c4d289f887db1d943af8a08879f229444f8180805b00b40138025079e0bea1a3c34713ed0fa66168c42847331dc11c8c78879f009c1e789fd13ee0f9e20683e3896211fa1ecc87513f10f4e20683d1896611fa1e7c5c5122227dc4dc802d004e009444282ef06ed0f2e32687010f950f1e33e8674878311fc539848286f312c41bc40f581ea03ec32043bf9c6e063c71c43b994b609b21dac1810fc621d21d8cd611aed0eb66e7818d1ba10e3e72c838e875729bc26d439d8802135a0cec19d1cc50e3e0ce8e6086d30da44fc438b8bc2188a17fc3fb05fd0b961728640871305b40b88838870b1b3c36b86c4870309bc52b826a86ff27c43cc85df0c450b965438642829b0b940a6437987f211fa0a6c7ed13f504b6362812d0d85050e0a681430d810dde4fb84b106910dbe2ed859686d727dc25c834885ff27f428882fe86d30e5c5328398835b27cc25c81ac86a71bb43788a0886a3381c2308e08869f39342828e4e86972284504419d9cba067472f411f823e049c360434185b226e40b2874d0252060219fc63b152a18f219dc72b0e5205f219ac5e70c410cce3a88aad0e910ca607f8180864f0c8c33d868102fa)) (q (ReplayFast.packedGroup 6 0x309c0de8c2888a3114453384548ceb37b46fe4673984e1bfc6144671989a3152337c13d03f519b663b876b18f110866c784211b2110e609e843882531d3409487468cd70f6407e843c8cd307840f1817a8ccf07540eb817a8ccb359c6b7466399b6053466e46619b6e0c846dc465f99b61fac66e465b8b7a2224080874c84fb0a1c13e8a068cb319dc2a146439372171411281290e9915763aa855c8c7b2a144204637974a2e8c08dc11b024205fa31ac54302f915763ad8a08818b361c6ce40b3818a02cc2ae46339b3a36ba318c3170a0d18be0d8817e8c5b174c270819d0b1e098c1c78008817302cc05c863c8c571d640c046298d5e1acc0be462798aa31aa312c4b308fd05ce0b9888a86531714444816506521902311c7590b7a1d32310c9f10ace20f42f880b9151211ea30fc42d028e14fa30dc569107a031436246198d1e1d5c3a7461782ae04ac3a746158c8a2a4431f45a98fd202d641d80b510850ed64fc816b058a16a41da46118ace192c23d4609892e101a303c6490b761902302c9fd03b2180e27984628c0315ac4ac883a8bff170412f4507897211fa092c7990249129628384a48beb27e42d485888be302e405a854e8bd31a1c4a78536824b1ac43c64123824a048c50345df853a09da2acc6b90d6e05f207fc0ff02021562054c5630151109e01d84268bbb053c2a345db93f2168c4d7858993f21fa42c445d993e2169c32482ca8baf27ec29f85410fca1a1c0c0416d8a8205b421645718fbe1552296c5b50ae1132620983f9081a27ec4cf84668937132424d4095812a27c224dc49b08cd100e201852c884f27c414584268bab27f427981df094507a60f481e702f5164604783928a0b13b426f449b893614144fd43df8be2097a190c3df11ee27e218fc31f064205ea2c6ca8313e215b447788e301ce023c4fc458b922e24640be458993f2238c21e42d1892a0fe411641a191d606843d382d081d327c40778a2701d1161e24a830909090ac66ef8dbb056116166ca8da6855f0abc6c245839ad636122c0cd6b1afd15fe6a28d58847708ec697457d9a3234ba275cd191a69138e27584e28af731f4648452798fa325a285c2b718cd139e6288c6689b33144636429b8536310a0e3c1c7183d13066028c1e8957071c60c43cb980a3062157c2af0b1635b2157c2690b12356a134c2690a16351a134c23b09ce34c211dc3cb047609a41578ce28797136468d423b879608ec2c38ca887970dbc2c28c9286df0ba42c18c7e85d30adc2c08c68856f0adc2bf8c52856f0a6c2be8c448537096c2bd8c2e84b7071c14d8c1a838f099412d8c068063003c006818300aa0ba401840078f46001c1e541c58df207140e3428d8b3e061439085c106dd072e26081ca828b13040a242518a4e09420e1c1c3051908760e18b93043a12ac5d542658386099415b8b94869f16341a743bf877e16422e9c58d0b2117467018e148b9f381470945cd9c06384a2e5cde51bed17266f28df48b8f36cc15a45b99b16368a2dbcd8d1b4116ce6c58da08b6335846bc45af9a7635422d6cd3d1aa516ae1558d24844f327411345a5993e089a2cecc75191116666398c888b2f31d4645459598963172005c00b18750ab60058c38851b2e4c13241c3851a070c5b5428d96ce2e02004ce650011098e7328e6a81830304611422f81823082005c0c100163092107c22f181103062ca8263055a0a34060820f17a516561178c0c8b2708bc60540099cd200220cece5b03390d3e725834e8b2339241a745259c8e14922c7ce450a490efe71083be8b1b387c1df44f19c3a13c2270ce1b09e1134e70c84d2856b370415a42b39b7e0aca1d6cdbd075a13846e443ad875a37522c5cd570b13350c285cd2d09cf136468b42ab99d20aaa151cce705450a0e672828289c7338413444d9855e138c2738cdf09b233ba273c4e719f9138e2718d0a844f32bc113425d995a097211fccab047d13ae653823a855f161c15784eb194a142c65a44eb89d6330a2c3cc8f0b0b31ec2c1cc650b03313c2bfcc410afb30ac2bdcc170537096c60142659752087212dc4ab0af60a6c1328bcb174e096a2bdcbf317ed12ae5c882b796ce2df20fbcafb03ed095657c81f680130adc00482551ce500260048e7a856f0adc25582551ce112ae0048e78877f0efc71a84ab1c550efe1df8e3e89e313c471984ab1c5113c61df8e3c89a7134c71884ab1c4d134e1df8e3a856b0ad42708dcc856b0eb46ec42b3856613846e542b3875a375a158c2b109c2371a158c3ad1ba50aae15582b109b233da158c4e71a090aae2718d1285470a8c15584d919e90aae2738d028547138c688428385060a8c26c8cf28547139c680428389c6343a134c26905061364678428389ce33fa134c4e31a19089e11382690a1632f2134c4eb1995097615a825d0a1632ea12ec4eb199108fe159823f0a1632e211fc4eb198d08ee158823b0a1632da11dc4eb198908be11782ab01822f3c141422f97e62fea10ec21d054609a412e8bcc843b2fcc5fc41f7847e134c0fb823b043a08bc27845799c5a12ec7174571830a16742cb44bd8dde12f225ac18309690f1e0c383c6825f061c0a7812e8adf06141b742fd830a0bf2169c28105a50e260b6817104260e222b0c8d51532236a26ec4dd13f9157e37189f28abb1ba44f944db89b6) (ReplayFast.packedGroup 6 0x140c2c8413182620522054c6b3015103e604e80f8896b02ec35543df8e32168c1ef42cf862a0b3a234c575096911967038e0908ca11a22eec4110bb91e0e0ed878304d51bf637e8c288983138c260481b8b420bf62e182fc9033239c2f088d6902f26e426b480b881e10440bd48098822104c20783f9081a05ec4fd89fd0306267419d853a900f26744fe45ef8b1614ea092c5ed0f6e1c9c09240cd91b2105413785ef019a27c2167c40f059d20166d782b290071464291480180ae13123ffc9b911111ff606c817a8ff705a40c0468d819603c232cc68d0cb11e8e14081fe88171c5c3d140ed81da28cc07244098812102c0bd44dd937e26e426e83fb13f91fe61f583bc80fb035c03e47f7819e034c0bd47f58fd218023f9c5930b911fb61b08365140d15de3f6851b13f1016e02d857713e51dce6cc83ad8ee636ac1d647f1928a382201ac8e30a1900ce019803503fd0b2e4f882cb150211ea349c6ef0d251fb66c783a91b2118ce010801f0c6e1cfc4f845858c660aca1b2cd3f06ca35021b0cd411a7e0d844fb436586ca27da158c58505611df63be83f1901e0fc23cbc9f30f2d1fae2de876b0fc71d34550874a8fb3179c2cf87150f811dbe3b789f08faf318428e8c6b19011cee2b5873a8b8f140c047820488ab27c45bd85c6889b236c54b88d2885308cc214406b889a01ac22a47d593e20f244f880c9084d1f4e4fd86830859155e4f986eb0d1e155a3e8c0af02520ca216cc5c30e560b623e0c5c304bd0c460068311007a1f023e7c5f90f9513de64384f718c231aa3e6c273146609aa3e5c9070a611f264f887a50f791f1e06984c48f8305ec22d84c4843b0874336818088d311a450347bd93e223b42b5854e896b1acc25a47b19b3a383c6d78dff05661ebe3b88df08f2f12e40d4453d8f2e255429e47ad811e110a3d4c6e102a3054422847a78b4e06022c3c4b90b0d0e6e4fc82e107351e8e4dc8990873727e41cd8a2707291e7e3dc8746812b1e7c4fd4091812202523cfc553153e14fa3cec13703f51e6e25889f68f23245c2b8478f826a1e0614581fa8efb17b447688d48ae320342b847778fe211321b1c363140d1bde3f884568d6b27ec0be858b0d691af647788e307251a863e2874e8cc701641b546618d621b22179c9f10ad60bca0a4c1490a8d05be42180b502de06022ffc5f30bfd18b6065869a891f1924247404783f6011c0ff41118222044c5034133826605242a3439d93fa13b41ce405b80b627da2eac035006607e22adc9fd0ab6106c2ea844a8ab727f427984db0ab6077415d45d585761752177c2ef13ed171e07982650d7a2e3a1d7c8ef12220ebc46d41b593e6052c0da81ae8a9727e4350854a8af315e4316434f8af20d3a2c9c6610b8d0ac637b86610561134e2bc84d2875b19841d644e38cc6164a1b7c65f09c50a0e32f828283ef198c0fb836f192d0a8e32f82a28b57197c2d5422f8cc608ba107c663041d071e0fb8663038d030633180c0847707dc331865f0475142e33181f70a150ba633181f705d109a60fb86630cbe09a46ac44ab83ee198c255477583ee198c1b78c908537198c0fb829a84b7198c0fb825a84cb198c0fb826481e7198c0fb80f2856f198c0fb82b718d916560058594855f198c32f81f7055d174e2bc85d2877f15e41df44f18af213c2270c57909c1172e37b85ca8b931bdc2e442b38cc20aca15ac6611b6a0ad23b9c6f71bc11dc637b8de2829b1fac0a689f88ecb05442a3443593f605fc23a82e1086903e604f857301f112f625e85650dde1d923b7c0ed143603aa3b4c6cb0ecb2a7c3624763897211fa3aac03d01cd1d4e63b824b18f11d164fc808f0a060e423a1c9fd0e4e26e429c4741850209b239fcba50ca22e8a156c58b055a05f239ec29d04e51cee3d286c28e73381c3708e088e6b0a7c05e82708e5b07dc331825b07d20a6c2978c148e47127c38ec48114ea120a38dc2b905d60d32385c089046a080a337c5030cdd1c2614e82748e0f0d5c69986ff9a2a347237ec709184d1bee6a48d4b06ae34542be46f58e922a9c3a342ad93f626743f0842c8017198c15686fb18261be437a800a8df708bc00546f9837a300237bcddb08263772331cbc7027e2f2232fc65f0cc627e2330cdb91b6e198447e89f08deb083c06046e98be616fc12f46e7817a1aaa054c5f70aea02a2372c44505f51b8e258844c809b013401684c48dc3253c4a681808daf0f541ee8a068d7f23bc1e485608bd317a44fd46bd974a04545d146b980ae27da0b8c9fb0fca210c0b885368d0f27ec34386b58fbe10b2356c5f30bee05f2355c0550d4d1aa64dc89bf0ab51a9e01d84c482e723bc1e488d8815f1904057863a82cf059c0b9461193e2192c2b386110d4b2a242a746a38c9a193c50446118c2227c2350ca8b07b11a7e2df856e8d3b0a941c0449992b6126232ac9590d120c8a24cc49913f505a641e816910750b3e17682ce867f171419f46538caa194c504469b850a09ba34cc497090118f631e88428d2f0d740bf422b8dd61a041158a850d951a5614e826a8d271bac0c0468b93721714442466f811e19ba0e0cc27038230a210ecc770ece31e20e1c5bf0e8d03ce0e180f3043909562b6856b01cd07de12a856d03ed1a1668e8d328cf3309c3828c288cef381c4a78e08805703ac01580e6837b))) (q (q (ReplayFast.packedGroup 6 0x11c62388e068f1b1c443c645859b1216120b3c167030125e66bd8d828af335ec2bc423f827e07ea0fbc1f7047d02ae055817c92e70fa426c49718b820b92488cd4b122125be28e8c808c8b15cc3224951974a2e8c4a8863692d30a9413b496783161a5a4b2c0050cad258e267823a81f303e40c04961855637fa13dc27b04ed257e22d81ee92bb34cc4aa47b18f6208e4640495b993209724abce0711063822374cc31121919ce339821c838b071461445a38b461ba24aacd49122125460c58656928f07740ef817a9283238c2b046e98e2a1ba2238c4711c1115e62e68d870af107f60fe8a3f03fd24f61f48c5691930fa427345259a7e35042e4884f14110e3e292838e8aff23242bf493b9a3e34ca49ccd83126f35244888d6e86bb34fc1ae8d408df71bec48848ff9226001410e47b198ae23fa2bcc7b10af123fe63087d718d623fa49acd830ee524ce64a823e92630fa462b8c6a88e72de44f88b8f0e7e142a238c47108e605fa497c7e9133a19aa08ece07023a3822496c03d006124ae01e84c48a6b02f4140853487bf17041ef423b847609a42bf892986ae3452272c4e509b524962be857e8e271c4c38a817c80a709ac029826c8d3f0cec34f486b826e151a2a1c6910a8510de21b89fa84f30a5c13c82728e4b1c9443549218f8a1f3248acc13122a27ca48fc1db0e4e09fc136486b8b8621aa48ac4ab1229246e0e6873c922b14bc1f446fb9a5627dc68f8d330df5152e2d0869e82d7152c0b54871826a21c228cc5190a22148a489cc77049631e2025c189030100b6016804a91cb0a64503458f8b1e0e3a3bac8e70e5b178421dc90711b1069621d81a50e5915e647285788aff35542bf41f7834a10ec0fb45b19aaa16c21d8cd550761071e0d281c68477069421d823a8a17069421d850a85d3069421d82e889570694255465f834a10ec3ba429b834a10ec14d425b834a096a079c1a501e50fa621d83e8856f10ec0d282b68b2b10ec2ca400b8876002c6258c5e855f355421d81a50cbe0aba0cec8e503390e3e472838e922335546ae490f88763122486c43b188d24266aa8d5e8097012c262462b8eae18aa134c43b1aaa06946958268920b08e4630411d9106062437040db93f227ec3f4810502fa036c2c44105820a047421648ff9906313427348fd911a23ee4ce808f13f123e633f882c91ef090c50348f38a660de2293c527047d23c609b889691631fa445848e9827a225a472ce55137e395a27bcc7109ed237e0aa89bf08a1092e125824702fd10ee61e81db187d10de21d8a43086d22a66cc88a8919f1ebc6ff48c98afa15ee2bd836e918b126424148c38aaa05f245fc31d0a0e27da22ac1a5171e1cfc12d4265834a099422a48b98f5634da21cc9fb092e10e245bc7871919099639f8264916b100430448b193f2238c1ec40a9901e02a2457c8c1119618ea456c49f09051dee3e2877b070122ae11f8c81192922a61d68dec914f229c29c423f8cbe08fa1b7c65f06dd097632f825c8b4b197c2d242278cbe089a11dc65f047509a632f8268914f2aa429148a18bc223b446e489f894a148a274c4e90a510fce40783f291370fe424b8484913312642b581688aa327c447a856b0aa1217618b885789720f02043c13d04fe199c04381fa8ce3321427b851d0ce11a8613783b90d4103f607e885d10ae05ba44bc50303f52236252899f03f5220e235846d02fd220639e8a330d291c36613870d185121ee48386ca90f31ab43e546979a7e350405386968f9f018c03289f70f9d1b2e356817d101e2362364c6cb150a1b223e7c4b108fd0dae1b5854282d705ac4fc47a78dda1bc41644635800a06020b5c7a702d5152e4fc88910a950dae0aa86e28127020404986af0cfa1a4431a434d93ee0ae41b54237939e1f3a118c2370462281a06ec9f7069a288406e48778e3e1c840be48759a7e11146a045d98d021d5c375854485ab12fc16a42e393e60a7417145a793e2169c54085d88cbf328c1488ca08183197c060865d183903060608c348cbb309c6148c1514a6304a31ac58b0c6902de05b8180872f12944ce83968caf195c32e818090e70d744fb4871839e10443b2483f907e1634421486f8b8a1f42436c7c507021ee2301c5c5015d0e660338069073101c603b807107310b5628882d48aa727f415d8602837727ec2a98ab10a8106de0dd81b7140d21ae2d0825e88130744204854690cf032c14283b9877209ba2efc1cd0bbd21863e2829d0e99216e28d8d9886670a0422d826c823f047c0a183328697226c1a548558dd61a0c36447e7811e07ea2a5c7e70a95214614080cb04d9169e4f885a70c9211ea101c40f08221c62100c2011456080a426c08d02fd212e06a869c908b241c469483798ee091c63c48358a0214a2419c26d146e09ca2cec99d0ee1165e2ce859718ee31e46378a5f18c120be43c88d2905b27ec4cf842c9057238c46e48298a9e03ec2a84827850220860ec82768ee327f42338aad0a45172e4e7826c825f04dc09745c99a7e214c6a045938b26172a15ac2b50b950a0e15a85c8847f08fc141422f845e30d232fc0c1186d172e3b885ca85571dc46f942a38546197c1558d268ffb0a8c69147ab85463482159cdb105651c6606b87fc85230a443d589f08d570a043338270855b0ab44fd45918502032c2ef414993f2) (ReplayFast.packedGroup 6 0xa2c337459b8b3616d412f470b839a0a0438546f38146028432b469f8bc2241c172429b8d06253c49f422f845e309c060820f1802294461441c993e61bcc0e441f78d3e27e20abc29b03ed029e05389f6820f1e64083412b8256055a458c31713e9139627289fc80db105c036429387ba0a4a26ac8b113f11026007840883cf105c0f38764875727f41d584d48e4b1c943a74893912627e2125c76b049512d618d84b48c5f18bc6c74a2d803a00640df4a2b8046007c0df4a298ada039a334c6690d29289e24a848885670acc6cc8d9b0a36359c2c043d188260f4250eca1d13f111f61d0847c8f631ec44fe4a2583160f3a306c60d0ed1288e4fb831d097211fa16dc2910f3209c209ec9fb0a0627ec16d813c9443115c5238452906b127441a41078522246a055c107015518be6c885770c5d287e34986c6943b0b5c1c9473b8cf61cea50dc66704791d0e3a189fc943318ec08a8646897b1e6435884bc942f27ec344899f02d9205e4fe89cf0e87205c55b8742942b162c4fe47d3933e14ea189c7d3062614fa509c09b013a1112508c53307cd1f9e14084f303b21f9a451c1d909e6011a44ec89d114628220a8c51102a12816042807f010221ea308c9f111da18424c8c51b1acd25be502817e83ef07dc49948478ea606fa3c6c35d13ed11f61d3847c8ce30244023424d8a660932219c99f0b16264210ac7b90de904f64fd813d086504663c68847042903964f8808b07aa046407242b798aa31c433841f784ca138c60e86e918ae0adc4b781f684571ac411540bf879202fa4dac4f3139e136a296c52d0301241620984010a751e060418780887327ec1fc847508710d16259830c85f327dc1a28a6d05f1070648389b4837f309c614852f13e607040df47b18e4e14e239ac1d70e81149e0ed874087d30a040e6873483ef09942718c1d0dd20f2c1f487b1189a0ba40fb89050a4d283e4838a0d937e17141b14a0b8ad21da2424c8370c6d1e362ae884904291cbe2fc878c86bb1cbc1ae85f90069271e4ac89c6940b11d417584568e5f1cbc1fc8506940704fc09e86c694030fc445045518b4215421fac90107e9279642789e48f0304f43c043598b4a0d64121477d8d6e1df24ffc12d0301091e47183f10ac104ee09d824703f11df64f8877d05e513160b2862a84931f1412440bb817613123c6c7b90f19269e4838362928f250c3514939876216ca30bc9470aa50d8e057832886bf0bac227424d896a05ea121cc7718f20934489824306be0d8a0abc1570e4a185a397c72f06ba27a2397c9fb06ba18c4209872f081a18c2397c9fd133a27b4233872f127123d633e83f089eb19e4386818086bb273c4fe840d09e9067648389d8814f25540ce835d014e244c2bd4893934e224c45844f591ea13d448389f489eb12e423f432b86560cb427a49f5863a238c20a49ef8dde1b1a47ac8f5139e27f247ac40d0c6102de0b480b687fb224c1fe47f591ea1fd24f6c9fb12b219f448c8304902f27f43938816837f06fc0bf49eb88b6039a49cc5f9120e24e21fec88f058a15a41fe493987e220aa144c3ad1272366210bc80f042d08c65038231051207fa024c04903f10386070804693d3241c2fc85308dbb0fc40b7469f876a0b1434f424982aa1b740d44245849209140bf44e5881a13921fbc11307ed279e70b84e093cb214c50443fd87fa1b124f1c7490e962aaa3f8c7f11c0d27864fd86830a6e277e09581570e9127762e0888493b7016c02c863a83bf07740ef853293b3238c1f888d893af1ee40d94827817a209a036c1dd029e21aa033c06700da0d12413c2a5104d0976640825c84971d9c31a824a93ab10ac6f449d38ca203c24e8c5c50e99153e148854e8a1735342d8447396f227c45c784730e7e15ec28e836e84a30dbc285851d0af5093e128824e938f1fa441d49c3916a27da4e0c4010c111a6e05e869a838b19b43a981c4937b188c0c049bb8d2e062443a49b58b8a22224aec9f71a560d5c4ae49b18cce0cca4d6c27f0cce20ca4d4c003122526960e889689343032c13b499b8f6e1c4430c498f8cd605bc1ec498d9b320aca4b4c0bd12d102fe05f87f892cf1ff469b44e992ce21d2149c29309d1186634787570c311c965498750828f126424f84970a7e10b40a3816e833b34ac4fb8d1f0e4a34cc68a835712a900260ce80088c331d4454986188faf1f5c4994657974a195c5d1498b94ee118a4c4c3070ff125a61428968930f03cc1e549859a9a243a4c1cd7b0b0125ee279808f03fd048e5d281231745139628484e492133454392477d8b421df23d8cc4d18aa13643d848f79b123672392c4eb122234ac2be436f989a0ba42bd890506dd1a7e546854c8bcb179439245a598ee31e412688f6838b0714613455f8ae6157a204c0170026102204cc09700fe1a7a043c015001a021a049c0990e52024a097c3ff03aa04ba188c011001e0c42151c5a50545089e11382a28b5716942d54263844e16aa0cec19d04c516c648485b092cb24246ba490f921235ca117c22f121d0306060890e84bb326c12e490d98662432497c92f13f1226624a88988b3b16744fe4591839a164224dc413093524b605d892c8cb31abc32c463f80b61f1407b863e826310440984141827e050231bcba51746259431b479f8b8a1e7a32fcd9d1af6361a1b7c65f06dd)) (q (ReplayFast.packedGroup 6 0x28e6483841491af235c4fe4a338b8a241c44247859ace160c3c24a25817a1a724a6c41304ad20a64f8856b105111ae7038e09129a11ac0254a0f837a27ca30fc61f131d225e04788969237273c48d454382fa19ec2a1491189e6103426f457d922234ac2be49ff8af627d6516870d11fd27463df869104490b5617682d4934f241c0d9454b8e56152a0d4c9f3054a06a41c04949949e1b1a4a1c99f094524564fd867d012a1f7c0be475593e2023c1ed82810ea9122e184848a88ef023c23b46a593720cec29c447b8d4a11ea481c30f0e451e5e4f980590f2d23e64fe81d3081a1df246bc40d0ef916be69589f70b5a16bc49487aa9187075c0ea845b02f614cc01d88008a9315cc2a448ad9372274230ec9f3182614bc3ed44af856e256a12fc61d04bd09ee14c827a894f129c2578a06913f245427341a993e606a43fb46bd91f227ea108ca250c5d018e1088d8e80bf018c02f86bc88bb0bac22e8a208b5b16b46958d368fff12e452143cb84ca0f2a3f7c1df07cd088e4df82228a27294428947db983a1ba23d6c3eb13ed1bd62f08b7a8dd7023c0ff897b113d1aee04887ac871727c4247838a8d03073414082708bf71fbc3ed88c28be31bbc2a445e58f7e171437a45d998de32122a2c9431292282224fc6830dd615121f1c68f0bb100be4fe802f0f7a27da017c9fd07c61794017840d0b4227dc1f38a11063a07ac1d58a3b093e27c4476872c893f17f405e8a330f9a127c3e285c50f6e0274050868f14721d222f2c9fd081a18141f145a193fa07943be44bd865e34520d9c7bf0365127e3df8a0e87c70f8c25889f687c727f4206847f07c627e447185fd063a241c46c43e3862e27da17ac44b0a0d012e386804a84cf080c35b426191de235a12cc4a511f60e4a066c4b9061222b2059c5a107e100a64d389f7120627e43ff80bd13e2239c2f280cd0be200a44fd85fb04c2101c24c80b313ee17c4203890313f21ffc05e89f111ce00a44fd8ab304b2127c203849905ea02d212cc90313f200a44fd89af04ce17c425285fb13ee1ffc05e89f111ce0f8c06780cd04b20b1421f809103f612f43c48680897b04fc203849907ce14cc3cc81350d8502ce0b5849f0b5222fc1f887e90ace27cc41c86910d7602ca24fc49f06ba12f44f947ff8bf6033448189f90b8a1ee448380af058a1ffc4fe89f711620f9a4d3c5f10d6e27da111c15504461e7a481c9f704ce17c406685fb0d6e12c423f831d046e0eac48180bd13e223b439649038f72283a44ec7b90b8a269a35bc4b10d6d1ef618b83e68f6f171448381648d6f0c5c23f4681806a0f9a066c0cd13ed171e3dc85c5025106a602c81a885eb0c74258847e84c31dfc3db88d513e60c7428340cd84ce17c4066826113e217ec2e287b9096211fc18e83170eea27e44768a3b0b8e2352130c5fb04c217c406180bd120e275c02d82f5002e12c452142f588b606a42f882590bf6098413380cd019602f42e287b90d1e0bd44fe83e7063a1ada0d4c9f3029e12fc0d440cd8be2099c13082590d0227c406587bd08fe08dc483831d019a1df44fc47bd896227da332c51b0cc91df64fe851107551a064fb85f10bf61a0436684b108fd1a0634085f104ce27f428883aa8d9b23b44e7850c8d0327e44fb85f1005227ec258847f04ae1a021f1c9fd139e00d41f14681863a1fd22f8c40d13fa273c2f8464f8fca06022f8c5fb04061f2a2e3c7870251107e4fb8d2b0d2e16ba20ec40f0fed0e7632789030c810bce34486cc81af27f44e784c8805300a406b840113f9084644e8d9081af084406b8236842300a410880d9080508464e789e8816f107420f81fa8053294c014831713ed00a65298029063a099c13085fb04b2084452982670bf6096405e80cf016e27da108c237120e27f434089f111a61e1c3bf80cd13f20eac1ce89bf057621bc1d581370a8e08442e340cd91c6033205bc31d061214cc4f888ed080e182424c8899016e1e642b582f3105220f404881370be2225c0c089f9025a1e243be46b7920e27f446980cd0f0e1dfc47189f9075626fc288886e8d0323b43964037806e0e42310c9bf1372136a245c4950972122a2acc6b70e750fbe2cf85fe816f23b42b587930f7a0bcc414859f016e20341f781690c421e244ff40b791da15ac3c989f50ab21a0433d86c507e202da361c56b0d8529564df89b909b5294e1bc89f68ecb04dc3b24a51956220f22a1c6290a85057e0af856085e312541784a4f954a1b02526cd6f09d2255241ac3dd1069292e010802313ee0c2415c82eb09620372242c31d090a12c44fb4a4987920952523c66710a1260e2b5865492430af41e28982842b085449086f4948b14cc2834a438a6611fa520c0c7007a2002294c5c5120e1ee42fc8640809719e402581be850f0a1c2944a3f879e000c3174a3d8f8a1edc1374a35946a27f251dc9bf13720eaa51cc1810c561d9c0ec897a9147023c4514a3793fa07441ce4a358b16267c2334a31861e122a517c9fd03a2128a420c83d156221024c5c33b13721f4238dc71b02fd15161f685448c771f142e2863a930703543fc44d183b6134247ec3ad0f0b260c6cd44d189a214e2291c08f03f623f4279852284eb17f43c28274894727f44c584a293eb1564361482184fe20823b1c31b0ec519be259840d090d1046208847e8b6b) (q (ReplayFast.packedGroup 6 0x159e720858e8abb390c2e9455b9c860efa1f6ce430b1d0bce4e789fc82a7054c4fd41798f260bca0bac17902ea213c3b083ed0889013618d804c834b13040d243ff8e42166a0e7c3ff039d14f654189f689830994260449585de29a2249c3f9096612520e3c1c70dd107a61d885b681af026c4aa4063879e1c0403140ad815a103438880d6815b02b4312831713ed045608a818c81cb104c23f40ad902e039448380ad0925039607289f7102e12d44d28969062a07a20dcc8e3147106d630b89fc81cb27a43c98689139e273407286550d6215a436486d10de21b4c4fb835d13f227f40dc81b5081a1c441a48725117e0464315855d0fca238431e41b593fa103446b8763036903964e789fd01ca1c444fb835d13f210341e98763062a27f43cb81d104460eaa072c907092602b605680e48a1b170c44244fd81360842249c5f913ad0f7602d89d6850f124c27e83dd050d125624a8a30836f1fc45488229036d1276542857a816302c43eb41b9939206e2149c49d0525123e3268545091d06fe33c870d037d0bd63ae874e85c729fc3fe42d592a2096a124cc790ece31da0efc02300421a5a04dc09b013a21d2052c0a3014a21d200cc01900361a5a072c9f701ca077c1f341bf8c6a06fa0f4c1ed05e906e6475853c836f381c70487f10e72252c32941b585aa07a20caca2b0c6d0396072835d13ed039607286890f26256433086c100b60b8c4fb89f9081a28ec25f87110b8a241c327824882df2304459816e81cb27c4072896904ad064e721857881cb27e428680e5046e235a072c193081a27e41d5850f0a1228ec259866f093a03920c9c50d046d0396388805b0f72171c3cf86230dbe2a840c081b50372064c0db819501c914364fb87bc81cb0014072817e82a71b842eb40ad93ee0d744fc89f7081a1d8c28680ad137e156a056c9f70f721c440a986230bda0f4c18e834911da23544e689c90fb219bc24c8789015a1b344fd85670b8a1d320a9c511081a054c3b18a6b03d214343be835d13f11436206850c90af300433c8a868d9b215c4e086cd13f92a8602d81550dbe06ba54fc97304712a562be8d6e94df3074537450d91da17b44e789f70a1a141a3fdc29d005209da3cac51d04b9198636a86608ab30c5c54a412d92aa1ff2056c8ed0ad61e540568559025a0fc43fd406380c60f3a541c967121d133e33c84ce9503347454040b1809624f2056c0b1015a1b12381c93d12e5018e38180628d8302c405686c09503290454044d39a3a20145208a82869310341a4438f871e385c26948db91de0f2446d484394b2304c4f98b8f13e22de439f84ab108529d653a8dec921f2614383890e847308e44554785989a29e21d6c78507592a764ae89089417256442a86931416060222ec4b108b92a5e3c78c4d056d2a5625c847e935734744d549498d2606042b48948952717843e54149829227e2115c793045513ae68f84ea90b71f143dc826a8f0b216c3c24a77889e29dc2294257920e17e43dc860280a3104c2598256809301440244943894a250a548ce0712963822547c3170962122234bc69713ed2a3653f85b0951704241a14a898a5e2a1e4c388c8950b012c4644a839b3a361c540c90f14ff34ac69948699aca21a46b34a7d861605ea53dc2910f2609b2513c5e111da2362511c8ed0e59278e4ad88b8921b0fe42588309144d210e297893c84931d3412489e28c9f1d5c3ac81650301159e20684b30eb21d5c511866f04ae12644768119107a210c2b3864e87ef01dc1fb426584ca1ba4486865d07950e662368a7480e301c41cc844e9493023c5244a7992e622ac499823914c129d61d68a3f1b3105261e4814894e7083c52984e318022e3c5bc828b05ed29c65c7873f095529be37486f901e5240648088e111b929b646486f909cd29ae20782ed0dc529a62588a208f2f27cc152879693b7241c4ed4a6792b616ba295c52b0d250fde120807507ed12864fb8533094205ea488c51103a624424c1c7a5130529961e588c894c71fa4471884294c3318446440f381e61ba4486865d130d2966529861c941f130449e852f141e3002257c595095d259626c89150b2e1e3c52c41c794a6071a487cd4f121d1ff66a789648b63353c2d845ad8ffa16b2520c7fd1a711eae3d585ac93571eac69c4933990624ca117c22f18b124861178c5a801708bc00540c18182316248ac0c118b51366060800a834b069426c44e7834a139a260c1a518ad099613284c089c7099427140f381e6130225dc499097612222fdc5fb02f91c6e18389208e271c6c4fb46a58d4a27f22a1c7130a851d9648a81ba824b273c092459b8be6166a12cc99d04b1073e0e7876484c30f34130453d935614f241ac28f106918ee152863a84eb076c13a430b86162902076c0ed13e1229e45389fc88f711ec4f849dd920e2772268c41309a118562b98614876b194434642f38d621a4c17942bf857e0ed252fc4130c4912be2cb84ae94bb0a141dc4a5992b6089a257c4af044d294e07984e28f1f318428e85d8821b043404580f08e7708bc626800b18b2165a22ec3f908b90c864f8832101d5077624c873a81c3023c27981dd0f1d037e16080df01c10b2641b8a3e858f0b1c164841494a3023c3c7485b8b06216a527c3a9072102260108019050210a404481cd0a4118164fe82bb0c09) (ReplayFast.packedGroup 6 0x19261fc860881af22e46b38d1d1502035a2afc55f058915664f88559082627dc35b84b108fe0c74511455993ee27c437485e108f627c44fd855913061adc101850c88f727f44f888ed13f6267c308828d1526288c50289c513960c74406864907e221dc33f82cd037626cc25888c50d7a05b440e8181128e11ea2acc9f70dd227c44fd89fd13e6267c38b89b9059a104c45f8559144502b640280ac8b07080c34a43fb9bce27ec6b885d31b06201405687731322160a06bcd3301ad0afe4fc83fb0a220afa2dec5bd0eb21f8a324c9f111da0ffc32483f108f619fc411881d1059167e2e98804866b27c42cf83348e9f0d446f345838b0623f22e9c9790ba51c966bd85b88e4300a42ef471593e21cfc5c78b7918aa071c4214607920e181a380c31d0dff0f9c4fb455192b227c42b5855111ea0c8a37ccd15014e0b8a33ccc01189a180c273884b171d08ee6008d15047624945158679137511ce5c78c01189a2de427384728def31346008c6109ce27fc1b746e993ee1ef44fb89f1120e289c18e840d096211fa1c5c38b0d060c8a370c2910f3220ca369c7f510360fc2059c9f9088602cc3fa463396f22e3c3158a6c8bd70a7406c45478fee1a72267c2bd078a0ef2122c019048a1fb20dfc13703aa151a051cb7904b618cc6268b791802099462a8a79099e028c0df44cf989a2de4600826518aa27c412d84cf14f114164dc81c084b73134600826518aa069412d88ab0ea6313453c88ab0cda06fa27ec01909f9035e32780d70a09179e4838a008097255454e81df014a012c1b744739a2a34ac4fb8473145a28ac33c870d11fe15fe4dd857e88e72e3c69589f708e6179a053cd2b12661a14053454f90ba12e41e0831d1445145e25c86de841331dc63c8517043a1db4104448b8802122a2a4c64b0dde152228ac0c10b2d04966268b7908b2315460989f313e212ac0924385806605fa040c08100fe17ac28a42d993f627dc1fc84b105b20c5c23f42d993ee27c44fd88ed09621cb418e83c081331efc2f085c50da6269c34f82d90132183c1c2437f93e215ac1bf854f04e51b7e29983c08da723b433783f10e5904962978a79191a0492354cd1f14822a34327895d121119962dd82e48c9f0b8c2dc864f097e199406245e7989a2de44f889250c6a02940c5883712c515464f885e70aa10bfe17f89fc8cdf1ca44e84635989a24940ef80190d2e244c31a463b930a243c0ef8019122622aa301cc130c0627ca31ac63304d118ae5bc8a7113e1188e2858a8d06ae1bfa301cc010a5e299206cc0d90701173e3b985ce85930b243b945cf815a25846f383510c55129e6f78622815b37b431185d7015a173a224c449094e121a270c57b135213820e2c1c50a5e2a7a2ebcdf90ba1143613f826c8a0b16e46b384bf0c9e35bc062895500320842270c57b0f6e0872262cd830bad12fe6bd85b91b06174c32741c598c231ac45581c514f11166271861c882f27f44dc84d68753159c0044373937214321b4cd8311ee2634141863485ef0c6c4004229920e180a10ac0bd05ed064e114818083231384132414f8f661f0c5044127927e118437b40ab81561aa448389f700da0f4c3de831d11c623642fe8740815727e4354890713ee12fc03685c501560dcc3e6829d024e07bc4af85fd082e053c2a3863b147608545508191090d049e03686a913f202ac1ba87cd054a2e3c529829d0f8a17143698da51ace241c4fb8df91af6323460080f3122a25943c7895b024e27ec6f38e17069228442068d15029e28ec3d58a3307620bbc37184cd050209b42fe802f06c6305433c8677130e34ac49e87d7150216e43f981931b1e15dc1d4412780da1aa44fc80ab06ea1f3414e85c513ee12fc1fd8a3b042a28cc0aa82ef14ee19bc47984230a8d02ae2e289f90d52241c4fb84bf00da1f3414e83d30cde103418a8a3b042a055405581ef12be17f42a3863b03222a82055c5c506d21aa44fd894300da19bc24c89f9081a28ec34487cd053a08541e9831d054a1f143698907050209b42fe863b11b21f441b18715024e27843ef883101561b1a1b4c06d0d521f3414b82a7053a17144fc890713ee12fc1fd84ed0a0a28ec2318509042a1c5c3458155098a0bbc0018a7706d2116436b46d393ee1ef2354c9f703d607b450846318d5a14c21b4c9f907f613b43548a3303820bbc045847506d103b62b680ec898b1314430447d9b1e11f46c843a785de28ca1d0c39f0746281a13ecd8f1b220e841d3827c815b37e47078e111c0e382433b8dfd08da29d2036c06d06ba27da036c0ad13f60fe403689cf13d218c44fb41b5823218f2036c9f7015a27ec4fe840109720f0418a876313fa10044fc806d0369138637c87da838f03cc37c81c687532a0468e85b91a661fcc2e6855d00120fb42708e0f119e201406285991b22360c4528a4c86d3114c0a586d2811727e404583a906d11b4e0bf83a5073518ae2e8862a8b9f15e42e745d79152175a366c3510c2d1b066f685d68163261448780a501611986062864f8fe6201431ac5cd119e18ae2bc8e0f0b9f0024270856685570aac2e746238556380230bc7af0b9d175e3d78e008ba736246cf45b99b0e16e22cccd871b3d136626c85988017002c2cc45958b2a16622cbc4d90b2d166e00585968b1f16542cb45799c82174a1dfce41077d))))) (q (q (q (ReplayFast.packedGroup 6 0x49412d86790a7a029e4fe89b91af627dc6fc804b13e2241c2f08607045228cc3db833f0e720bbc10e805b06ee15ec1aa86fb0422029a092c9fd137212c402584c31299033e6b38b7909c62e3c4f8873f038e245402589031802130427b8597191a256c15185af076227e44fb82cf060e12c4208871908aa24346f389fb1af6385c6958df913e6305418680cf09060e0429e87c5053a0a9c14b86f708fa1bec6b785e10c0e08a439c812483fb15cc0fe42cf85ae0b3a186c30f13fa124c52f89fb133e119c38b42fd8dda1bc429541c7838e1162171c40f0c490b266268b8f038a028a135cd2b0a79099e1b385468097012c4fb41dd93fa267c2c582cc835312c418640a79ade0492025c0a703b2012a0d2c5710a85029e05381cd0095029e05385e7034a27c42f089fb11da27f4053804b03b628141f7858b08f506960d289fb0c91069625889fd014e267c18b804b03b611fc20982cd1371050e60a89f313e21cfc31940cf8f0a06f412d40a78096076405382d9102d029e4fb804b03b6075c0ec89fd1372075429984b10352345402582d903ae07644fe81cd03aa06940538c8d16f231340a18c611b4a2674695845918aa31ac27180c1056e256c45c8d670c76145413187ab07621c9425885331c2e0de438e847f1bce202c3f980550f8e033c0cf860283530b34209847e816727f41dd8538814f069402582d913e2029c0ed81d913fa26e40ee81d913fa07540eb83eb03b612c405980d50a6623b40e68a57133a265c4c98ab713f214e44e588c7119a06a433384a1147a060c02a856b05de0dcc32d83470a2605f422289e50d221d7c35041dd859a104c35b41a9859e053430041a58096076c0ec89fd039a26e405389f10bc21efc48385c50fa1029e4fb804b13e6075c0ea80a7148a103c2a340a796f2138c62685151a2a323413180c113e630540c882b712b61eac4f8804b03b60b640ec81cd03ae07544fe89b91a5622e46308c5518d61cfc3158b8f14da24cc3118d1d014e0b8c4838a45082614ec4ce87250a9e379c6b38d6f0ba60a0c2e285e11c2e0694133886d0fa106966d280ce828729142078546819f379c0538d6f1af6033c0568d8304920b22025c2d900961ba440b40b3800202cc3c841258b660da206bc2110189033e6958d7b0af6029c6b7833481670bbc250404b9af627c437481dd05b2049406980b3034a035c2978c4d16f230041328c55019e304c1e589731a2a3234630860313fa024c36989590f0a138c06082b712b634ac45c89f70a2a098c3d58623009636942b581a9063a203c1f8833b05fa03444fe89b90fc6385c4fb84b1191a1b841e081431bce0c9a0d4c9f111da1cb20d2c04b053e27dc25881a5063a047a0d2c9f1016623b4396411f882209ac20e847e819f035c02580cf13ed035e02589f313ee06a418a840f0a0d034e4ac87df098d033e16c812512b227c42b5869d0dc2033c0698323101604fc2ee8a44809702cc37489fd13e223b416c812512b215ac2f08a23120e2814406836d13ee323468a8b7909c60774626851504c603040928c0104ca0adc4ad87ab1a5622e44f8873f171e096c3118d1d0dd227f40598e17034a35ec6d282d912b215ac2a78de7023e27c40ee82d90dd227f409289f70166153c6f388ed1446323468a8b7909c6313428a82630182300413282b712b61eac69588b90e7e2e3c12d86231a3a385c54989cb138a17846bd8da5053a041c1bf81b70096154406b404b93e2379c6958d330e7e35ec68a8b7909c631340608265056e256c45c8c15009637e4327411f98c202642738c15014e1be42398725023d0db64f989b90126171419d87b70d961a7c1c5860f0f81047e3f983fa81af37e406b40b393e21ba44fe82d9024a25644fb811f13e602cc09289f10dd227f416c895913ee047c4f980a906da2334406846c816723b44ac856b13f202cc497823d0cfa1abc4488a1e88db26e4352833b07772adc26b436d920e27c44fb84b1062e1ba409289fd05b2256408f841113e623b42b5860102d222840a6838b059e0a4438c85ca859f0db4167411f8ad6212c2f089070776099c136885b137217141148291023e0ca21ddc6950b060eec31243359b06379c1fd80ad124a13f43b9423d93f2267428f41fd8c96284c2f8412593ee07f44f88a23063a0de437489fd03fa27c40ee827f066a20cc511880d063a0b642e585e3047a1f1430382290e7223b45028da5191a27c448385c50c8219344fe833b1372379c68a8d2b16f2138c62680c10e2a13dc4ad88b90a2a098c3d5873f171e385c4e589c505b237e4258847f082614ec4ce89931ace14941d88985097e35bc4aa8d331a3a262c48d8124866b07f454989f0848b0fe430441fd93ee099c286413983be00643f6824509f608040fe8139109902b62e98d8301590c9e6b3893315021c943f98df91a56029c06b8d6f1c0e38242e98d8308da28fc40285ce83bb27dc35186bd0cfe27c43d288ed0ad60cd42ac83f9096207744f887a511da15ac19a88290c2202a4511832709322a3a33fc67f0ab11af62f089f083bb0c7440683f1091218a40ee46a393e215642a789f28c930fe425886488cff0fe43044649862e11fa2f3c9fd13721c5c4f887d911da178430885c50c92153c4f987a50ad606843e4882913a21f8c05483270bce1d6c4a989cb0d45) (ReplayFast.packedGroup 6 0x1b41df806d13f60fe42c389f680db06544fc88e3015627f438b85a300da1fa44ac821713720772036c06d096627ec09783f907161cd452189f68717030c52189f685a716641c541f18bfa10ea0cac195015607c41f7831713ed07c60ca89fb10ba27da0cac06d015627f40ca81f0853b27f44cf87cb0bee17cc51a871f0d6907c614e828105a6246c2fe87ca832b0f1405589fd0e2e26e448385c5032a0fbc053831d122e246435688d90fa21f1403687cd011e07540f8838100be116a0cac9f713f60fe405589fd137218943b1831503290fbe05384130c490bd64fd8959012602a435a40cf971e30044c38857019d09ce275811e840b203435641e383c2078c2994195815627f438b806d0502023c281866704e60ccc3e28405026e21ac102815505e9033e5c788c9032a033a1e2c0bd054a01b41c043718d820d441b840a793fa26e40534099917214f4342817707521fcc00c809b01320a7a1dfc9fd1372014405343bb88be11841f18a3e876318a4363438b931a0e2a1d4c2d90fe624dc2cf829e873b24e4540836887330c9c27585d305b20b5a13fc27f10650e2e141829f919e185c14f437f83be0294174849c86e30aac14fc26b053e0ea21b7c26b05961d3c33a436d915627d411c4369818a0b5a1aac8cf04d50d3e117859a868f24842cd433f8322248219ac2cf124108e6381823914c224ca174c1df0032244a083cd7b020d0ace06285d30a360ba2083c1070ba6360c159432d9156134a193c4eb15290c4e28d816a861b192c3224307805200ba174cd67126d0b5e40282b50b9a099c16b80088593382c16442db8f7e171451d85e50d1e0d8a16ccd7b03890b5e467826b07d9028e62680a304b507f62b281fc8323138c0c88458859f29645298a6e859738444f342c99c2213c214fce0f077d0a5e707855a84d7383c4f342679c2e1572108ce170af1080e70b834e83eb142c2dc41c58b6216e20bbc3b10b7105d62d885b282d716c42db4143927a13da08fc57d0ff904262be8d70820f25546b840d78826120206ac60913ed028e05181c4819f29b444f40ad82ee05d2051c1c7141d00c6018840d009627dc18484b108fd026606b8804812b00bc26d81f504e100c601889fd139e00c416c874280c7113c03b8390806300c44fb405b90ee1962018c04b006224344fd403180b627f4031809313e200c440d85e10339016e06788d1118e233402589fd06121c8c03180930962028c208890d1bce27c4018881b13962714473899d13721cfc2e287bf08d2169c0be858b00021f8429d85fb0e32155404a81db0d260bbc02d89f111ce07044478865091e0b2a02dcd65087a02641f5834300b60424323878305b6183204ccb7900961c8c600826509c624546468c4d095e0adc4ad85af076234ac2978c551c2e27c45c7845505920b5c29e821080c7012c4fe80cf061227c4018881b139627144ce89b913e6297c28380990a761ca448385e113b2012c18489f111ce17842d389070b8a12c4462890d04061dec114839d0c821934056890d00c60702056c16b0d061514256406390be0c4a018c04b006224344fd403193fa26e46468df900962de427180311b4a385c48683090962379c3918c0104ca24542cb8063013227cc609852f079624f427b895b0546028c62687850b5a35ec0568a4b09c2180c630829f0962012c18481cd023d028e4fe89b90096029c4a640998612141c207826680c72de4271804b13fa033c01883090e46300413289150b2e24346f38e17139627146d28d67191a37e44f88b8f08aa1cfc2e285e1141e13dc4ad82a300c614bc4d3869f0b5e15d40db83b101aa028c13584bf1ade1bec4ac856b06de026460981070daa1b6c3b4406396f2138c02589fd019e00c418487231802099448a89f10e7e2e3c22a8a0f09ee165c646895b054624346f38e17139627146d28d67137237e44f98c1514be029c051826b0b5a35ec03140d593fa26e438b87d903b9018e6b383b10e4a02b41b78c2908d61c340318660814f27f438b87d2806327e40258307078a029c06a83eb0ff20dc438e86b710160154018832d05f5029e5bc84e3052e313406089f900960c1c6b38c8d13e22e3c39f81c7095e0adc4ad8e171206243425882cf04b6379c20885ad0e320ec40a187bf0a5e34ac29e82d7014d050e02589f9059e0c1c25884110e32359c6468b7909c60a5c62680c1171e27c439f81c7056e256c257890304b616b41d8890d1bce385c4f983810f8a0a746308d2b028614f405342d79802313433c82e918c2304c2f58668815b359c1d88d2b0a7a16e43f986fb0d5235bc7038e090cee360c1cc80ac852f27f44cf8717009626e4258853b1299033e4fb80cf05b212c44fe899d00961dc44a6412593fa268c38b8416819f033c54989f0819f033c06a89f900960f1418789f707d6262425882cf06e210440bd871d00aa00c419682fa819f359c4fc8c8d00962de427189f1171e1cfc0e389150b2e27dc69583071c2e240c48684b1059e30044fd8de70822130438c84f712b60a8c2d783b1019e14bc09282970096240c06789f113ee24344c189fa852f313412d81cd0a7a1a5460982e904231efc05341258096240c0678d6716f2138c5c789f10e7e071c48a8c01098213dc2cb8c8d12b60a8c2d783b113ee24346f389fb1c2e0c1c6958c610f7e)) (q (ReplayFast.packedGroup 6 0x158c35a85c1024503560b789cf00da27cc02980b907f203540ba85690caa0a441dc80bd0bfa241c2b981b282eb05bc0c0817393721eda0b7c9fd00a625640b780b913fa079446b416f93f226bc47187e9131e27dc18e83e682bb15a44f7412382ca05bc443411992b201b44f981810ad205e409180bd022317f43df8228817301b44f980b90e2e04444dc85bc822301b405c89f300a6024c4cf895902ea070c08c817300a602e40e1806d13e615a44dc8093139e057405e8123022227da0b9c0a7082615a403689f301261c5c4cf868905ea241c3df85c5051a15cc2ff85f3115a023c1148a190e6602f432a82850ede03a40b9819f090907461ff82f4823301b44f986ef0ad226e438b899f139627144ac8689120a035436386b3023201b44f9856913721c5c4cf890501aa1954148809300da27cc4dc89cf02ba27dc08888328233029c0ee89230b861f8c08c82131071070e0c080b913721eda0bac9f90bb6135447187e90db9059e3df81c28173014c4ac89fd02ea01b405c89fd081a27cc0e887870b7a28ec0b389f683a327cc01781d113fa059c4fb41d184da0a04025417593f226bc47187e9131e27dc18e83e682cf07ac0f68a10817327f4036805312b227cc05c80bd02ce027c2b48179024604444fb416793fa10340c087b7147607b40f58a1113ed048e0f7865514f50446258840d03da07ac52140b993fa01b44f9840d0b8a1efc48380b911760d8c51d89f703da07ac2588a42817301b402981111af6059c6b38c13171e0cd452c8a9713fa27cc20685c50f7e241c6f3851d18c2256468a8da501721ce41e781231826002c2d58df913fa27cc646802f12b603b445581d903de0efa0b3c5c513e61efc48389590d1226bc47187e90172059c29b411193fa014c4ac868900da27cc200811100a601b44f9817513ed04464fc85db135e04420bac9fd09da100425883c1090e0c6c18a842f145e0aec0e88621081205542f24123920e27f454d82db13ee07b40f58a10817315a42b980b9115e20f2088c8e30fd207dc08885690dde03541d8405393f6048c029817503c60fe447189f70962079c0f8831d08fd079e03689f304560a041dc41e387f218244fb41758246014c4fd806d13e605d43bc8a9b139e1e241fc89f713fa18240f289fd11c60f7c0ce867b05be235c15f41b58b3e04ba0a8c4b107f20794276851109be0dd436f81e7080e108c0a8417593f6014c4fb812302ea268c38b89b9120a080c0f1417585fe27ea088c8e3101a1f744c740b1865a1162029c9fb00a627dc1fc860880a7014c03689f3024627144e581b480a7014c03681231bd227ec4fe84011aca27dc25880b1191a241c458847e81db1eac1ce40b193ee12c469583511bf2146c4fe84011a2a304c28e8c610016300410789f30a5e1f6c48a8a970b5636944ad87ab016207a416b8d7b018902c668a8c01041e304c4f9852f0fb6245454b895b117226140ef80b107962dec511831d08fd014e4fd83511bf2048c28d8d7b044227f420084ed050e3004107806d182627cc29787db122a2a5c28e8c6111c637a468a8da513ee34ac183840706f21264246831d06360c540e88a3709b628ec53d83870706143c28480531536266c358877f113a186c08880ed0f0e26f2076c499113203b40b4405393fa074400585ab191a0b4c029895b11561fb43d588b90d0a05d40968368844301b44f989cb138a048c0dac5a313721c5c471866f120e17141f886cb0fc61f740da412393ee048c4fc89fb044227f420085a0851b288c14683f084fb073c1994221939e048c4fd89b907f2080c258806d13e61efc2e2890714660bbc510846107c60fa41b185fd0d01080e110821f074e1b8a0f1c37903c61f32091c9f7040627ec4fe840113f213b409184dd14760dd40f58a10824701b410189fd13f622d44f98d7b080227e42768379080e0c6c18a8499145e074415d83ab0246266c38885bd04461edc13e8408865b288c5bd427d827e2522091c9fd13f227ec200837906360c540e883ab0a120a1c203848d0a1e048c18e83511a2a01b4609851d18c2002c45a8c01041e27cc29787db122a2a5c2d58d671bd23694646895b0f560b4c4558a8102ee0cb4419827d018a37e416b432d841e1f6c48a8a9712b634544d58d6715021474630800b0b561eac6d28b8f144637e45bd82510731080e4fb832d12ee01b44f9871713f627e44e785bd1af60d446fc8d1518261474630800b191a098c45a8c01041e14bc3ed8915152e256c3d584011ace37a46d28379080e0c7418d83150932123416981d111561f3454087c502ee18643f988750b9a0eec41982a904fa031440288cf04d6080c004838f1c1619d43b98d83126e34ac342415d8e2e272c4e287bf0b8a241c32188ad14660d8c08c88cb11761ab40ae863c87771c5c4e589c50b8a241c4568a3306c6046445d84b6865b27dc0368c13139e32344e589c51ace27ec4f9824507f212c46008d150a3a31840058263041e14bc3ed8915152e256c3d589fb06a237e44dc87170b7a35ec6f48da50f7e17942e28907115a28cc0aa834102320bbc22985690a920eec5bd8939079604bc498832c877f296460989f3180214bc4c38930871727cc3df87170e6e22b2169c20f0fb624c44c382810cce20cc5c74195900a04be3f9829e8157360c169406d8156) (q (ReplayFast.packedGroup 6 0x241c17e899d13f627dc1ae885d191a08545c7863710320b3c5bd82b7095e096c4ad85ad1a56259c19a81d118c21bdc47f893b02f205ac486881916f6369468a823b021223dc0a8433590ba17f429842fd86420bf442889b909ae1ca4395824685bf26e416f432183aa075c4dc84d113ee12e452143079852309c48583f485eb129418381db03b227f417a430793ee0d7442883070bfa1d02183c9070a610bf639382f59372135a10ac28104290b7e19d84d685b727f44dc85390436149a16cc04f189a2e3c1678627039e24cc0de80ce8487313412140b983821edc17e80b885a7241c2b985c50c8d0b2e0088015002e07d44fb42c9802e005400881f513ed03e630380f8857f24cc45581c309cd0aee006801513610a762fe85f904d90a6e2fe878b04d905562e28154852f1f143dc87cc85231f143dd87cc851f17f42fc8740851b0a043908880850b1fec39e42738502032c1da80e6848724dc1bf8160847f27e42748697112a19ac2a684a50ce108ae12083e507ed088e3de89f6844309b41ae89f6843727f44dc87b0843317f42fc827081ab09cc06a421389621042101c9f7096227e40ea820310a20a04471841104da0c740f842038026003c40589fd13f227dc25886b708220c744e7894083ff27f44ce85ee83f327f439389b9139e02ca0fbc22308a507d64058110809f002c01840418082013a0f6c6670f3a05ea0f5c35906b6090a04cc0f313e6304c297809883cf23b419041e581820adc2ec88470fb506ce0d989f883c7113446d80e683c3002c0ea8a50809f013c0fc411382260f5407841dd939e28920e8c1cd0e11073e5c78c4d047222ac25581c3849221220dac1d511e106ce4fd87e90c3d06961328627001631320d0c4d90b2e147462680c0833f27ec0dd86bb047d0656047828f0a0207fa0c9c5ed13e105b6467816c82df261449b816e830b0d44135416f85b2174c0b74179927604b4494811e82eb031440288cf04d60fb400482970b9a1fcc16c870703e903fe60980ff13e505b614b8675059205b20b7c7f3100a1734467826704d605b61f6800882c324ec0abc327125224da0a9c5f91139002e00589f7062e12c40a983c082ab196c1a0415393ee002c4fd87bd0d6e27f4209871713721f4a07bc0f701e102fe15e80be82a3201404a406d8ca6064a005c00b00da27dc18483e6828722e4342812480db01b400589f7121a27ec38b899f0286104c4dc82cc8287002c258830908fd049e0db86650e7104966bd812d05660b640ca41239aca26144fc8313126e04bc28d8584812b37e404a411980aa0c4207fcc01151102e64f987bf0aae157a04ec2cb1bf219d2036c9f700160c244fe83e68017002c03689f9024a27dc258840d013a0c7423f409d80da002c4a089f88133261c11c406d813a08dc036408b8bfa1f2a036c00b00da022c3e585fd14b901b604e87170116002c04e806d13e602a405c80ff13f627dc6bd845d1a5634546468c131802083c29787db15262dec1e589210286256c1a382630f560d446f48df91b4a04645c78099013a002c05c89a3082d02666b3809902ae05cc4a8411987d2022a07fc7cb0be6267c34489590b1628d414e851910ee0fe43c887df0f36049a05cc09d001601b44f9808b0a2202e40a889f681731f2c2f980a9120e06844fd899f0d1225642c587650d6a05b438f86af0cb210cc0ae818113ee16ec4db871f0d5e0f1c344840d06d6237c177894511160d2c3d086ed0f6a03fa045c0b9013a1c5c03689f3137216f400584c90f9619bc483809f0bca1efc2f983f111b6055412389f70232171448384b10d1614141a082ef0eee000c22984cd011611d208cc38b09ad02e604e800b13f6267c20589171232027a053c31d0dfd027603689f3013a002c35887930e5d027e4838630813b01b44f9802f13fa0a040ec826c812b27ec6f48351025d016e0ed878703dd014e4d3866f0d59002e4fb809f012a02e4029899f0016028404e895900da27cc054805b00da27cc054809f012a014c005841312ea162c4ee82ef14d2253c1f1405b82a61a1c02d80a712ee103424a89dc81ab13ac19382d9036902e64fb806d012a002c02989f3013e0fe44cf80a901720fe44ba858b13ba0bbc5348425080d02e605c805b030a12c41fc81cf0a6611fa05cc9590f221f7c177829b14d1016e02d817c812b002c029809f12b227f40f280b911ae27e44d788e30fd217a404a8a390e0102564fe81e5081a144403689f3012a27dc10f845081730bfc005c09f00da27cc347800b13721792005c06d13e6027c0298df907c6304c1248c61001619dc4ac852f1a2a36944fe899b191a00bc13180d51802260c1078b7b0c3a0cfc1e58a9712621e54455811900da027c4fe89f3081a02e208cc9f91aca176c4d788e30fd2146c1ec82170b12048c347875710fe21f44ef874b0f8a1cc408c4123834a24746f38d7b01d904663c1885481ab07640f740b98d1e17940ec8a3a813f05bc03689f300a61a244cf80b9013e074205cc053017205bc04f899f0bea01b44f980a907fe162c053815113ed027e0b789cf0172014c06a809e822312c4521409f80da27cc2b4809f0232296c0f082190436048c52e869b0221048e03689f30caa0a441dc845b14d627da06ac05302de03544cf89590d1206043f28a1702c214dc4ba89190712) (ReplayFast.packedGroup 6 0x23bc4768334846316d40ed823b016500de4fc808f071e1dc437584a5006d065621481950461018e4fc82dd05d6018a075c503005603ac2ea827682db20140b642bb8b9a0d5400442678c4e0db2108c98502de0ea2009c013057503b6140800b114500260048267042102be05780ec878b229c29189fc839f06440e742d7815e0b5a169c7bf05a507061c781c113f907b600581ec866b109c4f8406f866a01bc4fe408b8196022a146c1cd051907c606581f082e705cc4fe43bf815e18121ddc51110050ee6140868c836b002c0da40878016021a1dbc00b0f4501f60eb807c876b0764057846282af055c4fb417982f227da0b0c16113ed022600580888763002c38543ab80161f9a1cec00b189a03041178a7318250e5615b84af14cd07de0fb84568133300404c40a3982627cc25580a280130e540044399982a013c39d4397982a013c626822e8017002c01843958ace02bc1f64101820227f20b6c0af02d90b7e16f89fc847b08f44fe415582aa27f2121c24313f90e3e4dc89fc82eb02bc0ba416f815e05ba133c0af04cd0e2e4e789fc871314144fe43878cde27f217fc0af05fd0dce1b989fc8707152c4fe436b815e23e21b4c6bb13f900be057802e86b313444fe434b815e128a1a3c0af07550d064f689fc867f02bc272433b925e27f219ac8fb13f908de11b89fc864302bc2a94093812627f218cc79113f90ab615689fc860f190c4fe4305860a27f2112c22513f90bf619d89fc85f302bc26d42f5922e27f216dc99513f90b364cc89fc859325f44fe42c592d627f214ec72913f90a6e39589fc852324644fe428b956e27f2142c9cb13f909f64e289fc84ef140c21a421b9af6146c49a40af815e086c13b87271372068a13bc1d9043602bc4dc85c5120e09dc4c08031052e0a3c3e8427783b2088c018808b0e81086e01888270435019e033839500e601a417c421b844600c44f980af1372086c05e85fd0116269c4c087bf120e190c2b983288437086c018828103b209b213ac66f10f5086e1118236834717e40d1419b8336121a0e9c56d0ad603a207dc069072102be206851113ee088c13781d3043627e448887cf04ea14d414087e7050a04fc483829d13e60a4411b833304fa061c4fd89590f9602a44b6897f1302150435a85ff0b8225c407d80af0f5109d64fb804b06121034258847e84df002c018421b93ee086a12dc9070cc9090e04986ad134d086e10d831d07cd0556483805313720cec3df857302a908f648381548437241c111821b05020764471894111b20a6a10dc77513e106f63cc86c28347171c44e40fd8bf203f40ed885081fb03f44dc822313f9051e14083b881fb27dc46882230a72104c35b40d793e614bc600820f0c3a304c11c86f5079503463428242815735ec28d80aa819300c406b822310a227f44dc81d503ae0c7c06488d102d6134434c89fa8193035c018885103aa075c18f822313fa219c4dc80cb123e18b43e289030e3a126424b89fb0d7602cc45e88c7119a0b2452381830d4e03244fc8443047a24bc3f4899d01fa051c09480d10b15032601d828107921a34064863e81af088c4fe89cf0346205c10d89fb092e035a0d1c31713ed03c6078865101cd0326064803b0516023c4e987d48187075c0ea89f9011e0f6c1618a1d0cce116c35c892a806b1fac0de8a54802f005c29789f2802f005c1378031006a0a0406189cf0b96096c0ea81a30a6627da0d1c03500620a0406185df1372172c0ec80170826273c29382cd0e1a309c1c081a3138a21b41e089fb13260c1c0aa426f881a27f2061c031002e031c061880a802f005c13789fd044622fc13a826f13fa1c346148c270e0a08840184275837227e2137c035139e005e00b800f04b629144fb40178e1a30a4613870500620a04137801703aa291c13688bf04ea09bc0188017148e22fc01a8031050228943868c29184e1c140ea89b904da17f414b81f111660ca213ac275044227f213ac9f911c607c2137c25b148a27da12dc03100260aea12cc5cb13f907760ee89fc806b00d429789f2847726e44fe406f872e01bc12c416b83b205ac4fe41c18b16132a0b5c1db137202ca0a9c99313f904061628504806b00d420981bd0202076c0ec8538820300c40b58035120e309c08081bd18521c140a981c114662144147882e837b26e420689fc8203209c15289fd137227f420984d1037a14e201ac9070e1a00d44fc80311852309c382822113fa040405e82a5050226e411d82810bf218e413a83e902a908ee298859104ee21b40ed8154820330a461387050e1a00d44fc8031044227f40b5870f0dfa096c4dc85c50a0a05cc27a81010475096e29888dd1202032c475886d06320ca211dc5f90bfa0a040a8852710c108860ec882709e6241c147829714aa0ca20dec28104ea2684469416b93ee12e4406880f063a11fc1e984130d4905462fe85f904dd00d60188c27006a054420982db0b3a031c061840313f505460a8835d13ed05466138151037a032c1db816b070106f64fb8507063a250201ac1d9051e00d40ec82810832106c22d8220806b00d41ae89f6806b1f340d1847f006a27da0b5c1a308fd054617a816b02a2088c20688bf128105ae4fe81d908c6106420d833306ba27da0a8c04f050206f43868c29184e1c14210865d189a08bc5158a2d0642)))) (q (q (ReplayFast.packedGroup 6 0xfe6308627059e03845c7400380ea088c05380ed03b2037c4fc840d00ba26fc28880fb07e635ec01783991a2a09bc6268397182a2e3c16782b70b56000c12e87ab01a2241c3dc8df91ace00fc6f380af11a6283445b8677115627dc69589ab02dd03ee0d180a681db00c4017882713e50386017882713e501d601789f313ee0c24259840d08fd00a601789f30691000e0148913000600bc4f982490062037c4fc840d044100a601789f30446029c03a8021003a255c0ef8005004609bc06f8d67007e379c1cc8397182a31346d2862f005203444fb8d2b1af603844138281171e095c43685df0b8a0b3c10e8c6113b60adc31380ed04ba345415185af117224e44c280c51bf20b5a070c9f700960c241758023005e27cc05389f7097200840258907057203441a680dd07b9034605381d9051e064a03ac021003a255c0ef802301be359c4fc80a7007e379c0178399072e30544f9822304de31346d2862f0bf21ee42e2803101c230044fb8d2b13b603b468a8263083e35ec49c87f300ea23b45bd819107960adc4ad88b9130a0314402861706d60024630826b01a2131203ac223014e241c03a841481c3037c4fc803104de038427989f7081a03ec3f7834a80eb27dc17580a7081a17143dc802f13e617e44ed84b9063a0fcc1bb807503ed03ee01789f30972037c4fc8375148503b64fb80df13f2023c010802309e600bc4f983db05ba0c2407d834c81bf27dc053802f06ba27ca053c02f13e60764053804b0e82004c063844b117e037c47181f081bf37e40538223005e27cc025801304de07643a080c7089622fc08a8c4d1102318431387cd0f8a17f44138b8f13ee0e646468d1504c60e5c15b895b0f56005c01f8de7182a02bc6d289f91ace03b41a383bf1af626fc07089070b8a08a40b28a2318020ca410e8b7b130e037c33b88570af634ac1e989ab0a7a18d417f85d3075a1fcc0b6411583b2005c0178c1513e61f6c1678a73017a2e3a053c02f069227ca01fc02f13e600fc025848b13ed00fe01f811513f20764053403f93ee00bc4f984b90802003c0068a42807700ec01f804a822b00bc4f981150096122c4fb411593ee100401789f3022a00bc1ae89f2822b076445f874111c607c2089c9f91aca2a041e3410f9af60aca053c2810802029a07ac313051103c640280e9856a0dba06fc26f189a08e41e58c13051a209c13340a784de023c4788320805300a464640918c960b4a01ac127036e1852017c031006a0a040ec802f04d9017611189b513d100d64fb803506120f9a01ac223014e00a40488821006a012c14081d904de13cc04783ab12f6017406f85290922065c078840d02420cfc36b40df93ee103420340a793f2029c0dc4091806a0d843c4877f0f0e1de402582810052076454d80af04de256404883ab12f604fc36481bd064615b407480df06d6024206fc15d021e269c2e2824b0d9e1d42048c0af06c21de43c4895910aa088c01a89070efe012c140802903b227344e48a9b04de27e444988e307fa06e426a843f094a024407a81fb008e282c09f80050d9206f419183530ada2054077811b031900d6025853506c21e243bc804b050200a40ec8223139a2724057826f0226256442a8115022602bc1b087790f12256442a878700960a0401481d904de13cc04783ab12f604fc0de83230ada28a407480df000a00d44a4411593f2224c47183fd09aa10fc252809103f604fc36481bd06461bc437687a706a615b416380ef102a0452089c02910420aa40ec827b00960a04137840d067e0d94047829301c20efc224803b02250d96053837f13f10d8611189e885670acc27e80c4832b023c1b0836503be00640ca436f92c217441b7800882ef24e40bb862f150220dc455437f844606e21b6c09911562e3c313853518c10bfe31d817684ff187452c820f171e09fc6004267971e318431382be82eb278c31d409d8d82175c04e80088173129c13540af815e27ec16889f6815f099c6b289f902ea088c13789fb006237a46268da51a2a238c1bf80b9191a07642008d7b06da146c60082ff041e318406081a104c60ed430e82b71bf2256c1a880ae876b09b445f81f085ff0bfc4fd40b993f6099c4fc89f7116a0bfc05c437f84460dfc5bd826713f20f3a1bfc9fb05fe0db413389f913f602e4630826f189a300413286270062323402782bf1826209c5c740b98446100427781d914aa241c2e289e9037222243c689c9139a1de43c48787063a27cc05c85c709760ff21b6c9c313f5099e4fd840109de099c1da416d8b9a05b2133c1d906ea27ec018826f011e05d447889f713f610040884175850200c2068cc4d0c4e0db4068416f84463694342890f02de13f40ba411f989a04b41bf811e838f294c06082b70bb2070c0e3404f809e313413340cf98c2313406783de8483318460989f3152e176433987da845708ac1e1824087bf2e3c2bd81c30ded0f660e6873c830b37a44fd86c10d9a061400443d3989a08e406843cf8eea029a085c10b15150f1e28d865e85f304b4189423f9a82204c6a08811047d07a628d81e88243076428782f8821f043c09085288753002433b826a86ab20142c982ba866b03246d242bb9bd227ec6fc835105750a266b38d7b02ed099e60082650796099a12fc60b04bd06d614081b484ef26ec51f82888477) (ReplayFast.packedGroup 6 0x34ac01080c5130a22e44ad85d9048207ac33140219af6359c00e862f006e3454010803d00ee30040ec8c8d18c2083c0d08263083e24e46d28805056a00c40ec80bd008a0a941c04045806e0074317803d00ee35ec02780310012019c0bd8001007a076405e828d02d602cc1c080ed0c520112027cde9003a304c630800b189a3004107861d0c4e013c6d281df1a2a359c6958685126e360c3b9828a80f727cc152838080e727ec6f3816b01660e7410a80fb01da163c1f882630162189c54b895b0f5605dc69588b9130a0314402806f804200744ab8df9025d01a601889f9001608c409e4067806227e40058503006e0074317803d00ee07646468da51af6077c0028d151ace02f4626801718c2075c3c0839d042a30042c78c13041e098c3ed82410c4e256c02787ab02ee2a040628805056a34ac34289371b061dcc6fc836e801300c401e89f900ce00c40088183001a00f403b89f9011e0a04146823706fa05140348031001a004401b801d0c5e00f403b823706fa072c0ec80d7191a36946bd81df004234546b389f9017a002c6268c61050e11c4170800913f20e9413d40098e8a0f544fb8d2b096a0c6c02a8c010176083c07181a101822dec1318265083e2a5c49c895b117226140628805056a01ec2d28009054a0e02034c9fb02d602cc07681c103ee27dc25a814080cf01a4018818313f2023c14680b301f603b41f881c1094a01bc4fb879b075e0154033406993f6140c1cd807300d227dc18d805506ed002601881d9191a300463081a511561a140058c4d041e03041328a9712b622e44c280c5100a180c2bd8925001101ee018801d017a01ec246835b08de12a41c0818f054a072203bc03113f20a341e4808503aa05ac12b89fb050e0b843a28149073e0e8c03b82bd086e12340ec8080810b00c405e828103b209b2040c0d901ae239201ec03d04fa00c405e828104d901e601889f9062e02fa022c03109620bac4ac829913e6008400e800b13f2023c14088970a4202dc23a813f02ba092c229896f02b201e4127815a807b09f401880bd008a0e0414c80d7144a323401b8d151ace00f401880bd008a0e0414c8a2513e60a0406b8183006e27e4047828d010200c425a89f68103256404980811b4a0f2446688bd118e292441d8841029a1f7c439817d0b8609ac44482ef03620c0c1c885010455020600e8d7b191a00140058c4d182608bc600820f0482256c68a8d6718c21874313804f15020d3c13187ab02ee075c0ea81df13ee14cc1bc80851a561a1201ec9fb007a00c44fc82e1050e075c0ea83c9063e1d141e08081074100f66d2803d096a27da01ec01d00163134609834f04c608bc6bd800518c2300410782410c3a256c31387ab02ee013c540803c810312a44fb40458cce0b2a01ec62f1af603141aa4037949600c407b810d008a30041078339067a0c941988043007a36944fc83db0016023c05e8281051a0b0423c891304a600dc01881d9191a31840d0800b189a03042ec895b044e16bc6b385771af624e469589f907b6077430e8627115614f406281610a06023413d403782d602cc040803682c320144fb8de7045a12c406e84411bf2381c09740f78062043419c833d01ee27e41ed808f017a0a044fd850302c200c44fc83db13f61d140ec80bd050201dc21b840303ae09b20b0c479011a09ea086c03113f20f6c0478281017a04345258478810302040a9816481ef05844fb403d806227e41ed808f017a0a040ec8251062200f407b80d884a300c40ec81f9061e27e405e87ad099d07e601881d510a1035e01880bd05520e02027c9f303b232340058c4d18c222ac02780d711fe02445bd41c383b232340058c4d069e089c2d7409d806215ec0e18250810b379c6b38d7b056624dc4028d83056a027410981f50ee601343174053810a15d402941d983b227ec0fc40b99bce27ec6bd810f100a027446782770ba20ea2004c157075a160415582b1017200220ecc1d9052227da149c04707090a4618b837882c300c4496403f806200fc1f44107859626b2074c9251ace058449d85d3075a041c074408d93f202345274037800600da118c003046109d6001827513f907e600181f88203000c080406f800601ba0e0c0030381080e001820283ff000c0ff428f80060b7a11ec0030479055600181548157000c05542438006090a146c003071d077600181dc812b000c04a40d580060352092c0030249048e00181228287000c0a140538006014c4fe412f800604ba145c00306e10a16001829e82e7000c0b940b3800602ca13ec003071509ee001838884df000c1c3426b80060dca133c0030705097600186a484b3000c1b4425780060d62124c003078908de001837a844b000c233422380060d02110c003067507de001888d13f9076600182368127000c04941bd80061dc20dcc00304b1068e0018318832f000c156419380060c1a0c8c00306090636001849b13f905be0018a1482db000c112416580060bf20a9c00305e9049e00182da8243000c166411b80060b2208ac003058903ee001829c81db000c14d40e18006054a06fc00305210346001828a815f000c40340a7800614ea03ac0030a71017600182848097000c13e403f80060bca017c00309ad00a60ed81cd0e8d000e014800304de00bc60a8c4d009600fc06f836b13f1)) (q (ReplayFast.packedGroup 6 0x3454630800b189a001441b859503b2323413180bd00920e742ec895b0f560a0413882a505520a64004801f003600b469588b903de00dc03080310016001441b81d9191a003c68a80bd0502012413882a5001201640f7803718c20e742ec895b1a5622e44fb831d005a27e44718c4d0b2a098c3d5801f0036062c4ab822110ea37e40378039024501864fd8de908e213e427f87ed1bf2048a02cc00f005a27e44718005031601644ac804480b300c405e8281009201640ec8271054a00b44fc800f1a2a31840058c4d000a20dc2ca8c8d04c60e742ec895b0f56359400b8c131802083c3ed862711562a040f4803705520a6400489fb1bd213e427f87f30fda24dc2e988050436061202cc03103b202f402481ee809f09544e3402d8062001400d801f0012002c28184fb03b202f4140804904e20a6415485010fda379c0078d1518c2313441b8595191a098c1ce85d912b61eac15281ef006e09fc31388ab135604b40164049809227da011cdf9004501261468009094a076c053841303ae0754088403993aa379a01bcc6100163134600820f0c3a189c4558d2b0d0900b66bd8df9038a043c011c80512ae04ba007c9f7001e24344fd400f806227dc258800f13f2023c1848119000a00e40ec80bd05020a343df802d04e2076c333806f00020bb411e80930d5a0374048832a801f00c40ec803713ee0c2408c8005007232340058837031602f4626828118c2003c011857b0c062dec258802d04e2199c17680dd03fa0402016c9f709620c2414683a70215008e4fb890d006200144fb81d9191a002c41b8c61189a046400780371802083c30e8627115634ac609822f0bb2256c4b381791276165415185af0036007c4ab8de71bf200c41ab82f9023204940558da502ae07e438d8d64804307540994009806200240ec8c8d18c2002c6268005106e165400f801b1af6146c02489fb1bd2013c6b280611a2a098c6fc84391802083c06085d912b616bc49c80231b4a00b445586270042077430e403993e61e5c1528059007206b2011c0050036007c2388d2b13ee0764646800b106e008c0c58c4d002e3184064884b1802304c10781e50fb6256c31388b9115618ec34280ab126e026c0804061809227ec48689f6809300c44fb8259009101566fc890d1bce0a12024c031001202bc002800b05020a3402381db03aa075c05384130221002601881d9191a31840058c4d000a20dc2ca80bd0502005c14689f91ace023c023804903b607540eb8e0700ce27ec6f3803702d627cc609805d009608bc2ec895b054601a44fb85330012300410787db0c4e22ac2d68d2b0a7a0a2402a8031000a0a0400589f9011e011c0eb81d50a6604641ed8337065e199c1c980610962037202acd150d0a043c141807300aa28f405d856d1bf20a144028da507d622f446388cd0a26196c4fb82fb11e61b94429884f13f61a3c095849e80e7075c0ea8667081e0442037c4b1090501a601880050502002c4fc808f008e075c0ea89f70a661c72033c031000a0a0400589f9011e011c0ea83f903ae04444fb404f8062002c0028281011e011c0eb81d507f204444fb4045815e1fa44c74037806202f41528380804b00c4140800b085e10ac0fd40159a5627dc68a80a10cda15fa002c03103b2001405e8025136200544fb402d9af63594089893906a9003e0ec8106801b15843e5826f0409001601889f702320c6c02a80bb0ada003c0068005051a00b42588809148500b647187dd101a06a441d4011851a07fa002c031017a0a044fc808f000a0b040f38010804300c463081a515262dea00ec03113f2023c140850300d2021c0f64011806200846d281d9191a007400282c1006e34546b389f9017a002c6268281051a318451289f3182608bc012804f005a09b451e817f122618bc0ed81890bb2256c00885c3025221d46fc80311af602f4016862f03b232340058c4d144a304c1a782630f5624e40068025002e27dc69588f30dce22e46f38c01130a1fcc10780b90fb60db43424011806235ec0ec8a2513e600444068274802300c40ec8a25017a00440c1800d004a011412689f6808b00c40ec8c8d00163134609822f18c217644ad8d150162189c4558a81018a0d3c13187ab1272369440282b513e60a040e9803d008a15ec1938d830ee60612027c03103b226c4165404580163134630832d0c0500f60498959060205f2012c031050207541364015802a07d2010c1d903f20084008807913ed00860188005058227e404783c9077207640fc801d0042009414689f707d612c41a182ef1465008601883c9011e02f40bd82bd0d5601f408183bc803b0c74010801d062e27da00ec03113f2023c00282c1050202f400e80ef004e27dc18a8667037100862b0831713ed007618e872c801300c4165824c800b00c40ef801d006e345400589f9011e359c05e8c4d051a31846bd862f007a01dc6d281d9191a00140c381d5036a0e7410a89fb1bce163c059826301da0fc40588627152e256c3d581771a5622e44c280c5100a01ba002c031006e0074317803d00ee07646468da51af6077c68a800b1ace02f4626828d18c201cc4fb8031001200f40ec80bd00ce05ec034807b00620024033817b05ce14cc4fc8287006e007431781d901ae32346bd81df000a34546b3800b189a3184600820f0182) (q (ReplayFast.packedGroup 6 0xbc2528de904ae17f46d2828111360d1460081a5057e26ac00680310012004400285f303b617dc146800f03aa075c0ec8c8d001631346308b8f0bc22dec0e3895b02d627ec259801d1a2a226c60081a5057e26ac52981a105461eac1a88df91bd201d40178127048e048408b8d2b0d0a007c00c827a803f00246d2801e801b27e46b3808f01aa033c2e28c150fc61efc006813b005223bc2c686d10db2280c075401f824634fc6a085c9109e053c0b6401d85860bc2007c03100120764646800b189a31840028b8f0bc22dec0e3895b14a606841518011003e305416c85ad0bfa22ec46581d703aa076c6d289f71a561ffc28b85330972259c4fd8de7001e006c4628d67094a007468a8023118605ec06788010ada20ec4938e091bf20352011c2e30021007601881d703aa0074008401f80620a04008815103ae07540ed81a713ee1ffc299800f0036129400e8011001207540eb89f70a66145c4fd88bb0be6007c00888bb119617dc2f985fd100215b401e401f8cce000413a401d8186019453e401193ee004400e82d113f500764f98005003e000400e805302c9007600f8001000a00744fc89f3004601fc0aa4023851a27cc002805303fd007e00e89f9015e004418484b1003e076c00d401f8062007410181d9066500760188011061212c4208801d0002203422d80310012004418484b10822076400981f514461d5200ec9f3000a02a40aa40198012218c42c81bd02be0a3a00ac00903b232346d2801901360ba408e857b01a900464fb8d2b002227ec00f8d150012304c630800b189a00145c78a5903b2323452980c1152e256c0e18da5117209146008099130e1a1408f80f5078e0d52008c00513e602a40aa803113e6002c12c8959003e02bc47180a90f7e0a041468097101a054c00881db0046002400e804b0346007c4ac880d14c6058c02e8209000a27cc05480970022076c0698b7b11c616a40a9800103b232340058c4d171e294c0608a59152e256c68a802b13561fa40578c1318c2070c3df8da50066060432b889f095615ec275811f01ea37e4016803103b2323468a8005171e002c626801718c20054134402d8212174c07880310012068c4ac880d14c6058c002865711c616a4210804b00ba08240ed80d316f6002c12c8d1503b232346d28b8f189a0a0400b8c610ee607c44fb8d2b00b6013c600838d055e011c4dd402383660114290868f0ece17143a4401f8062001400489f3015234546098c61001631345c78a5903b2323452980c1152e256c0e18da5002e359c00f8289004600ac01681db02ca00040698b7b006e19b4379889f0af60c9c2e98805056a37e41b783ad04d2005600a8c0102620cca01bc9f30f7e00740118959005a046c08a80a902ca1f7c0198093006d00ce1468683127e17144ef402d8b8a00c4011828d13e6345400280090152007402e804b13f2359c00f8c1318c2002c6268b8f14b207646468a5301822a5c4ad81c30512024c015803302a6029c07084a50fbe2034000802d16f6256404787bf1b4a0a043a681291bf200dc33686f30ed61d8444f83b70af6075422d883f13ca34ac69f80e8806f25643ef8153101a025c00285fb030208a445d80b4806700140aa402d8062024c00280a901a605f42df856f0c261a7a015c03113e6024c4ac801d000a02a4630800b189a2e3c52c86270f7e304c0ec8c8d002e22ac0e78b7b01a615ac47685e102ca05f42df856f061a184c10e82e5118205a2011c005001631345c781d9191a27ec4fb8023048a0262011c00500562dec69585e113e602a401181651ace007c68a87bf0d0a00b42e98937120e064c05280f8805b0024002800b182631345c78a5903b2323452980c1152e256c0e18d67003e0a246d2835480570014004800b13f6304c6268b8f14b207646468a5301822a5c4ad81c31ace007c1448da506aa00c400b800518c2002c6268b8f14b2189c60981d9191a073c6b3801f1a2a174c19389f7048a033a011c031001627ec0048c1318c231340028b8f14b2189c0ec8c8d14a6030454b895b0386359c00f82891a2a005c40680230ba6288c5bd81cf064e27dc12280ce804700246d28354803f34540ec8c8d000a2e3c52c801e803b00c4002800913e602a468a8c1318c2002c6268b8f14b2189c0ec8c8d14a6030454b895b0386369400b801d03b603ec0768165048e0fc400089f91ace158435f88ed16f6073c54082890072300407f802d0ba6201404a80310012158447689f90d7e002c0478281051a05bc12486eb03e6008c04580308047079c01580330526008c2188745074a09ea00ec03100120a3403a80b3082627ec01b8497090a25042b089f9003a031c11d403793e60024146802f006e21a40064037851a02cc004803715262dea011c0091b4a379c01140398062002c0478281051a23a44fd816f0492066409a89ea806f00c468a8005171e002c626800903b2323404c8a530182296454b895b150226ac63080ff1802304c31381c31b4a033c01684eb0ba603d41aa402d806200145c7800b002e31840e7809d064d007e69589f7001631340028b8f14a603046308627152e05d2007c3c1001e27ea00dc28d01ca029a007c28d015e0f44053400980620014065886d051a076407e890710de076c3a040058062076402480051b4a2142002c031001e) (ReplayFast.packedGroup 6 0x13ee001c000890d13f500060008009001d00060018031000e00144fb81d9096200fc14083d9061227cc00082ed00de0cbc0d58242801327dc00383090425001e001803103b227dc0e6800d062a001c4388332800f000c0188009000a076414081cd13ee00343e68011000e32340058c4d07b2304c117803f171e0b3c15b895b1a56345404c8395002627ec6f387c5062e36944f9804b00ba241c01a8df90285004e00680030062076414081cd13ee1f3418d800b041a087c29080830a66100c0df4011800600c44fc88e303b2003418e81f1028d003600689f70425003e001803103b2116c0a3400d800600c40ec81cd05960cca004c003006207642fe8146800b00c400489f9000a003407e89071055003600489f9000a2502004c031000a00242fe80cb10890026018800303b2002c0e68281001227ec138820d03a227cc1f4828d0dd602cc06f81530d5a05942ba89a6801300c4001800b011e07341408521041a000c01881d9050200140e682710bfa032c4224005800a12c44fb400580620c74004800d000600c40ec8d7b000a34540458009001e146c0448d2b191a002c62681cd073a0fa45c7828103a2304c16782b712b622e41ca827113ee00446b2823f127226141e380130d0a026419a8354802737a41e382831aca146c6bd89371b06263415d400d84b20032008c0030062002c0e68281011e1484106400f8062000c00581cd050209c44fc808f0a420832006c03100060734140800b016e00942444009901a203c4fd828f01a20972003c03100060a0400581cd08ee0a8414a81950a021fb2002c031000635ec69589f703b2002c62681cd050232341f48b8f120e294c0608005079a0f841eb83db04c236944fc8d650bfa17cc2f082190a3607445bd8295054229641ca82b71272256c00380c50a7a091c051822302e611744a84007900a164c2328054800b001401889f7121a09644fd4005800a000c01889f703b224344fd831d039a0a04407880d103e20940458271000e000c01881d90502022c0e889f307d2241c20980df02de1224356887912e20cf41394007800e129405783b7000627e44fb8233046a10a410582070e2601c4031806b076612940c68105013d001e018800300160734140842d0776089429f813f01b60ec410088830852081c1af400593ee24344fd803100860a04045825901ce2a4c001803103b20734428400393ee00c4008800313f6076400582810026145c0ea8137080a225c4fc88e30769000e01881d9002e37e4018800b189a00145c78a53018207646468023005227dc00c8c0101e60e54001801b015e359c0078d2b00220c2c68a868501c2031c436804d00ae2a5c4ad89670972012c02e801f1bce096463080091a7e35040ef80a5002a14944a884e7015a00340038b7a801b00c42e480a5001a00440028281001626ec43a806d0296010412d81ae801300340048da5000a0844114811c802f27e410180af13ee006c00981f4800700c469581d9191a002c6268005171e294c0608023005227dc00c8c0101e62a5c4ad800f12ce0e544ac80110026012c02e801f1bce007400681f51016061c0ea85dd06ce22fc0108297027e345434280f5002e00c4140800b051a17140c989df02360454001819f13f9005e4dd80271ace02bc3f488e3032216a410b8171023614b40cb400f805227dc00c8c01001e005c5bd4019806207640098019059607840bd4029806212940ec80110046004c00f800d000a0a344fb801b03ea07542ee8297027e1714483886f06c6046c4ef81ba804f00246d2800d000a24dc2e988050b8a241c32081b71bf204ba00dc031002212e40ec80c70636149c00d4023801200343e5401f8062096400f801103b2004c28b89f6803f008c018401d8062096400881d913ee007400980230a2d00764fb801d16f6007c00b8019006227dc00881d90596230c4d881350bb9008e0da8202802f00c4476801103b232340028b8f0016313400b828d180225642b580f30472261c60a802301da16fc0b3825f0da21b6436240238126002400683f1120e236200fc9f7003e006401889f70022076416588c3136204d42ee401f803a2dec0048d2b001600340ec8c8d189a00145c78a53018230040798a9712b614f46b382670446067200ec0311a5627dc0ec8c8d000a2e3c0058c4d18c2071c4ad801d12ce14f46b280230032007a011c03100120764646800b189a31840028b8f038e256c695801d0a7a359c057896702f200444fb84b9001a0a340678223182a02a40118d1500a20c24053848301da059425e89d9088e068a011c03118020764646800b189a31840028b8f038e256c4b38685025a047c0ef80a505a9007e018801103b2002c1408835019a0b2c68a88c314361a1413c82a7027204b200ec9f7001e300400c803103b20044009800f180227dc25c880b059607d40cd88c30bb900660188011018e00ec17b400f806207646468005171e002c6268c61034a0afa006c03103b217f4140826d0062002454c85fd05020a340ed81d503ae003c01784a5001a0c742b0894113f2023c0f1805f004e05ea006c03100120764646800b189a31840028b8f0bc22dec0e3895b14a6068415181d503ae076c146800f02d627ec00884b3003a34543d583511bf2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44008846000008020008000000004000880004000000820040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44008846000008020008000000004000880004000000820040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44008846000008020008000000004000880004000000820040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 53, 59, 86, 103, 107, 122, 159, 173, 183, 205, 206, 210, 215, 219, 230, 234] 0x44008846000008020008000000004000880004000000820040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
