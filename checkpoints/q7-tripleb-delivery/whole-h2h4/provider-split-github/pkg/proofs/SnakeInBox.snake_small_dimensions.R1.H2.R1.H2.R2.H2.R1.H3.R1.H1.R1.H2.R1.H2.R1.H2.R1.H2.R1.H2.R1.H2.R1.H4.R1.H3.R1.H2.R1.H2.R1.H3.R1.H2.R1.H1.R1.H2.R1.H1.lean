import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1d61bc35863) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb9d6c236)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee35c5b877)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12c828)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f63bc7586b)) (.fork (leaf 0xfa1d42a835) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd95ab248)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xde19c27847)) (.fork (leaf 0x17627c4d88b) (leaf 0x2bd))) (.fork (.fork (leaf 0x10115f) (leaf 0x10d613266)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be33c4f85f)) (.fork (leaf 0xde19c2782f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc9d8c240)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2744a815) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1308b0)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1021fc3785f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x128820)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1722dc5a8b3)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11862926c)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3746a89d)) (.fork (leaf 0xe21b42682d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc2d7e23c)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x7)) (.fork (leaf 0x1a228448889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfb5ef25c)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xdfdb824c)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023f44087d)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x111e1c436)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd1d9c244)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x14227c1081f)) (.fork (leaf 0x1b22644a889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x106e06262)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19226444809) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xeadce252)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb1d5c2b6)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x139842)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 0 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11d88a)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f63cc758db)) (.fork (leaf 0x12223c46889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12d8aa)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ee1dc39867) (leaf 0x144681286))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdcdb224a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xf61cc2d853)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0xce19431823) (leaf 0x10fe18268)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e63ac718c3)) (.fork (leaf 0xee1cc29833) (leaf 0x13866927e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xcdd94242)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xda1341680d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x103e00260)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f63cc69873)) (.fork (leaf 0x18622c41803) (leaf 0x1478de))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe75c738c)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63ac6d8cb)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x11c63126e)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 30 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21bc35867) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc658523e)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2644a893) (leaf 0x1508f0))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xfedf625e)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe3bc758af)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe25bd24e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3545a895)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x114e22442)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d239454869)) (.fork (leaf 0xfa1d439835) (leaf 0x13de74282))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1b627c4e89b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x10a60d264)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19a2744688b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xeedd63aa)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb5d64234)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13a8c4)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d61bc3582b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xbcd722e2)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x19e2bc4788b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf4de2258)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f63ac658ab)) (.fork (leaf 0xf21dc39837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdbdb024a)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xf61ac2d84b)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10e615266)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021c437831) (leaf 0x13766727e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xcbd9031e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x15222414809)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x102dfe260)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63dc79873)) (.fork (leaf 0x20220438861) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1be35c678c7)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x11a62d26e)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 19 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xda1942682d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc4581300)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x6604c)) (.fork (leaf 0x13625c49883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfc5f13e0)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf61cc3585b) (leaf 0x148689510))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe0dba24c)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1be33c4f88f)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x113e2043e)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21d439865) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd212422809) (leaf 0x123896)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x620bc1682b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10960b264)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15626c45883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xecdd2254)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x11a804)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12263d272)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1b43582d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc0d7a2f2)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14224446889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xf8dea25a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021e434839) (leaf 0x145683504))) (.fork (.fork (leaf 0xa213425845) (leaf 0x12689c)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xde1ac33863)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xe619431843) (leaf 0x110e1a432)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da39471865)) (.fork (leaf 0x1e61cc29833) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x122814)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xea1541a815)) (.fork (leaf 0x1722644b889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x105603262)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13224444809) (leaf 0x148860))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1298a2)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3ac728e3)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11e635270)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 31 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac3382f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xc7d8830e)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa25449815) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023c4778b1)) (.fork (leaf 0x1021f43685d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe35bf37c)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x17e2ec4f89b)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x116e2626c)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63b47586b)) (.fork (leaf 0xea1cc2a835) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb613425843) (leaf 0x124898)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x20230440841)) (.fork (leaf 0x1b62744d88b) (leaf 0x2b5))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x133836)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15e2444788b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf0dda256)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xb7d68236)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x125e44274)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xde1ac2582b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbbd702de)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15e27c4788b) (leaf 0x14c868))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf3de0258)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ea1d432835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12581a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xba16c2684b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x63e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10de14266)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x108a0f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca15422843) (leaf 0xcad8e240)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x12222408809)) (.fork (leaf 0x16e27c4c897) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1025fd260)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1021fc2f83f) (leaf 0x14685c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ba354668c5)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x13783e)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(finish h)⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1b43284d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc357f2fc)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x4e01c)) (.fork (leaf 0x340580a012223846010) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfbdf025c)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe05b924c)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba3344e88d)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x11361f26a)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da394628a5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd2d9e33a)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xea1941a825)) (.fork (leaf 0x1b22844c889) (leaf 0x15687c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1328b4)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x11e23445883) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12a824)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xb2d5e2ba)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12163b272)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 0 6 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fa3746d89d)) (.fork (leaf 0xda1ac3284d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbfd782ee)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16224447889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba15422815) (leaf 0xf7de825a)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xdd5b324a)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xd219c32863)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xd619431843) (leaf 0x110619430)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1e61dc39833) (leaf 0x140850))) (.fork (.fork (leaf 0x102145) (leaf 0xced96242)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xba1540e815)) (.fork (leaf 0x13225c4a889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x131832)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e638c69873)) (.fork (leaf 0x18624c41803) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe7dc838e)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc6a8d3)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xee19c23827) (leaf 0x1388c0)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1bc35867) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc758723e)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2744a893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xff5f725e)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe2dbe37a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee35c5b897)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x115623444)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de3b47586b)) (.fork (leaf 0xea1cc32835) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1b62744d893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10ae0e264)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19a2744680d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12b8a6)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb6d66234)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x125643274)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xbdd742e6)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3ec758db)) (.fork (leaf 0x15e27c4780f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf5de4258)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f63ac5586b)) (.fork (leaf 0xfe1dc39837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xdc5b124a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xba16c2a853)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x134838)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x121892)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1035ff260)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3cc59873)) (.fork (leaf 0x12622c41803) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac668cb)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x11b62f26e)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 30 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1b42682d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x11f80e)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x6a054)) (.fork (leaf 0x1a626c49883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12f82e)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23bc758af)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12781e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x17a2d44e895)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x114621440)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfa1d439865) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd4da2246)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1622bc1882f)) (.fork (leaf 0x13e2744d88b) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x109e0c264)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13a2444688b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xeddd4254)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xb4d62234)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12363f272)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21b43284d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11e80c)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x5)) (.fork (leaf 0x1a224446889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12e8ac)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xdf5b724c)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c440871)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11161b434)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1ca38c62865)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd0d9a244)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1422644a889) (leaf 0x1558fa))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x105e04406)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19224444809) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe9dcc252)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xb0d5a2b2)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11f637270)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 31 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x120810)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2d44c895) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1005f93f0)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x2023c4688b1)) (.fork (leaf 0x1021fc3b85f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe45c124e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de3ac578ab)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11762744c)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfa1d432855) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd85a9248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xda19426845)) (.fork (leaf 0x17627c4d893) (leaf 0x2b9))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x10ce12266)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e27c4888f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf1ddc256)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xb8d6a236)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x126e46274)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x128649276))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xba56d236)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e2444780f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12c8a8)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de3ac5586b)) (.fork (leaf 0xea1942a835) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd9dac248)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xa213c2684b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x2bf))) (.fork (.fork (leaf 0x10c15f) (leaf 0x10d613424)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x202384688a1)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xca13422843) (leaf 0xca58d240)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x18620c21803)) (.fork (leaf 0x1aa2d44a815) (leaf 0x152874))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f63d479873)) (.fork (leaf 0x1021fc3783f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1288a0)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x17e2ec5b8b3)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x118e2a26c)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [72, 87, 7] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1da1c43682d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc357f23c)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x87)) (.fork (leaf 0x1a22c448889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfb5ef3dc)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1ec3585b) (leaf 0x144858))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xdfdb836e)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023fc4087f)) (leaf 0x1ba2f44e88d)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1358ba)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea3b472865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd259d338)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xda19416825)) (.fork (leaf 0x1722844c889) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x107607262)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1922a444809) (leaf 0x149862))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xeb5cf252)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xb255d2b8)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1398c2)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 0 5 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21b43582d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xbf57723a)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14224447889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xf75e725a)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1dc33837) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdcdb2362)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x20238440861)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x110619268)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1e61dc39853) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xce595242)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x154878))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x103e003fe)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f63cc59873)) (.fork (leaf 0x14624c41803) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe7dc8250)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1b235c6a8d3)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x138840)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3384f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc6d8623e)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2744a893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x102159) (leaf 0xfedf63ea)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de3ac678af)) (.fork (leaf 0x1f61ec3585b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be35c4f897)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x11562326a)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de3b4758e3)) (.fork (leaf 0xea1cc32855) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd5da4346)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762744d893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x10a60d418)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19a2744888d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12b826)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb6565234)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x124e42274)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x102139) (leaf 0xbd5732e4)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf55e3258)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f63ac6586b)) (.fork (leaf 0xfe1dc39867) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdbdb035e)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1a233c2884f)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10e615428)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xca15424845) (leaf 0x121812)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x19222424809)) (.fork (leaf 0x16e27c4b893) (leaf 0x153876))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x102dfe3fa)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3cc71873)) (.fork (leaf 0x20220430841) (leaf 0x15069928c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xe6dc6250)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1a233c668cb)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x11ae2e26e)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 30 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1da1b43284d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc4d82302)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x6704e)) (.fork (leaf 0x16626c49883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xfcdf225c)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf61cc3583b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe0dba372)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1de33c5788f)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xd219431845) (leaf 0x11462126a)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf21d439835) (leaf 0x141852))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd45a1246)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x7e0ec1782b)) (.fork (leaf 0x13e2744d893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10960b414)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc214427811) (leaf 0xed5d3254)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb4561234)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x122e3e272)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 10 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc157b2f4)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023fc60881)) (.fork (leaf 0x16224446889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf95eb25a)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e42c839) (leaf 0x145e84286))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xdedb624c)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xee1cc33863)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11161b268)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea39471865)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x122894)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b22644b889) (leaf 0x15587a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x105e04262)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15224444809) (leaf 0x1488e0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe95cb252)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63cc758e3)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11ee36270)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 31 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be35c6785f)) (.fork (leaf 0x1de1bc35867) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc8589310)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2744c895) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xffdf83ee)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2023c4768b1)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14c691520))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe3dc037e)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x17e2dc578a7)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11762726c)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3ac5586b)) (.fork (leaf 0xf21d432835) (leaf 0x142854))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xba15426845)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2b7))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x10c611266)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19e2444788b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf15db256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xb8569236)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x126645274)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xbc5712e0)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3ec758db)) (.fork (leaf 0x19e27c4788b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf45e1258)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f63ac7186b)) (.fork (leaf 0xf21dc39867) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdb5af24a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xbe16c2784b)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x10de14426)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021c43786d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xcb58f240)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1322240c809)) (.fork (leaf 0x1ae27c4c897) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1025fd3f8)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1468dc))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe65c5250)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3946a8c5)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1378be)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 3 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1b43282d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc3d802fe)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x4f01e)) (.fork (leaf 0x13625449883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfbdf03de)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3ac6686d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x148689288))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe05b9370)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x17e2bc4f88f)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x113e2026a)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da39462865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb212422809) (leaf 0x123816)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xee19c1b827)) (.fork (leaf 0x1b22e44c889) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x108e0a264)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13623445883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12a8a4)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xb355f2bc)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x121e3c272)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 0 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c23746a8cd)) (.fork (leaf 0xda1ac3282d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc05792f0)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1a224447889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xf85e925a)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021e43b839) (leaf 0x145683286))) (.fork (.fork (leaf 0x10114b) (leaf 0x12681c)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xea1cc32863)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0xd619431823) (leaf 0x110e1a268)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x1408d0))) (.fork (.fork (leaf 0x107145) (leaf 0xcf597242)) (leaf 0x16e2cc51833))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x13a2540e815)) (.fork (leaf 0x1422644b889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1318b2)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x18628c41803) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x129822)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee3cc6b8d3)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11de34270)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 31 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xde1ac3384f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xc758730c)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2d44a893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xff5f73ec)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023c4778d1)) (.fork (leaf 0x102a03) (leaf 0x1458da))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe35bf24e)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x14227c4e89b)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13683c)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ea1d439865) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x124818)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762744d88b) (leaf 0x2b3))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10ae0e41a)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3545a875)) (.fork (leaf 0x13e2444788b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xf05d9256)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x11b806)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x125643484)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x11d80a)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x19e2bc4780f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xba15429845) (leaf 0x12d82a)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xee1cc33837) (leaf 0x143856))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdc5b1360)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xea1cc2a853)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1348b8)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61d439853) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xcd593242)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1035ff3fc)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f63cc71873)) (.fork (leaf 0x14622c41803) (leaf 0x14785e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe75c7250)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3ac678cb)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x11be3026e)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 30 6 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1da1b42682d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x11f88e)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x6b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xfe5f525e)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1f61ec3985b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12789e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba3544e895)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x114e2226a)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239464869)) (.fork (leaf 0xfa1d439855) (leaf 0x13d673282))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd55a3246)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x720dc1a833)) (.fork (leaf 0x17627c4e89b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x109e0c416)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19a2444688b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee5d53a8)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb5563234)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13a844)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3546685d)) (.fork (leaf 0xe21b43282d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11e88c)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x85)) (.fork (leaf 0x16228448889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfadee25c)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdf5b736c)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023e440879)) (leaf 0x1ba2f44e895)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x111e1c268)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xd159b244)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1422741081d)) (.fork (leaf 0x1722644a889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x106605262)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15226444809) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xea5cd252)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xb155b2b4)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11fe38270)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 78 [74, 94, 110] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 16 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x120890)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x130830)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xe45c1380)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63ac5d8ab)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x117e2826c)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f63bc758cb)) (.fork (leaf 0xfa1d432835) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd8daa248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xea1942a845)) (.fork (leaf 0x1b627c4d893) (leaf 0x2bb))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x10ce12422)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19e27c4888f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf25dd256)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb956b236)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x13b846)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc8e190897f0645145e44a89db11250fae68283eb1a0d0a6e6a9829b1aa914564c8834a8a23144449345138cba196c13e45098f5a1422288c5b1136e16ca287c6590caa09f2280c501124913762fc81e309b9142e2fb827c8a131eac13e450783560852280c5a7136e169227fc233050513ee1de897f077d13a60d284e88983130449644e988ea118a273c7b10cb215d429744e592560b544c082d085ab0b54495449d85361272271c377125513862a9892e89bf08a410d44dd8ca6135226dc6e30e7509de13b827104f502460488543125913661dc83c101420f9c14044d78fae09943ee44d591fa19ba269c1ab0431134610d8975042d133e2d58924899b123c22d44cb905220c449d44bf8fce12fa264c80b100e24ea262c35d068a130e184830b04f5130625087c1097f1fac1414491891e124433a44bd81ee03e414044b991ee23a423144b38f261e5c13e44a1925a1ef413487c089370c0417e827a893324941b4808301890c1e183830504f5125e16d82e1050112566ba8d84870f0e1c5f6447f870e2faa237c38717d111261c38be6888f0e1c5f242c7858e2c3221ec2c7161510ee1638b0888730b1c5834435858e2c12178c2f115fd10c61788afc885f0bc457d441585e22be2207c2f115ed0bde17b8ae2881b0bdc570440b85ee2b7a202c2f715b90ff617b8ada87f3002c569436d86da2a021e4c36d14fd0f1e1b68a7c876b0db453d42f985f2298219cc33914a10ea619c8a4e867b0cf452142f5867a2902176ca3305da0bd451243a785da288204ac91d01290e7e1aa8344872f173c2e8893a80af015c02886cf0b610e560768926870f2f840008be2870b19f433f86810d060a0c1c1c7890f1624ea1a0c08300f10c3e428885304f90bee52c8a5b01271504049892c85ef2b5c1488ad885e32bcc2fc8af482b32c3c0ac8b10858f2c0414a8b0285872b0c5608a9712be2a62005ca8500160d941b68abd058629c45408a9100160db417c8abd05862afc5528aa7152e2a645468a7f070629ba161caaf155a299c4ae8a6880170e141c3836d15060d9453a834114ca0ce452b830f058e0bc417b82fb0586002c6c18d8113cd002e00589f485870b0c50142fb85f6283217bc2f714350bc61788a2a858f0b1c51d430f861e29221c3ca8515290e161b6836505f22aa45558a9715322a145488a8114e60e0e5308a5912ae296a176c2ed141e0a1c50842ed85da284a1b6ca77052629e21b2c2f90682298a17cc36506da0be417a82ed146a28dc5178a23144a287c50981a314210db619e8a4486cb0ce4529434186820cf41878a4686830ce452a433d947a000c51f433994960a3c526430f858e0be451c42c785e20b1c51442f185ee0bc450c42f785f60bdc50542fb85f60c3c6c08d7f13c90c3e00589f285f70b0c50042f9858e0bd451342c785e20b1c50b42f185ee0bc450442f785ee0be46bf8d7d13c50be600589f085ef0b0c4ff42f5858e0bb450a42c785e20b1c50342f185e20bd46be8d7b13c10bd600589ee85e30b0c4fe42ed858e281417682f11af235dc4ee42f1801627aa176c2c313f10b1e16382ed1af635e44ef42ed801627b2163c9fb058724844fb400b923a27a2004c0091346002a150c0091342002a14dc009133e002a14cc009133a002a14bc0091326002a003c00912f2002a002c0051296001a14ac0051292001a149c005128e001a001c005128a001a000c0011286000a148c0011282000a147c001127e000a143c001127a000a141c923123e24da140c921123a24d213ec91f124624ca13dc91d124224c2136c8b9001509ae382800684d31c0c00342678e02001a132c6ff000d098e37e800684c31bec00342558dba000a123c6db000508ee3018006847317f400342378bf6001a11ac567000d08ce2b2800684631584003422b8abe001a109c55d000d08462ab8006841f14a4001420d8a46001a101c521000d07fe28f800683bb147400341cb8a36001a0e4c519000d071e28b80068387145400341c18a26001a0ddc511000d06e62738002834713940014169800e138c0024167800e13840024165800e137c0024163800e1374002415f800e136c002414f800e136400241458006135c00041438006135400041418006134c000413f80061344000413d8006133c000413b8006133400041178012132c0054115801213240054113898a0022074c4c30011039625f800881c712f400440e18972002206fc49b0011036e24c800881b3125c00440d7870a0022069c26d0009033e1358004818709a400240bf84ce001205dc265000902d613180048167098400240b184760002057c239001102b611b8008815708d400440a984660022053c145000902960a180048147050400240a1827e001203bc13d000901d609d800480e7045c0004071822a0002036c0b5000901ae058800480d302bc0024067815a0012032c0ab0009018e054800480c3029c002405f814a001202ec0770001014e03a8000809b01c4000404980da0012021c06b000900ae03480048053019c002402780ca0012012c0630009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x10563468c20870f0e1c20a86dd17a1105634b8bde880b11fc20286dd179d101634b8bdc876b11bc1da86dd17990ed634b8bda875311241d486dd17950ea634b8bd8874f0e9c21d833d15da10ba1d3c159162d0bee17d8439082a101457542fb82b22c5217ac3b50cbe0bec1d482f5074e1a72291ccc706be33121bec523124e0df4495459f8fd21f942cf84be89c71c5c38e84e306851bfe09581d28a730d6437f452f851e14e42974753851e020403c411985220e4409081188c570a3c2b5862a8bbf07bc09285df0bb913ee1f484fa8ea30a440ae813502311d3e147851a89cf0a3c27346df8c6a064c5618ac10b9a171c379810912491b6610a896b0431117e231899108bd1196232897508bd03b607680f089af135c49740b7852602da003c0070db10c7618e892c8977000436f42a1854212ea064c0c91249169e2d389248b4b169449245a98b5224922b4c2930ad11d363e1892c8e971f6449747498f7e24b211ec00104791d1e3e0892c8a4b000c29247438e8624a23a0c74112511cfe1488118863f0c7c4964321864224b2192c32512590e2614b83888c0f0a54303473d851e01e2065c0cb124903160628924818f031c49242a7854e24a2225c28700590a96152892884df00141374147852a051a14cc299089501be001806e8bcf0a442f342cf859e24aa157c2af12510ab6156892885530aa449447398e7224a239dc73b12511cde15089168e4f1cfc49442d785ae24aa166c2cd125516ee3ee892e8b731f5c497400980122462075c0eb124d16de2db89268b6b0a3c29745b38b76249a2d8c5b1124d131e2dc8926881716cc49343f18b6a249a1f6c009098d0f1e1f683f112710cf620583c715962b345618ac105861c9c1e38acb05862b045618acd0b8e2abc5598a9d150a0cf2393c92501fe2ab45598a9d150a0cf21e3c3c70e4e1cdc1e38a85067a2a7c54383b50cbe0bec1d482f50d3a0e9c50e894f143d1cde1e38a99153a2a1419e4727952e2a74542833c8e4b067c391c22504391c86651856319491c7e49286b30a7e133a389c36310120d1a04ac92501260252077c0ef124d1c4644b89cd111d1a7634e8a308d0f1a1c6a4470f8d0e351a1e3c3c715710bee17d8a5c8cbf197c535470d925200ec02482a88e1709cc4954709925a1bbc40f87bc8e0f1cf449447059a4a110c693470383a225940ea4701887e10cc49c46ff925a0d741b189290dde1f12053c129014e074a37ecc5505c6315a37dcb8d0d0a2e3a37ccca30fda3292345cb8d0d162e3a37bc929054e02ec15446f58d9613f431746f38c76066c14186e1800a0a0236ecbc7045e2f1236dcb9b171a25dc5c742ab855624a236bc4c308cd1b5603185d48da712b410e46cd869226141a145fb925609cc1bb85fa8d93093424183b88d7f1fa43f2893a8d7b1e543cc84cc877b09241f383bc8d6b2494065894d01911abe2a884d4845f08bc36989268d3f0854275c1bf037a09ea1bcc37706f2249c2a885b087f3055c10a4365925207241018738865b0cb43f6892c85a70b4c49542f98c2a185c13e42f7850e13aa178c6110c1609f2163cc5505e6315a005c69f0d5e0b1c178833915e20bdc0058a8505f22a341fc82c31541002e1fc82c306ca2a9455d800b15a91abe0ac8b1a8d3f2c74595440d82b22c6219cc40d0d3e0f1c55d833906ca2a9a34fcad1078e2adc5568aaf159e2b0c4b08ac0878f0ce45518a85067b0bb4544433985da0be454742ed878e1a7c3578339067a1a7417646af85f6297a34fc65f14d91a7634e8927145e1434516469d945a016c517469797a6001c5ea4691981a0014607468d9256306c1468c1c86f71a344938ccf06f63342346cccf0a463342344cd1b08563472343cd4508ee350a1e4cd650542359a1b6cd6d001235ba1b2c2f915260db432f836514e10be61e4868705f60be2343c65f14dd0bee52c82fb124a023c52d466d9256300412f8bfe8cc72e341038b8e8cbf299c2708a688cbb2b0456185db0bae0a0a32dc9290e322044278873a8caf206c40b893a8c6f225446788928c571e8429a852e8c4f15ac2b6827c8c4718a411b820d050518163dd892c8c07067449c42378c4a08dc31446018d9e17dc31245ff912226f444c45fd8d9616c22fdc92b092e0a0402584e48bcb2124425827c8b97249c2da85cb0bc7170414145e186ee0d1a2d6c5ad1249177e4ac81d28bbb07bc09281d48bab0f9c1f482808ba31e1c3c782828b9f24b43e089c70f85172e49385b5042216c22e4c7bd125916ae0f882808b4712fc3e1459f8c6e24ea2cac8a30e2a2242215c42b114e24a227dc12709f5164e1f481270779163e1f48127077d016e02d892a8b1717742ef893a8aeb15c440245678d1a1a1c49d45658c5a269c31545638fe61fc414145618fb624ba168c2d11255157e5a28b5a83eb2e340fa8b8e8abb1f844d987da81e303c4493455b815207322acc7c51259154e3c185528aaf34bc14c8d308aab25cc10a45538b8a2112079c0f3124d151614186e90f8903b6493895b01d9150e1a3898d0685150663c8c8a8a63336414b8cda8a4f353c293452d924e08a4076452b897e1f6a294c98f08c50a6e14d8d588a4f0a6c6ab4323864624b2291c83f125d14861c684e88a3f11944b8845a8a3b16dc4d385b88a3715ac297451988f21182274c48f09d1)) (q (ReplayFast.packedGroup 6 0x24bc0918875114e210a115c22b11fa24ba115c22b125d210e4218926845724b425f85590dd20a0c2a4822b0ce9232e5b28b6c918317d4316823b0cf122fe1df83bb085622aa45ec5f50cee08ec31648bb8256073a45cc47508cd12ee42884ba846b2e343498b8e845708d41158746916f04ac1df42398cea08e433748b5849e0eea459c5590462172225dc6e3097522be110822d07c922ae12781dc915324bc43a88fd0aa2213a453c28b050a09ea44ec1b3036a09ea446c1a7035209ea445cb3f0c6a2d02443ccf907d61e6c67e8d0b1081220e5f7825117e122062ea83dc90f733141b78cc6907f2fbc1278bf087cb0f9441f487986b20dbc2a2487591fa154435782390ce9218633e886090db024429f80c4821f2b0c5608109021e0a02434c5e704f9219643289268bd309f42f485e690cb08a407548618d0624ea42fcc9b195d083610681c70c5d216603d873c8c47058c0a781c70c451f0602a87c090af07240dd840a90ab06ac23a845c909f12fc2dd484d925e16e42dd87e90db21f5c1cb821901ca0894110866f127217e412f870107c60f721cbc92709fa0e5c205484599fa342a421c37706850cb6196828090831ebc298829b0eca1034293843c907f0f8c49c483d838e080c205483b8d020a0a41cc28b050a13aa41bc349130e0d1241acb6d170120be38389c50e4d20ae29b85b489ff24bc49385510b76135c27f85b690271a042a48674901f14cc2da480b89de0bda1cbc4fd125207240ff82030c521c1c45688b1114a0e5a403c5f50cfe19da1f8c5b313660fc23fac92911461bbc0eec73b03ba1d0a2a2c92d098212fc29e85448fe313cc2e085ac8fc712fc14186e90e991f8649385bf0a8e16da3efc1ab0fbb11e422e47db925a1bbc47a85c88fb315342da47d78c2608523eac21f04311f4e49688f50e11182613e860905ed1f46428830f05f20bda3e7c17912c605f223bc8e508ee0694230460d89e20bda304c60d0c1209f20a9c15304f51f36111821c8f97047c09a873e85530aa44be82ac8dcb1b9425d47c5833e08723e1c09312491b260958429049a1b244ca83b68f8300c40a6844a8f7f249404080c48f7b0e8c1d0827a8f7710a4095817512d205da3d9c18b031a0a023d8c08d06391dae494824d08520a9a3b1c47308cd1d862be85b486df0dbc40f892c8ebf023449646f1909a213c13e424f849e1bc4494475d925a20242e4475b924a032c4aa80c68eb30a042ea812f07b91d5e6408c988eab3204649471d98b631c21d4c3a918891bce6178c448d2f30bc625468d8d2e1a3236ecb93174d1a765c98bac8d230d045be468996d22df2343cb6917050c1e1838b5a82b3056459b466d96422cda2a9c1591661146e5908b30888f111c3b18ca8888f111c3b08c94888f111c3af8c82888f10543ae8c72882b105436e8c5c882b0ea43488c468753146c1d48415088e2fda28dc66d18610ea626e83a90eb62ef226ec4350eb22ea221ac40f0eae2e52207c3410eaa2dfa1a0c3410e3a2daa1a0c3070d3a2d72183c277086a2d1a13bc159081e2cca009c28f00260c1c1a0415987fa0564591402d801e0034143805104ee00b214bc819052e154a1bfc37d06fd01e61478083036a01e225bc63503261bca24ac7ad0a660a3c326854d0a351116270822f09b9095e2228256866712dc199420b896e082a176c2ed0ed50bee1768ab305f61a2456443fd85da0ff424a8ab48aaf155c343465f8cbe1a1a3b3c5570ecd1ebe32f87668f53340468747a39a0634323cdcd011a191e4e6758cf68f1f33ac67a478b998211ba3c4cc9f19691e1e6508cb28f03327c659477f98f232323becc5118cd1dee6298c668ef3314c6344777887630ea1c3cbb3070d1dd65da83868ee72e2c5cf477197122e7a3b7cb8b1741002e0058b528edb002c5a8476b95660ff2176c76b05da2a2a3b5ca87153d0db66ae836c887b356c1b644319aba3582206cd5b1ac10ce619c8b3a874f0ce459c400b8672002c59e433d874e2c9219cc76b081a10f4218833d06722bba3b5c3a716511da61d38b2686db357c1b6429b9aa20a6a343cd410d0d1d9e69f86868e1f34f438747659a761c3a2abcd190aad197e68b85568a63345432f447f9a2611fa237cccd08dd1126665844886f73324298837b19a514c62988cdc8ec732443b0cc7f0ebf31bc3aecc590dbb310c348c66d185910ee5fe843a88732fec21c442f97f210ba346cbf5082919b6223868d0d222fcc3368c028d231a44608468d8d1a307a1c3cbc3070d10165e08404876b2efc1da469797760ea2223c75b088e1a5c5dc86dd17911a5e34b8bd68eb72e943accb910eaf2dec3aacb670e3b2d6434ecb43086b2cbc207c159163d0ff656382fa82b31a240ac8435081e2ba456283fc82b305645894689956212565438a9a85eb287c17a43c9943a0bd21b6c49506da0f246b5436d86da35ca24ac4950d120f246b4468986da35c22abc5571a5a1a2469145578aae34da32fc65f1a561a24690465f8aae34d223fc47f1a521a2468f447f8aae34ca237c46f06f6335a237c53119c11126224837b19a911262988cde887710ec224866d181511263488c1888771a346134439887210ec3368c0888771a4460b44398d1a3092217c42f087219b460344398d223052217c68d1845105620a842f0cda3012217c6911825) (q (ReplayFast.packedGroup 6 0x34e069828092af09241db495580d601940e6494f806a25360aa817684bf097c495494b85860ff446f8aac910f11d4295482588f20c72372c6f10dc9206640c88251275210e49688e91099210649688430e910f261e488868f170f24420465f8792197a291c5230f1511fe1e4847e86f7148c1bd476987be1da2346c83f0d1910be41f842e886b0f7c17a8435175910e641f84388eef20fc3bb433d87be0cf20acc2f507be056219cc3df06710ea617a83df107e0ea2348c3df05ea1a42207c3df05ea103a20ac2f507be20fc20a8c708aa70bd41ef855289bb0f7c17a84dc8f5f0bd41ef8435174d0c1e1ef82f5060d09de1ef82f504ed0ff61ef82f507f90b0e1ef82f505850d061ef82f506822e0a3c9c3c90f5d155e1e485568ecf0f243b34531879214c2382c7050f251e3e382878e8893148c224446f8a46330c23749498e0a339a4a3c70519d125162b9857704f909464128736849f093c128892c928715cc2bb830e928304dc39f49378d6624da014c177005205ea0aec15d02c209ea1ffc3ff0856145a499c92d04fa24cc37185c8927f15b4308860c927b249c0b184fd0b9524de365860f0d5924d63a489c50e8d24ce3cf87a104f91eee01e87ba806724a401982a892632e341028b8e9247054410a49219586171c560491f8d9618ba437cd0510de341a16ec2dd05be24e2049c24f0636024c2e4491d811a023c2e4407380e624ba23ec48308f9246637e8c49110730a4619487b98be318437e8c290de51db614d87650a4e246236cc671138219ba1d3c4ad0db1015e02b844a80170f7c3b6800b031e2cb2005c3a700151c1667183a519c90f7e572812d15cd0f26382892a85eb21ec17a83df124a13d41e4487b92520f2402082f4907f20fc441892c8a47331c662891b0a4621ec494491b86d6249248ccd6306d91f8e3f1892c922f15fc2a585b49207055446648fb82ae23de21b841091e3174427248ed924a00c40624871825605da023c155116900be023802f089521be438886f0505238613e82f10b06141417b48df958603fc56048dd86b20d3246cc57f0b0609f2467c26b04c61d2a455c929101222aa466c051116922fe488884711ad22d6018844a8373070c0ff840a834706e40d185b0915316dc0e085b090ab26b42d445c58b86171449d47f18fe22492426c92d049e14fc2e44843935e1562022c02f008a112a0fdc8a303f5209e49487410e8613d4215817681c30eec1dc80e107c91d3e2a5874e904708a410b4245848a18da133c70704ce1cea2f8c4f502aa112a055c27d05e217c4055463784ba08f22b0c26b04c615821b5c637104e0dac4944637904624b22f4c0350895167e49385510a2115762348466814b0294140455b85d20a02295c48f08cd140e04d885880df01bc41b892a88fb023445d442399f634221f3cb8d0d1e2e3a17dc42505db11f415042c385da0b0c17d43df879200fc17a43db98be0e5e6198c48858334144388d06857f032401380c4831f2cfc0c78b40856b0a043d980370f9d08ae2cf862880df01bc0d5848f117102e6143827a81570c3c2f440918aba24ba03dc3db13020f7a039c7eb0a8e16ea038ccef19f501be1ae892906de0d644968855125601c447488e5090a06ac10a82190fae0f9c1ac892d0a060d0c1ac892d11d2239424280ab01520a241b0835300de03941f281fb058901be1ac892d0a0624bc47e836106a601bc15f82c104be01cc1ef88af124e21d42a8852a80e324ac115800306ba24a41b78359125a1fd40d588550db21f5c10a8843072e0d0c31b88ad1162110c454844d01720f2c12d825f117e01c445382b506ba0d64496892906de1fd445f892f00f6138433a85610cfa1afc45281dd049e258c1e0407b80060d74494836f06b224b40a888a70e7a01ec04882810b92049c45a42b58ea604a40408423050102e61ae892906de0d6449686d90fae210c2268487043203941cb892f042a000c2ad835d12520dbc1ac892d0fea0d4c1b086d910861134243892f0432085400180b909c2135433a884d0bf21a0c33e83dd0baa22bc02f8061124e20b449d8905114a1cdc0ee86bb049e032c0b98171077102e61ae89290fae08640728359125a0dbc4218397125e085400182b5017217522adc55b09c213542fc83dd0baa021c211455b80060d841a98753056a229c2ea83e50246021c2ad48a9835622e2381c69305050f9e001812b039e22fc1ebc0870ba9094e496824f123a094a162c8c5118622420fdc42b116d02ae38181d3010201c4453406f86c20d4c1eb843f058a0acc03983db07ce0fa41f280ad015607ec14080a900de02f438141fb810e07ec381407391fa17e403984e10cdd140e1be83771152249a211c0630e050ad61ae892906de0d841a983dd0bf201cc10686af0a060ad4493862f0442072c31d89390e0e108c14c46d5881a10f205cc15110b2229a039c5f900e61abc45380f101721cf21ebc3d707c217e445786af124d18de1ae8359125a1f5c494836f0fea0d0c10a8151114e0a2431b842b000622e4226812b0ea602040eb86d5077d21e659f863b16810e5e497837d06ee249c2a885bb0fd20e5a421c8fd125d08ae495835d12520dbc1ac8855035608ac1ae89291086201c47e892e908721e4497422b845617d442188fd125d210e11c867708ea138434781d30ea6) (ReplayFast.packedGroup 6 0x1ba43024a3596aa06b45ab4a3388e60bfc22e4a3186ba0d124cbc99708b528be1b789289457010c1404a2186ba2882264c97f19f9056e264855882a7056c0a945df8bbe28aa36ec6dd0d1928b61268473078128ae0f7828101160752514ca85032604044d64a27844a0862512c47503a522de1c98475116d288e1bb834694430ddc1a545ab861a0d0a13bca85124e2ab4490827687fb2a141fe85aa943f130c41b4a1d92923132302c92d103a14fc30248b7882e22da50dc6a71745286638a871b04f9285e0958a15811e073a4cbc99708c10ff61fe82c312422aba509c92d10121562508c08f011a1d224e8c89713a22252507c4ad04291cbe39787310b4d179e30a85e6941b0dc41a9834687f306ac1fc477386a21dca4a6c03112991d6e49280f90eb518362bc860c92af0ed45cb8baa907f06ac2568214888f26a467743df83560e3423a80670baa07ea10dc19f04350c7609586ff005205ec03380a30baa255c1404069863a01a4192437b925a14fc5064137826e046217acbb706f60f7c41f82f5088e32ea1dacbb707691a365db868c880b2edc2024775976e1dd21c3cbb7070d0ea65db83a8882b2edc20a4a0d925a23a42e44a0b8ae22044402404f809e112a3adc925006e1d6a4b7c7a512dd282602a85f090cb249c02c8864919704ac4468085039d1ee62b786b30d5917b642585ec8f6b2e6c36d86fb119508c611887b90f6a09aa460c483039d0fd624288e7039d0fce1f983f5050122f646089b51179281e36289a704fa17dc33c4a0588e20a82501cc5518ae0b1c2ad4a0182c6059c3f1497592ea24b24ffc005050527f604380cc814302841e0497592ea13024acc92d0fce25624fdc1f303da24e2079c0170022130a04ec09d01e5254e3098214913724ac16b895305a5193644f88ad1135192e325864d04f927e662a85d118ad27de495844100b20b324d7c22f0d8a134a2ecc42b085226bc44845a5924a176427985a4928f1a0c3394339928e0ce44b68b3486730ce45a6496d967e2d044b68b2c90d315dc30646f18de221a22e6c5cd0ba60a0a10bc22f0d8e085a4fac551115127ce1a6836106a624e24f8c71910151ffe2be858104f91d2e29a85b4816f24bc2dc89d30e9501ae3ff828d0689017e14081ef011601ac036805f016d15562aa821693df1d1c39689ed86be24a24f5c88d042927a617886248f9b067c3e649e78d8e15bc2db450d90660df41a3405b8a1a016c4934977811a073a4acc6ed10811dce1ad89388edf074c4ac81d48e531ca4395850e8b531dcc3b78b8d171e2e144bb8b78842716a410985a693cb06ac10e478f890a23943d3478d8afa1604187475182461d42382cc5518ae1bf43c6892888df11bc382442f88de1e3a1dac3b5085d251e19c8b4e8e0b251c38249df928e33ca21dc37b194e32ea21cc439107e10ec61e49dd887230e24a4c439186d0dee1bd8948889332fc22449c9920224ba221c4431255264e2f289de927f00544ee4937875e0ec44c946e582861b9217ec56f126d091614282fd048924f63ca89c88f6324b424187b0926b057c49e44bb8e2a12ea3ebc60f0fad191e32385370ec11f2e0a487ca80270034009482f8e3624fa07ec3a101f91cb649a892c86cf20bc49442fb86ce0bea154c2a9125119b63b4866c89cf14d42a784e6883b1c5c494841d0e5909c6320827093c71cac394827c884b1bbc451873a883b109420e893893c332f422449df84fa0bc42fb863f0bd927763de863693b724bc3ca88fd0b75273e3ca89ce8bdb17b42f3493f8a0a24fa4ebc2dd055d23ce479873693ab07fc0e0862e939f0c3c4e449cb836e14aa4e4c8e9138f190c4b749c587320e6c13d4465920223f41c6846484e314dc13849c186ee0d324dec5e50bfd148e291878e9377263435f862d0c7218cc25f49af8e2e24a24d6c277060e157c0c78b2c9347268c49786f9125903ce49380ef12a603ca02fc05f00c607424d5ccab1353252465c837a8a5b249c02c852c80db01a403681d080d7019403581d08e5b24a439682af05ba24aa4d3c6510c9e09f24d1cca3065e3292080c021003e2b0c560810f02022494490892691df23bc39b49a18aa224ba07fc0ff0bae24924cfc5490d26267633a89bb0ce526661f4813300f5203e320854f101d26560a8815504f50a36146892a820f0f94083810d0ba9264e2ea8067839e019c0e9494b96f21bec5c08b968b57249454c894a82ff06340bf41ef83de16aa4c7c2ff08f2119a4c6c8ad11621afa3d3c48f034a117a1e3c8a9047213fa182c54f0cb21352138c7a70a9e16d2120cb8d171e1a2c34a893a81fb0c1412082710c6d03ee07d80fd078e12f236dcb9d0db62de45c0498b8e0e099c10682828a3b14744934989889609ea4c2c3e7046a0a0a0cac195033224e2386c6f70e1a0a024bfc94719e125ee4bd832092f304dc03d49758a760a0a4b9c08d011e1d724b8c65312df23f446b496b8d8e19ba076c04b01d91f0e359853f0b4d023e04787c292d300f40bb49658246073a1cac11f039d01861ca806101d525861ac8303106d09ae3a181dd04d5257e49486ef11461d0c3fa826b84d60a0a3afc36f018e033440e875e8337031403280c683272cfc5a0819303360a022f1c5bf0bc501d60bb807502f125760e7807703a1256e07d80fd1271047608e812f0e7d)))) (q (q (ReplayFast.packedGroup 6 0xd74510899114452c66362863d0d5914561af851515092c5e5cb869c962b256414949b3924e058c4d9439f85fe0e7a21ac53f11ea1b9c3e3874905fe0daa1dac43507692c4e0db82250da51f0e3e1892496231d044e68738961f12141e0470b88ea271422e45cb90662a822b4c9290e1610a444b45478a8e15a22d9c9270bc616cc2e548bb88ea22ea586c4ad037a20e4261834296171fac3a64b098abe1a1a583c6890526157a582c2730bc12c0e0aa84c296030c2c18489950d3d2bfe11281b7043115d64888717106615d251fc4ad15fd11fe298847f147d29ae406857114d52bfe0db8a2691ef318447b4ae19146185430b8a1915c12bf62ea807a95ef0f9457b4a8d932a1c8a522c151148924163078a8c8d771bec5cb43c988de0f22128c905114a1aec1284afb8bc6189c2d646d585361b5257bca35078102b605680ca8e1f2b0c0818ac087af157c1eb8b408a4f155c23f829b0e1e10c4293836c87830f044b183ba88db109c2368af695f308a410e4af786c20a8257ac4e1097a03ba3a5c74b04f92bce14a8a0287af2c741eb4af1800a1732577c4e101e12bb64ca821495d700ec1524ae9952e249458e8927155a24844d64ad393be33f2514ca97163a2b4c2af80051451169e61589291256310437e8a94899f133c2d34ae784e624aa292c1b90a492b96110888d0439075610e80a903a9292652481f5172d2b8e4898443108e183c3884ae18bca226231ac6350f9d05de01e8176830f061c5964adf8216041a481c28b12052b76100814687af157c4d686df167d03ee49283e901f60f5a56dc429129d2b666578c8513c2325c23789ab07912b5e5d7840485ab0b7416a43f39a0a0fcc6834a05893e0d6c5024a59871a175452c4a258256289244bc929007a2a4217cc2f90bca225a56acb490805276644989d9111d2b4e54b8925163a157c4d6888b0cb92b460a8813694cf22345334acf871a293a4a0c11f128112de25b8b40959b10a452c4acb9326245e29b89169593317c47b4179807a05e2563c1af036209ea562c03f007a1cea48bc641122d2afe5d583b51865226644a89bf11312af62af8b6e95771dcc156486790ce218c2e44ab9833e1bfa55bc55f0d112ad621588928dab1b54559c47f0e1e149a558cc3518912aae64b8aa998be23dc64242e998aa0ba462b487b90f623da53ac8e514e92a9e536800513090a4e59f8b4103260a4c5374a4996de292223dc97f1a7211ea524cb7912962e04524495191ca235a41dcbab07691db62af8b6f170101f603e873c855724a401d82e1055511ee67e8d0b0a621db2156c2ad125107ce0cf847b03e61bfa1edc92904e620ea157c3db11ed0ab6157895105592a964e288b8954711d40958429138a0ee226ec4dd0d1921162148a4e8f171e6c4bf88450f152a260d58a888e0f13cc38343d7818e249401b83d7019127c627c89f09543202438b880485970d141a384c3059622d2118c35d114623d43e985390a6e2864118471d890a2472323c27d082b153432343a98752105438e8a9f8dfa30a254ec36112712a6e2358462952b1bcc38e426584ca09842ac4a938fd61cb2548c92906ba0a9a3a7c4711271143e287874e8e7f048c39f4a8f86fa20cc1a14a8b8ca22a2a546c9150d8a1ab2267c1c9099d182e0d6865304290f6e620892b125230ac37e83da86d70dac40683448bdb182c2fb85ec9517153c3a54a8984521b4a543c4bf0a76173a52ac56f0af62952542c36b101a0d1a541c21f0439296e29f8a5a950313d453fc81d0dde1cea53ec9fb03a928fe2ab870f147d29ee0d78a6694f32c744d6487b988224ac61a8c4910f529de29a874e94eb1bbc2e44a7392b225d2538c6e70b9129be31a863b050529b65c68a3b171d26ce2f1893509fa16ce4d985b294d7278c534c8331009299e08f873e83ff07042d681bb039618a20e0c1c103fe18a23eec2ff0fb9299640e893294c712242ae4a61809603c252fc6810cfe1f8a52ec6410e9d28fe14d85270da91d963b28526947b11a42448462946b11a42368938945328d451443c9947e277c1e449ad946a2a144d642f5947a28d454282f48f1728fc3c5471d947a1c7221aca85146a10d23bfca3d0efd150651e854082b32a140ac43a9950a28d41d44691950a28d4348440f950a28d42074553950a154a26eca85146a13723d7ca85146a1eba183ca85146a0c1a161ca850585157e51a855e868328d45428340801728d40058b6316ed0a6e51f829a8a4f28fc29348f7947a31d2204ca3516c1100e51a8b5e880328f463b43fb88020fec2038409080623dc4954a5b903a1f6a52cc12b08ea0f0a52bc56f0bc616ba52ac92706ee0d0a529c6cb0a0a27a24ebc377068520ee3b989d6806b19fc41d402d806a00b2528c1210e7d293e09584750771293648a857b0d59105651a8a3d150a310420a476d947e1d9c3b64a4b83ea2de2524cb9916ca1a221faca4907e925a64518929085625a2524c8e5011a24b20fec1fd1271291e27b880a8d3b1a741da4a45807a04840bbc42902ed230609188c09487228c4238890825f125c154411b825e046c39f42a5925210a41524a418256230251fcd4b1392353251ecc6b147a31ac497879918d928f6496830318d90d965c386da840724a41b28203139a1d0251dc20504020a0251cc92d0f2220343a34a37925a) (ReplayFast.packedGroup 6 0xaf449784ad08860954023892501d20f9c4938551103a0a34444871b0e2a24ac220877f11a62394315827d0c0217dc27e86f10bd60e7c53942bd924e228c10a8613105e225449583a50bca09cc15e43e78356207437788a3107e184c0a882f509c6145c44a83a50fba117424285c90a6a1794278873b0e5224aa16ac99b08b903a649286ef114606ac07483e7124e228c221882f1256260413982d50c6d0f9e32d892b07a3110c4c082150c26054416a89d1114e0a3c2f242d58c26274417a83a50bca08f4147899481d3244437788a308860f9c4888219044203a440e86ef1146110c216883f0c26274417a83a50a3e11743ef8a4907a212142e485350bca080c495805b04e60ddc16a43e78cb61bbc451883f0c26274417a83a50bca1f7c22e853512dd09fe13989c081af1b741f3893110d62b0c560865d0206001453640479252011c06b827904fe13aa06bc92901ae10a444b404784aa011c489877f125114660a58af8886b0b0c28d404781ae12b4023892a86bf318c20440d78356035a17ac30906162bb2156c4c3099907fe04f873c822f0bfc28c40d79256095406b89130efe24a206bc4ad022e0bd412a892f071a07fc46988e5124e1104367892904e62494221821906be0e7c21682150c2605440aa84c301ae1b341be859f09fa29cc45e821f0792272a0ffcd3918562c7419e833900162a5c1fe866d08822cb428d840316e616a417a8ae916de2e1c36d843112521bf45d18ad712921dec1398117124e24bc68884ad18821b3c65b89290dfa30ac37c839f191e31ec0ff82ac879311ac38042ad855623dc55f411788820bd4219843f04aa24bc68884ad122224541c68925124e24845748aad165a24a41398a970df21b3c620843518562c7419e833900160ff4336851b08062dcc2d48b6f170e1b6c21889290dfa2e8c56b89490ef6313463184011a722d9447b8a57085a1f74502883b091e323c63d8117032e30cc5bc81fd05590bd64948255095a0bd42b483c907461ca21e4c913079115a649484ad05ea09cc1c6802d0e5214540a889ea879310cc21f89290e520544494802d04e614545728a0485eb10cc21f8255095a244448a838d0432088450242ad98922b2449f8787190a326c64b8caf1956112417a83c88557313463184010f02280212ac92b14a612b4497844305560ab4307871113b2212c14687171432095420a85370fa50956256892f14a60ab412a82ab0886183c4ec871110962864328854f0886183c4ec8717051a2834388884b14320a3c1d28515109210cc21f8ae30ad206ac4f2834b14b6249c3ff852f0e9e0b2c13d8361006202b23e9c9270fa6288a056c0ad0e011d3e0d5811f072a07543a74a5d807a0d740624a5b9446088454e4a5388860ab41c885698c261c444ec83a510960a3450c892b057b0a3c28a899483a311e404681d0808f24a41ae8046855b0aac2b4404784e60ab415c82bd069a011c5804a49890e2a6a155c92f124a0aac12a892b035629243098636949306ac221871113b20e94425828d0a2a286414789950c6d095622182550cc62b82155c92b125224bc52488e5108e271c0d582730555193e425864f0bd617cc2f347b98c7a1ee2524c92903561dfa509c1ab162613340a88b02941f052c5444a05925209cc216834b05ba2aea500cc4908122b2464d8ad893cf30a434b496f890a1d7247bcb6516da1a1c52446f3993a32ba0cbcb3f032e2d0234bc69711ee310437945279a12149a346c38d08ea1e9a17ccb65081e1b74525868c84ab228c388889304aa1c6c33182f892832024509893593621d321a5c48708d6117a06bc92906a20d2c06b82ac919705940a789748cc715cc54541fd971a2e3c33181fc8eff0e345668475078a117a155c92908520aac3bf48bf871a2112435cb1d0dba1a3411a84b7896e2cfa0d0c151034113464ca84d08eff04ac23a806714b11dde47e88be893303f424c827a846f2cfc5378b4083ff23d422189250a7e0d7c2e486e7124a17b429982f11326189c28281ff046e29ca394c4ad005a0ddc26186cc86bf24a41af87771509181e488872912dd10d62f6860d14d6243448385510ae220cc28889350b6e14142e18acb086a1f9c35f84bf006a18cc2fa886b0bde181a3bbc2b9055918de25682148a2b0c2431b450f901a14520a1c1430276143a3bac13f0276294a3a8c015001a232a1c8c1ab141d069e1c881a70ea110e63ba843888631dd43bb4387870e1dda14dc29b0861103614d840c880310043bf493f88023222204c401190d0ce619c8408880b2ec420244039696100a48bcafb124923864f188e08157192c05541a1834225023cfca7512591e760b48a008e33279c49346e5802224fa31fc13f0dc918363ce891688db127c236442d885a28122f6c63f0bd914ce2998a5c871f296c49642038e3218320e4c1c9040509161c7824489771e7c25d4a578356116c185830915d900b60aa802c8fa70d643e9480b836e2a32077c92712b603ba076c92701f203b20d8c1b10102073a398c4f910150ace15982b90685043e5618ac115e2043a2d1c81d1402295c27987310b452c8617f8359106d25ae2a8896a8e5f1cbc3a64b1f88ea117212cc259047923be36388a89057153c415407d813201f2410c82111dd2c6e0a587cc8f5f05340a4827a8d1b1ebc3464a2184e6)) (q (ReplayFast.packedGroup 6 0xb4413d40db8762036c0e942d1958e01f205ac2d1016a0b323bfc901125d1aa626186a88ef720cc175477594ba24923a9c5410f010f661ae84c313810bae45484fe85d3096c1ec42c783de0bac4fd41df9592077c17482c714da1b72160c2c1150e21ba3a7c8e90a891d164d3896a888f32ac2238422898f131c4dc840a8e5f26a45558caa8e530df41bb83c68b0f0d741a642718b0e09c2211ccf907d6108a378c545097e24d2323c3b307c106be2598646831306bc3e5413182620622339c671138619ca372c0b30979027649380f7013902ce05980bb059d1b6e09883e900f51b4605980bb11351aa61bb83428d372e5c20245f38d1e27fc51d45ef874a223a2f5c5f30bd61bc20e1c15f0bde070a33cc6a90d56223a335c65d0d210f46492857707a1196e01e835d018d18e62a886748c67244c4e742b580360ad2302c9d30c090ad600c801d056918c663184008c5b0be434886fb0db918ae3778a4e8c031bbc3a241bf837e08622f3c2350b4724c425b458b86ee1b322b4c35307c914f611782188a7315442dd4449889225d229ac4bf0c721afa297c6c50c1e0fea004c83111fe1b440044515850a1452224c6e910810dee562886c81af249c55780d686db20741bd429b85360db221ec717122a224a206c56f03350fee3598a4c87cf24542c285ca87af06b4324845a87931b1431e80e886df06ec3a04047808e0fea1a5c6fb0d390b8e29e8a9284d722cc13585588597057c4d942bd9956112210dc22304350ace4ee8c4c85572bcc4fc40e98bea19fc0744255936a19e2109c5f50ced07f629d8b0a81af2de45b28b2d163a2a5c1fe851b01ae24920f3cac30b162b0206bca290d12035a0efcc41125630d434b8c4918521bf456441d589d608720e1c63d006a19aa0d8c48511ca1172096c40d087903a633c89b5100d02b64a5883a80d718c4319893a808f0954074804715c6228c221892f095a1a9c355806b1056196c44c86ab0d4e20ac2f283d1074a196c48a82cb12561a8435389bf0886110405688bd0bea284c3ba8926815b11040d582870d4226fc22182e306de249c184830b09861dd44ca852e80d7095407486a10d561a9c34d804715c624544df88a3125e110c68884ad042624540d58117163a0cf419c800b16ca2dc42d486a10d561a9c34d89bf0dde110c146871b0e2a22144958c41087e11042198b2d166a0af4506806b0e2a06ac40e866314320a442fb83e70bce27a43168927025a17ac0e185a3036229ca035ca9907fa146c2018b6d170e1b6c035828d125628340d583e70bc2240c00b83a302a20d841a58ae50e0101ae4938aad07ae23dc202843900d6123c1558309061626543e281df043e04ac0e98471079101ae4938551051a323c5068441086610fc0d5811718f62d9469c86f916f222f4344806b06120c2c4ca821d071a0d2c056848508e204ac38081d5123a284438984bf06fa22a2035c28d141a32dc51882b300d630a462a836112921df40fe81e6857b1c543778925103a198c50c85f70bce27a4316812d0bd6070c25f8925108206c439742139132084c16582bd074a110c5078a13117a0b8c49542bd924e24ac0d583a506960af40d084cd0f4e130c238815505161f14506821f0e010af62a881ab074a21241b783090616265410e847506160c2423183d314f6130c45382870159084e1d286ef1146110c492881d0cc6179427888690e761d14109805b057a283c50988bd125609cc1bb88f08a5f17e453d43d1924a207427887c286df11d422e42e3941e06ac1a586ef087e10cc481836f06120c2c261899514f617e41e986250c5a117c0e1848508e212fc4ad853905c50dbe23a845c85c7284406442cb8dde228c40e86630bca13c439d82bd144224aa15ec82f124d0aae377806b08ee0dbc1b0812b123a29f2056ca0d0696118c48083d30cde29ec2fb827b059609f401883610a5e02b20f3c2ab0d3a30ca0d8c4851429061e02d82e309c903a60d58b1d067a03a42568219030e2cd411782f5042a184c5d180471146095449786f90886344419c800b036212b417a82150c26011c451844309c6145c44a83a508ea11720d8c927155a0b0c28d840316e616a40f389270aa2086411782f5042a2e8c45184431a222074417892b18820f443158b21056620dc146838f18aa0d741a186e516ca30a41be899516da0e1c2888b870db61df427e8ad7129215a42af8b3f111605ac0d88a7283cf2a641eb8b6f170e1b6c56b843903ce249c2a888030ff616c4495850507a1079e3008cb7043208bc17a821517460a3438d871514620d0c4958c41191e30a415c86e5129231544ca877b051e1d4c32d827d03ce23dc2fb883b18660af429a46018a2e22541d2847508b90f9e271892b1206130a15ec8d30d5d06c624281b081d306ac58e833d06722a5c1fe866d124a12b4497844304aa011c07483e704ee100c5b98ae916de2e1c36d800b0b522e8c56b84391a220af461489490c0218aa32dc71b0e2a264a315c8a3042a184c28b889505ea0e9423a845c8c03310462687790ad3249c49586cf18821c5438d8889051a154465b8ba30df2085464782f506861b941be82b9132a144462a828f09fa09f44c985f711ee20ec619853511a61bc44ed85eb097d14d669c82ab18f6045e3ee899b022d0af625689250886095402380e907ce) (q (ReplayFast.packedGroup 6 0x101c28b4411924a1ad451780c882a7105c0a984108dc312b4590449f802a0034563855a89272c4449441b5893e0d5c1a4409b82021c3c370865c80ff01fc04d8301036a1cf21f6c49307d902764938225013923be49387ff11dd16e62a888330b711e0e0d5845e8c8f1e0c492423d8c8e08f216bc92b05ce0b5a535c47909520e742334a6986ba2702083c92d06d2041a42ac92d0f2a210a3a0c6cf0bee1aba32cc01504862a8a240c65914ed0c7e190831f06c6093c3a042a189020d5c1504137913a04dc13d45ad90aa16b252ec37705fe0d320ffc89d03fd296e186879508b9295e620892b0ef21df454f894894a70a34139895d125129464538024949b09241404a4b85ce224a51dc0f9006e03322afc99b0abd18e647e863894730d741398a2289bf052c26f49ef92560ddc4f749fd81ee27f2518c1570aa91ed63da8b8514571c945bc444b925222d42258a81124928a61b18836824b088410e4077824a01dc0e9405f8032008402f431394f21a22188c3130622073a0c4c3a30311062e0c5812515b9285623a838d08c51de63bc8c41189915de2fb87448a370ff428d41c38d6614fc47a81c28ae715dc2b9899294270ddc58641e9939207a2502c9150a51259e4968559103e259a470c0210046007423988e28ad30e344e5421f843e089c49c41a386c215a203ac0c7033601d209fc13f124e1b3c47088330345280636785510db127fe5c28b9a93ef0bfc239824512f516f63878aa68a531c5c4ae417b836e14a2051c5e309fa16f203bc077014605ea4f7c92b04ba27da0f4c5f903d225aa410c9090d6e20823bdc9270d8e15443bd49ed8aa220cc26b49eb8d8e154411c454780960b3a294c48f0a5114ee29d854693d329fc49449db92563104501877c87e30fc449349d1825600a24e1c12b02ed136e40e84da8fb3214c18785090fb11dae4948369007a1daa4dfca41090604ac045802909f516fe329896a84b31fa451c423f847e09622a3c5bf0fd6151a4d0c9c911fa118a3ccc7950f322c7a212c4f1084905fe01d817e8e57019c0524719924e0df44d0871885ef1cac17b49019252093448049b98e2e290a4dac8530d7526ce0918017158e11d403343f989560fe24d4c38d07ca0efa4d2c2ff0ec525863ca89611259178614687170bc224aa2dbc9270aa220cc36385850b6d0e9e0d583a6933705542aa432d8e42000c1964991837a29424c0c9c911fa14a249dc08d1275216627086d88f630d6442c409980fe026439e44fb89f61ec24bdc4eb05a9259e3a48841011e03124a8c48f071a2662482c9950429068e2a881a288c323f447b42d585aa118247bc795108e2542471c38d0f630a042ea87b0827317e409c866e8c57093c3154859924a12f442c82808e0f24a43838742808301044944887808a09ea3e2c65312090a9e4f7824f054d1bfe23a81ab0dfd1476493857110661472304c27d0a0a182219ec339163a0cf20adc15b125908c6118892c8ba31f1449543b58ba224a21a5c34b07690f6613983d8889324b440e84488de31bc449646bb8f2229aa0d2c1a5110d0c1e18386ba91970c1c47b41df83be24aa160c2c11259070e0b481c285eb264417a45cb8f22172a3bbc7a50eed2196324896690570a2443240db875e036a32dc65b12491f063cb882a83fb07f449642e385c624b21b6c36d125914be31e852e8f731b1c3dc467782ce232a294c52908b5095612a8676898f131c493469385161f022f9c6930be5094647182508a2b0e8428a46638f2e198a20ac79708290cb61968ca292f3008c00f8192928300fc062482d928224b2052c3bf014a05ea166c2850516227414288a7132a04da012c2d7004a0b323f7c92900761fba2c9c5930f851fbe17082a8852f1fbc416829692cf244c17e43dd87c2259c1ee497786ae0d3c1f247b184960f020f8c1f112ed0cb665289a3065917f649385050b0217f2052c0290149041e496824d0f6104160838adf020a1752258c4b112f1128e493837700b20182150c4a305411fee1c584b105121fea4bcc28913ad25de04581cc8e0f269439345d18506174438343e78f220f9a4bac1a513f6074a4b7c8a3007a24a23e9c7d3125d257645185fe929711e40d58976927706ac23c895c926b12bc488845c9237123c4bc490192520b8457547c38f860a0226cc2810492136247bc6bb107522ce65689a891530a0424b825b1135224e17289fa90b302240644785813221623c1c0830191056e35f815a870b1e143c18384911324b44bd831e910b2db45c387b490df0a3438b854290d70df44198348864f0934193481f903e27b2434c42b02f517ae09e85ea80cb2974032865a90cb0a341398a4312511aee1fe8769166a2b545b783410d760ed2427c475071a1172401c92706ee21922e2c6c710e9103e49385c50e310d2e207834a8ab702042ad469d85de0a621b1c363123514e649788330a7101d63e78075145515d640887a50ae90bb621382ec8abf089444e8218876b0ff43b48b3515aa146c2af88f716ca103c1da8a4b0d39106e20d88fa8ff7105c47d47df8032006c00e85fa8eff249c497877f0aa20baa3e9c37d06ee1f823e5c92f0472213a3c2c8610f0a0e123e2c0f7097a0bcc12d82ce8f87175412d83e087d304a41f483ba8ab704ac0e742f385e6156a1d8c79114d1028605083b885a3) (ReplayFast.packedGroup 6 0xcac49c42b5985224a44f38c85192e1d9c4f0846f0f361a1c09686010a62342c56989ab116632944d187f30ea904663cd879281a72b4c3c4401f874e0ad408c892f0b720f9c363814b01a6007c495447b99da33e41f5847a8b73249c114814b03561b4a26cc42909b10ad61c68119125a1e84495892f0f461e941ac8649088223f43638551056a0bfc09c85b90a72097c04488808f4724b44958693095a27da15ac14b056904c63d9813105011e864938229029606ac369432f8c020a6a191c601025905660c78158811324b4044832f06451dae3c0885f0a461daa3c9c6870f13342c3c4812c88f71dc423d47898a62180221dccab08751dde4ef87a28ee325fc3d14767993a32c23b2cc9b0f111b863d087708017002c3b845a98f4216a236ac00b0b511a1e69c87928cdb34e43b346019a721d922dac08f0b690dbe1b7892e8bd7003c53342c78fca0b1a034c069125914de29b892c8aa71c5c300451f8c861dda28cc825125907be4c3892c827f292c0f7413d827604f409f44f7828a17aa228c553124d10660ae868685431064150439b82a20e6a0deca53125505761fe866c823312b40de83090616057408c41bd82920466256892b0d2606f4495869309ee114408c84c289ef1464497863d139227ac4958b210f7624a43708a2909ee1b520dec51f037a130a28fcb210f7624a428c86e1125e28a43e8838d0a3d1f4631e85c509ef10544898633127a1d3c2c084f709de1c6c3e846d58356213a2abcd0b0a6233bc2ab84230da914662568519124d1b6e22086da928f06ac42746e192561b84496415982b22b52263c9270aa2131a47cc71714c90b8631e82e08a3306ac28c46bb91f2251a069c415122a034c35d41bd837a046249fcb790df626423d8c41f0d391c3e080870f11c51bde3448b168c7f093c1dd45db8c7e09f22cac9c9132d13d6424859480eb13d449f401f924a24a401e842900ea09cc1ae86f68033008400f80190f62249213ccac30bb62b0208dc3a30235090e13c803d0852090c54840eb895a03aa443c8a7110d224e3078b1880eb24941ae803d085201d2447cb8f0d1e2e32011c02300421f320a7c14f02be25b23c5c16702d225b200dc01900361f321b7c20711fa1f2a0e3c1c706dd06ee0e381bb0e711dae4f08d390f15180645188090c010a96494803d06d209343b5898305491e5e0e389f48a6f14dc3cb872c892312e42a484908f8f245435d46a38dc62512322c4c3029103ae1c680ea8c2b23a43ca87c6892f20445144325966a224a170c86104a900e6494827305c200e2158c6a30d4e223a069c6450c2a0fea050c92d08e610a41268355064a01a413980a1092e034c01d82b080bb249c1bb805d114d03ae17f84731395017602e80ea8e9f24b43ca874e94cb228c2f288908db71b6c3e14a5d8312130a3bbc8e70eed01a6126847300d1294e15984088c3730cc30d4447992e111a30dc9490c350c96496824d08e60c92193c483064d27e6221843713f1235e21584170bfd100e2f484028aa717a42a946df840e235a2a9cb2d155a249454b89210aa61b7a48cc2ff06aa09fa204c35f12321022527cb65136528b63c885449407122c2438938904b0234412474f8e9e24b20c9c5e9157a100c080819293f3183c44745a18d6a2d9444242ef80b60bba208c08f0b4210424fac1bb0e4d27be20b8a4e93db249c41985850d8e27d23f9ca950fe60aaa4eec689156e040425b41a9835201f24c3c81d0f3d1b7e55e8b41167e249c55686df080525b64fc89290dfa24aa3e6ca031255100627a84008ce72c741fe403986ba00e22f4cb2d0bd1186e20484f598823122169c2d3130e0b3a076c92706ee03b2201cb1d0cd9005e33a861b0ce500564958017002a229c4f7404189ea01021fec3fd15aa100c4b6851a82bb05743e644d98b1e1362246cab7162d1226244848d05b900e601c82a893672c244ab883b0cdf07d433749ad924e2ab449085529127063c56a421b8296086a29ac92d11ea1d22177c0590c490b1e3f4806b0a6907be16382ef03dd0b1e44982c68cdf2de455b449d8d8a19ba0fbc1f7093925f61df897d0775034e51680a101a526465c0869a8c0b299449642c385862b54201896d086917a639e8b3508062c7421a438f925a1bbc47a8605071d112e2f4844a82b31cf40ac440998ca102249fcc65127d1006632840092932774627477992921de2202cb99080920ee5cc883a867b0cf45b84961867a2dca005c33d00150ce619c8b7091130ce45b947a18672002a343c9ad0d0d1a264d686888cdb26b45b743fd87fa19b23b4c3fd0ed10b0e161866c84630d64118431f91120c7a3bdc77b125d04de4ca813683ff00340ff4609895a29721a5c7ff0c110c1e183834a8bd719542f545d9882e17622dcc5b9125d1d861448a528e3309cc534405f803e017a26dc4db125119664f6892e8ca30ddc38c439b873626420d2c7a512c105261c681a48233052408c4407851a101a240c7a1090116b62d689248023004432c454b8a9619443b047c1801e26ca320c6410f810d064938aaf11be0d02517c4b90a8927fe3d6880e8e7b0b0c3b446b596f21bec4ff453b8d0214ea2e3c4e10b8e147217ec63d0d9615bc35a84af05f91ad61a38379125d041e49682ff020d081e3ca892e826b11ac10381d2823304d408c44078886))))) (q (q (q (ReplayFast.packedGroup 6 0x91407940ff837a0ea41af40f38ea22652070c1ab022d035e1bb854281730d3c1a640a586e20d1a04bc39313de22dc0618417025611d40d581570e5502562ba892e80a715bc3298729068500ee01d87fb125500ee01d80530356213c185830915d900ee029803b05fe251a01dc925125e00ec362805308ea34446768b65152e19cc5b68769067222142d4892d18f61be440e80d7007624b449786f918f6014c23a8d1112562a5c3b48b65067219cc44285a90d1a323c5bc80b907ce24540d58aaf05aa2854620883d06120c2c21c8a570a8202540d580a4812b30a41c68c7b08ea1bdc095861b1866073c033885f1892025423d8097192e095c6428ac900461f3412983e88173014c01d892b196e06ac50a80a5185202e206bc9270ade0f9c62083eb0d1a0e341658cb7191e2de45c087f319f2101421c8a570a821dac0de8b17111e26140d584bf0dd21e6450b874c81732a5c3b48b65067219cc44285a90862014c497892d16da1a345bc8b81191e0fac67c86f918f634446768b2d163a146c3dd87790a821dac30d83a906be287462040a584e60e341bb8475025621144be829d07960f1416c804b00ce136201dc03b1255014e497892b124a0a8c05c892701ae014c4968245071a06ac24180af105e1424095875111c222ec0338995014a023c2158143061e28642ff89130c6d014e49782a30172249c057892501ae20bc28485750aa21b3c495881d0902216413e8a1900021b8c23a81ab071a22ec04780e1025615ec14f8053106d038607082ff063220da070c5c90e9a231c3e4844706dd035e01d892a815f19543a0403b925209cc1c681ab08ea04ac37f8429085a0c444be8adb063a00ec3f783e302a205d41a886d7015e280a05cc92501ae24b415180e1125e03cc495824512220e340d584750dfe1d4457689950c1e194c36284cb137e1a5405c85d881af323c079838d035611d449588bb01ae04ac1c6847504e618c414f89c081af30a406b8751134a0c6418d86090782229c1e6839a81af249449780e101e6310415185750dee30cc62486f912562a5c3b48b65067219cc44285a916f22abc41e843914ae0acc2008781035622ec0478857163a33e41f58d1119da31ec30d885f085e1e6c12c84cb1746035c0ef80ff190a1d5c3aa82bd087613242ab425991b60962188c38d035611d4095888081e724a41c681ab08ea04ac03384d90fbd03864958377071a06ac23a812b1176038454b876916ca0ce433988850b522db41518b7917022cb458e851b0f7610e4492892b0c8a30a43bc81ab1176023c095847500ce1bfc0798c8f196e24bc6888ced0df21e54188881d18f61e742a087810a46310450e831516ca2a5c3b483390ce622145b682a316f22e045968b1d0a361eec50e8ced0b5210e43bc85410f02148c492892f11fa34444958653133e0aac25b835f156e217c4f0832b190a2b246248c330dee2c5c2b787f113090c565d185e7081230cc42f8c4913c20cac2468c8481c324b417f8543134a09143a888370516122c4ca834f062a2b94070464586ee18c436640f392560ddc23a89290d9a03cc185857a8c6311d4079830b0af704ac214864489971c5c40887a5122215ec3e286310996201205cc3a5132a23f412a86750bf2153c2f580b9061d03fe59680fe89971ac435b84ca88130d7c2048023003629b44ab431182560ddc24185430ea2091414588a7111a23041888319106d209624185430ea20914145888d15d90a8e412892a853f0a7c15183b88fe72a5c3f9892490af2cb454b8b1d0a36215a412c19f025611d41c688250dfe123c033828b02aa279401781d915f9220e54b89ad12491b2624186c88c63183c44f88ad0879179e5b2867316da2cb458e851b0bcd123656481df00462c1a200c63108021bf444143a996ca008c00d878b14da0a4c24640ff952a008c00d878b052629b407f83a89103019c26c40ff95862b0408080ff05551bde5b28aaf16f22cb454b8b1d0a36215c493867316da2e044928b170dee08d413c85a290b320bc25d827c8f472a1c14146f796ca2c745968a970a361e8c3398b6d17022c5c49886f690af2c743d1483d96ca2a5c3398b6d17021da419c8885124a1a6c20285bd06251fce4938aad12420c4a337c69b0cde1012322c9950fe500361c684ad03421914006880a904b0e340d086448fe7253c446831c8b7b09e42de432b99da0fac3b88cf90992342c647832a889312fc22447d1911625b23d1ca97124a1e8c55b47bb8d3624c43d946f796ca2a5c3398b6d170224943dd816502ce08d437b47bb96ca19cc5b68b81165a146c25b89dd0f751bde32e86f68f770c1c2de8b168f671a6c2028235096e2ada3d1c88b0d1227740b3865c8b472d945968b170b460c1a3d0ca0314d51e4e17f81488f131d445764777895a251a2f3cb791702255c2f389b28947249c11484a28d8700fc4f444a7892a20bc18743ed86ea129c1f646218d86187c310885910051b0e30f8a008cdb23642e545b99a221e4a293c4c91a1614c43c389ab0a4633bc3bb8cfb0a4d001e361800688f733b43c382bd085e11ea292cd110a61111e41e8857038e0724292423d84ba08f208ac11506e227ca191c66d0645046667c8c8f037a217c4f0846f190a325c08c432b888e11fa08cc9ab15a60fac08c40d38d0e26ac06943298652) (ReplayFast.packedGroup 6 0x12b400340158c2e1c6c4484007800e123c4928017002a285449480d3011e22ea00ac793000f24ac497803b124a24a449680170172014c003884f061a0c2418588a30036062426187af114e015400a844a803731040038927017224a401d892d07ce32dc49280170df230a454b876916ca05d419c80a706ca10c45bc8b810d8e15bc4908aad00a620743778c7b165a1fcc1658883080a1de450e80ff0a821e1c427830d06160c240fe8b1d01ea30cc624801b073a10dc14481528037344408c8ac90fa2006a00ac929125a207437781fd124e1b1c2b786631146286432780b50fc6023c45d4007924a005c05c803b00a6001c00a8041125d001e4978c29152e1da45b28175067219cc442843116f22db45c080b9165a310449280170076014c494892d103a1bbc63d88a30cc61be40618007124a005c01d892d0172198c1bb8929103a1bbc146871714320a4432789d70b56130c0fe80510be20182003c7f513d21c1c58e851b0f761de450e8541000e0e7421b8289109e0c2c1848152800f3444502895d113232dc484890f19f222b4427830d191e07f41608475071a268400388eb004615442b0823705062adc4f58a1b00bd001e49686f918f6005c4928a730ab217243f287e90d7e166c2c6806b0ace001c0114041831224b449488a300b227a442780410616130c45387af009d0166496866300b20ddc494881d0dde0a3438b8a190d5216ac327814d009e07f4020806191e2124a029c92d1226194c230892e807724ac08b8925002e02e401d86531226211c17f892911462814307895d0d8a1d8406b8a55092e21bc49386ad125e0df432885510b8a164447e80610bc500ee05c8929124a24ac144839d125e0bfc53589c9022e1b1447d841300a6055c15082ff024a00ec3d04053924e15444178575015e1424029405f96ca2c246208c29149e077c2048c33190a1d9464b876700be328c15a8721111e1b7207acb17046a168a079c68f0e05034e496820703dd008e5968a970ed22d940ba8339163a0ff44428431188224ac6478aaf124a2de40f686f70ef230cc30d854118921d9408c8ac90046053c3c587050526079c00d40b981720bd44a340c392522074424884b04fa286421240b99252005c49280b90a0e03cc49540b9925a081c0f7808f117502d60b181bb0b65029e492892712422ab454b8b6d02b2114203ac92710661f82031c063125d018649486eb119e1ce202fc9e10f0e11bc3cd80d280bb1124496404d825611d403380a7108901160458a028087107c1dc83bf01860fdc140403b86e602e200bc03b002e04ac214814b02fe0c42013c27d134e17dc12a4017925600ec0d38017004e1ddc18584c3114e05840224027925e249401d892b1252052c00b818d025621a402f80270ff612b40a58b1b042e12042a8860b09aa02bc30c861f1432145a013c03b1256005c49383770a5a010c013812b019d005e497804d071a11d401d81a7124a017c494881d12561a343c18777095a272418584c3114e0a1c0b08a090256283c28383df124e15bc12b855100ba269c00b404d8076052c497803b00c224a4026805f007624ac1c6847500ea04ac0cf8ab900ce078436d4075924a1b1c2a888fd0ca615bc40e867500bb06ac37f826f0be50136095892b034e11044938803094601641bb8229026202d4453805d009a11d40e74061925e017c030892501ea24a412c8b1d095a24ac3fd8d110076208c03a40618076069c49382291256249c1bb805900c2110426f813100ba02d207ac03b096a244409480f51a222c7449780758076086c0c78cb7174624ac03a8c7b090609140d5878880eb33b44958a970ed22d940ba8c29070e0ce401d8aad124a249c4908159110a2b5c52b8c41143a2db413b89b3080230cc20c8b79156e077c03a805f0df21e1c2918c850de6278419540f58ff624aa02fc03b1256017c49682450906069c0798751110d033e0a5817c80bf24b4364805e80c71e9447e853880bf24b402f80628117107c4d44063871a06ac2568a3280bf0a7c496848300be022c0958a4103e207340d68205125e154447e899c80bf24b4495824500c600ec0d38929053e120c22089250baa1d44453827b1412015449780cf04462c6c1f684a500bd033e49584410ca6154447e86c70b8a005c09c818b0502033c00285e30ca1018e4968063035612b408b4063807624b44958925053e018c494821b01e624bc2ba84ad0aa22094305821706fa135430e851080c700ec114892b00b224b42418377053a022c0958955039a018c07a429d807624ac496805906ee08a414e41a9860206a2067c92d12560a0412d80b505a60a3414588a705e6033c24d8085063d0a8e454892a853f00ec4938229125a00ec495892706ee0164251829d834e120c495844101e61d4409888a7016909be13587f080372d94564887b00362a9c26e426b811e22ea12cc5710b95095e494871509b5077e620883b072e077a129c24f04d5092e5c68b8f0d16261434a838283db2d9455782c316da2de45c08a970ed20ce44428927124a1a6c20285bd0d1106f65b28b090cdd04a625a8822814f293409480a712f900ee256803a82eb0ce42d4414380b618ba09fc2c70c51017e095819f09060914079875100be1dbc166813703da04fc01785df0baa096c12583b704de107c19440f38906)) (q (ReplayFast.packedGroup 6 0x23ea00dcad30f52006c011400d908e0032011c6870a620c8c257832e80370fac685400d922214a2003c01b000e008c006838d125e0f24257891309d1008e011801b001a244c34640238036003448984af00460e345194023801a006c35086ab124a24a4003892d103a1acc29f84cf07a2008c186892f101e297c37886e3004d008e006801b0d421aac4928929000e12bc489892d103a1c7c359853f099e008c24282d4804724b440e853f0c7a008c01a8283046608443a38675061a1652011c92d103a14fc2508a3713a624ba00dc01b01d6008c4928929000e003425780550036289c49388d1125a0db4371882f0156125449740239252001c02a800d11a224bc00d84af144e249c02c88c3121603ac0a58613124a094449680230a7e207427984fd0e5a140410c86b9045e263409f4059801a12bc283401b87f2015400689111a22232446988d1174612bc0038929124a021410c822f044208b4403883f02a20bd41c684e3125e010400d805108e61d8c24380b900be058c279892b106e01641a789771146280c38083b50e76107c14c824f02d60f0a02fc92f000e003402a88d3095e24440428219045e23244038041050620fc5d188d11a22054417a801b1252138c1168221124a02b405a89ff1252228c05a820f00bd02b61c68763090e24ac02cc0d7114e026402c401b92520fac61486fb152e1da45bc86e1070e08a433988890d6a2b5c3bc8b2d196e24944968c7b00360db4011853f103a1be42a08ced0dd21b8c13c84f310f233e464787810a461e6c05680af122d02b65578403015a30cc30d885f13c21324685847f084633bc4d58c97190a1a5c58e862c8173125c49540b59252228c2f686eb04ce1c1c27882630bb5029e44f8366810b001c006805511a6249c25780a70a7a2494494882f11a214cc461892f015e18e413e8685000211d44ca812b0cce075c0428604814f0034257850680c309a4130809080bf24a437585610e0d014e496838d091e1af4517405186ae0bb2020c5490d022672011c92d103a1d3a00dc92d0a7e034a006c92b0082001c028801b004624a4492892f103a03ac42a851510ca003449340518d1a008a020c92f0036001c0208023124a28fc4938929092a20bc4e740418d1a008e49289290036001c011804107a224bc33186328083001c0118643124a24a400d881d0a7e24bc49e88fd10a212b429e80e91026010427389cf05e215e44f884bf00be0a0a020c0070036008c497893d124a24a40208051094e249c2568219045a088455788fd0c8614f440980e9040e0fac3fd8cf919da0e945d18cb7191e018423982ff00a620da030cb79152e1da437d86e118520e1c33988890b422b5c3bc8b2d1a221be44928929103a14fc63d879d0a82197411b8403015a30cc30d885f13c2149c64b8c850d2e2c74316405f8dd21852029c31712ee0f02028c4ad02960852020c64308c1008e0118925000e14bc02a40238ff612b400389250046014402a40238036001c02a8925125e01041c68c8f07d633e42b78aaf0d8a0f24011863d1a2232dc676805300aa24942b78a0f124d014e6148b79152e1da400386fb0dc219cc44485a108622cb463d86f9124a24a440e853f163a146c0298b81127e1de42a0876b0c362c5c23a879913421e7440982370cd5015617a877680a72a5c339892508062af45618ac10202175c25b40518d66224a020c9251252001c497838f05fe11cc25682d48077087c10e401b8ff624bc49680eb18fa006c5d18c29152e1da40288673111216a41c385a115ae1de42a0804111fa001c3218b79165a12b449682ff007611cc6768d11125214f4074881312da01541c683eb048a33e46478053124e2abc271805f1252001c020801b095a14f402a8053124e08641108925125a0bfc24b84e306ee190c01d8473071a119c243848b048a23f440980e904a223540308995051e026418784f100b215e44f882f70b5a2014141805b105220c4133842b113e13ec430810315de2672030c01b107d017e46b858f18822c74196870f143a1e04201835f015a217c619842f18921e6c5648c85192e0af42648d0b08fe108c677843b0eaa2a5431684b703522bb202cc377071a12b417f8473106e06d41a789770e0224e420f84fb03321a72029c643124a094424a84a7105e1d0431c8a190e221424341867d0c9a22c44e3881910c21984332805280ab006c256895280a70a5c2d2803480a3006c0a584ad0a0d0106256892d05fe11cc16a403b800e00ec494892d095a010427a89b9148620ac38d80d70c9624b40758929000e249449384950e822862020c03b000e239c42389c70f561eb4178403b895a045c496401b925e24b4075892d124a24a4003801b007601043078865124e23841f5838d08e633b454b87690ce622242d48aaf19f219243598b2d05fe344463e8c2916f20f242d086fb11fa1b142978b19086212b44098cb71286138c41b846712da224446b8c8f163a122c620858f0a361df4387832d0326150449f8b81143a0d7c42f89e10a4e325c6428ac9189230cc58b8691032e25dc0fd404f824226a2020c865124e183c4dc882b095a035a01dc007003624b430780eb11fa2494494892d0076249c17f84ad09c601044a186210cf1010649286b3163100ee3dc8924804712b41c68a32803724b42568116800f) (q (ReplayFast.packedGroup 6 0x5c02382ff0142001c023892b095a0bfc1aa883700d224ac00b804705fe001c1aa800d0059006e4ca811a802f011c17f800706aa01a400d8927124a005c47484ad125624bc41b8481122226d4042401780d2249400d8927008e001c00b88e5108e12b44958273125e02141cf4047924a24b4023801700d223a4321838d0036249c1038007095a1b3c4958273125e154447e853b00c200d42e084fd08160df454288431089018649687e700c101c6488813d139d01860308840809f132464b8141135604c4038812d1a1204e2023c01b124e1b3c495892d00d223941038007124a09cc02786430a7e17b4497855111fa256429d8047006b00d414180a58bea19ea027c92f014a249400d8927136e24b403480f511ca211c495800704e612b4042820712b215440d586cf0a0e0544309815509860d0c1b5837d0cee102c27e8283009e189c37385c9011e22ea052c92f124a24b403488e5040e256449584ad0036249c367800704e60b2c0948283108e021407a81ab0902141c0a8861302aa130c027836b0d9a0de4282827d0dce09ac2e4404789fa0b2c2cf862706fa143c0234085922215c44068607076101a6256892b00d20e7402c800680ef249c4198473071a05ec0d589270d9e154416a8981060628042fa82ea80d301a425680e080d301a425680d7000d01a6496892f0df224ac2568077191e31ec54b8769124a006c4938921155a19cc4448b1d023e16a42b78ba315ae10e452b87530ae232dc00380850ada15ac62082730dfa33e421685070356052c17a8b2d06860dac16a837508d60294465806905f217b429f89930966011a03bc9250036249c367892f059624b43bb830d00ee23d429d81ab12b20a0c0e182f480ef1ddc184830b000e06ac4ca842908ea04ac03b802900ce02b41404129925a05940b387d3150a04a209fc7a90b7101a609f835f10be27842378ab11552325c4d58ad30f5204cc0a7812c805b10a4034802c829f18041f58140829b10fc11383ec828717a439e83248283342c292413f986a252209ccd11156504ce68886868263344432f411f82ba0d9208cc9411249040611781850285017e396805e8043241c01040d389560462061c6c50a7902d61a08927155e237c0ae4009921a0022028c4a500a1028e0d98ad081270b4c495407d848624a2027c14109ed00b6126890114b1006e256801b000e2464495402781be1072004c8b10011008640a88a10e6d006e496892b125e006c0108027000e2494016864311d2081c29f84ad06ee09cc51f8a8510aa1454275853d043203a4110822d098201f404989d7089e013a049c4e71222273c2bc8611026101f60038273005a13ac28f89d706162bb2013c92511d2081c48980d312e1008600384ad0042006c492892d095a24bc003892b0c7a009c1bb82730d8a162c54285ab06120c2c01680c300fa04dc1cd85f904aa001c49288bf0cd2213203ec9250d6624b429f88f50386011c5398573099d011e49688f514e1009e00d852f1249006e256892f125624b400380170036009c07a891103560ddc366830906162bb2013c027000e24ac13987df095a10b40d580c3010a0e8c0a88a49024a046c38087c10545009e003801b095a2454010c1ab125609cc216883f043200b40a88221045a130c13f82d506a211ac16e87730e02226c210825d04b62bb403e85fb07de064414c401b924a24b449784ad000e24ac0d5801706ee09cc54280b50036081c07a884711ca1184305895302a2030c303889104d6219a00dc007085a24ac1398377095a283c0d5814d000e12b4495802d0356053c58e80a3125a24bc3c88007095a24ac13980b506ee249454287df141e00b40d58017191e31ec331860f0272006c64b8c85055e1bdc2478723044a054426182ad05aa11dc1d087bd03fe01f404f81c5012607ac02381330545006e496892f0df2323c63d800712561bf400b837704e612b405a89250cc6183c09c8c2b18822a5c507867301462cb428d8027143a0d7c42f876916ca0ce4442817508621df42a08781155e1e4401681ab0036110c4ec89e3052204fa00dc007125609cc05a8d110fbe00b400b8b65125a24bc37c8c8f18f633e454b8925057a11bc00d843b0eaa169c09f83a30342047c0a88b7902360a8c01081011262019c26e84851629053e41f81510986213a0a6c9d701862c14042830906160e8c0a88aed0c1e292409286c50da617ac380822d0bf21dcc16e842109ca226c02d83cf0c5e067414c4027955e2a5c3b48b65067222145b6892503da06f40fa89791116009c34d413f8986213a09cc8f91256001c49284f10406061c2a940a3925a001c495827306ee24942568a85085a00b40d58017125e028c10c883f044208b4073815109ca130c16e846b05a9028e2a885710d9e20cc49687910cc61f1c148864f09860b542428959014629ca098c4ed09f20bda094c7a3125904661ce80588207218c42d889481eb081c42388e5122625c206bc1ab00220e3423a8a15109e04ac185897d15b6265413d83cd0bd5034e35989431125030e01684c313ad013e2148b05010a00b41ad804f098502e625989450e9502d61ce841a815b092452c40a5967e2d040cb860281370c1c1cb408584e60d44052405f854e1d2202cc2750835001e0d5800680ab093c587402781361062011c4170716) (ReplayFast.packedGroup 6 0x874113880b124e2a0c17f892d125e017c00f80090c1e24ac247803307ce11b41c682cd026e283401888b507ca016c03d85f90c4a247c22183dd05921c4c037863500a501be31d87ce80d324b4377860f109621242f28a190ffe0d2c523815680c7006417f892d0dde228c004892f124e1054186805f007a21b44b387db097e1ccc02886ab0b0226f2019c01906120c2c4ca81b7043a089c405892715060024495846d12a200cc432801a80a3249c27e82cb006a0fc200cc92f003224b402882070eed01463bb892b00a220dc1ae8929029200241e4807f003224b4514891311d224f43a7885110a6000c0318343051a20e4145828500f2249c1c688b908ea01942ea83cd07360b42032c929078207ec129406386fa0ddc493855111dd014600c892d00a21e444974051925e0064495800900a214bc03183c90eee24b413888090e2e183c319874f0b121cc2031c92900360d7401e82730e32196c14a834d055224bc2db806f06e20dd416f8111146a1192028c019125a123c004805f0c1e24ac4a8838d07ae0fec00d805107ce24ba028c1b7124e0894028401b925201940514019925e0064495824508e62c843d2897b120601da00cc92b048a0e343fd847308da03ac0318009164214bc1ac806910720b54233800d125e27242458487079201bc00c875b02ba238c20f895b0c8e006c453406f924e16143bd406988e603ac4958b2106b2017c00488dd138224bc1be892713da0f24232858509fd018e152892a80bf1b14004405188da249c4818b1302a2130c1bb80ed013a2544247814d071a1f0c1408a63086603bc04f880b059a08fa004c1ab00110106494807d06ba00f42c3899502a60aa2004c00905ea1dda01ac5d30cb5004e45186ef11ea1e4440487170eba01fc1bd4009925e24ac0ad80090026018c321811f015a03a40aa80c309d620e422b823e802724bc495892d002600d2004c15b125e24ac004892f1256056c0db8aff133628c410c87d5124e089c009892d11d2010406b800300a2041441b40419256004c49688e9036e086411387d5034a056c494835d007a09cc436846d00fa00e4154842905ba241416d8489112e017c2348a630a060a043f683ab03ed002632188fd008200d447480711252002459080d7071a06ac0ad80711252190c49581a5003e1f5c061806f051a138c1a1892706fa154427e840b038221fc43e893c80c70a540ad892b036e2bfc4cd8a31002608643ea8927044e01a403181b70fae23a44958911101201442e580370b0615fc055830f071a051425d87111266097c221886d03460f72031c063106d01a603e80a30a062412031c35308da04142b481a308d228d438081950f6100260ad80711252018c474892b034a007c48880090e2e24f41d2885110a619b449389030112035c034815b125601c449488e900c6244449e83a510a2214c33689270112035c00188090e2e007c41c82850fae030c482828f0f0a273c2ea84ef09f202642fc807b089a0f041278083115501a64e0835301c213ac28a824f115620b443b889f114a1fa403480d081c3056c4958071125223a40d28063122224f41d2885110a619b4493808901ae000c38b801f001211b43eb8219018608b411088af01a214541e08af7120a1134219841f0f0a164a068c9291012093c455882d038e227c452887304550266312887313150226481815b06b211cc122809880e324ac1ae8719106e249c306807080c724ac0d2851f106e0d7403f8928806b24bc495892d1642147c239835902b609141c680d1125e24ac4968b210a3e0e344708643034a23f423983590082056c3678a010aa2038403186390bf200d404486850006175414084fb00f6049c0a3845502de0852068c927120602660a7869f09d626540688099006e05cc27d410586a611b40db848f071a068c2ae8701027e0f84281825d026d01460db87d7034a24444198aa10b0615fc187848f0ad20e343888443027e140c166823d026d004e0d28b211222004c38b805080272c842aa8aff036e004c49440a392520d7401e8273025d020e4398623092501fe2f6823080f32144307878d0e6206ba028c24501461fec0a68051125e0d642aa899b0abe184c4ca849b113a249c03f8079010608644358a0b03ca076c06482bf03c60314082817102da01ec0a385ef0502110c174415d8eb6006423984fa82b7116417a411f8c8619fc14a80e9023e23f41178927133a0ddc57a415988860bba029c1b700a501de3fe80768067123c1c6845f147a24a4139835d05ba00cc156891b07c60ebc1d983da823f23f43218551023d055e01f84bf12cd050e496868109220b8a05ac0b5124e2c5c515814281af035c514874e82a70aec4c4411983361c3207ec08f0b3a0462009c0fd124e00f41b4815102aa265424c80830026171c06640d18106004c06880cc81af035c496414f837e13420a1c927155e237c348413f93321f0a09ec1f9127104e642f8397002f1cbc00b40f1924e1b6417084e101e20bbc1368100823f05a40b2815f0d9e00d2070c8fd0cb1035e4048a2c80ab1d3402a872c815b06ac10a40a1867a1b52042c14312c101a6360815a80b32394042401793c22b4c00b404f871a12e2023ccb713c2323c027402d845e1b2c10c401788de04fa003c007002e12a41ce80591255005e1c680071256)))) (q (q (ReplayFast.packedGroup 6 0x6ac016808f010e11d4026800b0dde1c240e483f10ffe1a942fb878f12d5002e49384fd000606ac512812b008601c43c189130a26002c36f87b703920fc43ff80af044e25d2026c00300c10066026892709fa058c1c881ab005a0a3403b83910356249c01687d7051a0f9c38d8715068e0df423a80190ffe1a9435588f700e9006600c877f10fe1e0c28988f680ef24a4028865b100217341a3837d098d01360268475144a22ec095846d125202a4043804307ce1c6c38a8a0d068e01c41ba878313f624e428981350c7101561468007001227940d58927005a24bc49684bf00aa249c496892f097e0244003828d00ee098400481ab125a207c3a6808f117501de03b8801068e0df42a885ba80ef001c00481ab1176249c496892f097e0244130828d011e1d343fb834706fa13fa02ac28300e60df43fc8a0d068e207c1ae8361125201dc047874d0e5a11d42e7862b00aa107c4b181d301b601c410f8783118e267a03bc009035622ea03ac7a70bee1d12030c92d0e9a173c315893700a900e600481ab124e00b4497892d0ade0b2c25f8091125600e44968927125624bc25f809102520a0c03086ed04c6121447287830efe19641be8a85068e173c1ae8076807322ec04780c100ea0a0c130874d103a24a401c804c80eb01d43e9834680ef1674249407181520364072893880df22344b2827a80c72a6404d405f806e06340674057810e03dc064404f91fa24ba022c613148500d623a849e806723f4497401f925a0d6428c401b84b60b5a00cc92709fa07041f84013825a12d414d4009895a0022005c78d0fb1002600d8019125e002401983c906120c2c4ca82ff125a0c344958035124e240c27584c303aa0494116846d0242002c1a9807f00261214022804e8027002c1b18033003224bc004863d00be24ac01a89271206130c1cd85f904aa19f4148801b05fe24b400f860f0026273450c86410a9e14dc3558699093a23cc47f89ba80270064497800900660f2400d830d001601fc01a892706120c2c4ca892b120613ac09281d5045a068c1b180130f7a0bfc031400b80320c241858995003e00d44938033002624ac48184c3073617e4004860f00be015c4ea820d125e18f412a812105fe006c148892d0bc201bc0058cb70cd2007c004860f00be006417f892d003624ac01a89271206130c1cd85f900ae004c2f0805d06120c2c4ca803308da24bc1e4830d0f7a075411688090a5e03ec031400b99f20fac00f80090c1e017c00c82ff125a006c4958035124e240c261839b0bf2015c00985e100ba33b449786f9191e31ec6148309061626545968aaf010a17a43da80330df62de4005843110f2083458e84350eda1a6c3bc87530a461e6c3fd846d0f7a07541168a99016a186c42f89e109920504098812d0c02244c227893d060a0c3c27780fb03f60d9a037c6b3103a14fc27988270d4616ba031c47500c9017610688a30dde1c9c3cb81cb0c5d004e00c892b006a249c48184c302420c24275830b132a046c3de801b125e002401983c905fe24b45108429002614bc1de84bd0cb5015e00c892b006a249c48184c3073617e409087fb061213ac185899502360c3417f892f00be006c00480330c7a1ef40a181d506ee0f24496860f097e0a0c00286e9097a1bc420883631036205c02b85350bc2121402789a1079a03c41df890f11622ad202bc92d097e0a0c3968005097a104201ac01b001200cc31e801905fe24b4497805f12560f9c01a89031426130c1cd85f903d21abc50a4035806a017c00480330c7a0064497801f06120c2c4ca860f00ae01bc00c892f003e002400d892b00be0c2c17f892d06122654031805d06c610542fc85f7073628642618287035e1b8c0ee812b00e101be3578a0100de272401884eb142901be03786f480e310ac4a640638c1e0a34453839b024217e437a820d0c76072c434836680bb007c27e801905fe24b400d8009125e0f9c2a8805f0c1e24ac1a382fd06fa06e426386f50ba617e4063839b0062130a02bc38d00320bfc496801b001224bc1f380330aa2105431e83c9061a017c495805706c60cd42a286f113621b8c3f18a5f0286281c1438b0c80af00d402f8009006618f400c892f00360e3449582ff125a0f9c2a8830b061a015c242805d125e0df43e581ab134101761a38839114e013c0f4839a80af0064497800900660f2417f892d097e154420a801b0c7a0c3402f805d0e5a151404780fd103623b42618291073628642fc825514021aec33e88ff0cae0e140534035871a006417f892d0036002449783e700660f24184830b132a0c3402f892b06ba00f41398a2110da0d1c01a8019125e002401983c900360c3403f82ff125a23d449580d300c500d61be805709fa0bf401a84c680af24bc2a8863d125a12fc3e5872d1392121402784eb005e015c20684d8803724ac4948273007a0d7400c892f001200cc1e483090616265417f892d00720aa403884bf003624ac03b8903148a0f6203bc92b05b60e34139803d06ba0064184830b132a24bc00484fd13da0d1c17e82bb056e0ae40cd87591311006e493890307b228e4275811b0a5e006a038c92b125209cc2148897049e0e341ae801905fe24b401e886d061a002429a89670e9a12142c7801b0a1e166432840538cb61734263403380320c241858995036e) (ReplayFast.packedGroup 6 0x12b40d582f5001a24ac41b80c1117500ae40f880d106e24aa014cae70a1900360068309095a06ac1858904801b001c00481ab095a134c0068475071a22e449186ff0ab604ac008c0d9015211b4072892b114e04540458070801b00443bb800312521bbc47280070012081c2568023001a06ac4958a29123a22ea013c03d0f7e2652008c00706ba0e4401181ab095a11d43ba8081004e0d144828155073201f4008870b126a1c5c022402784e624aa00fc00700120e444a58359011a00ac0038009095a134c0d581d1015202341ac82ff00060014493801f0ae200a44068929022e24444958273125e23741d8811306e2093419382fb004d00ae0b880c48053007c0d58005124e12b404a8116803f001c2568b211255000e0038009035624b417f847906b2023449d801f064201b405f82810052000c4974029806e0332001c007001224b417f801f12960eb40038009125a24ec0d5847905fe0d64046832100da007c05f82810216043400181d101be0014256898f005224b40038009035612b43ee82ff000a249c1ac893b08f20234190806d003e02fc14082bf0aea041c494402996420d24071837f0702082c19983310ac61a3c2478208804b249c2a880250bfa142a012c9270aa217f43a24023895a24ac14480228033194c43a401788ea2c7c45c852b1392194c4f5400f845e1b2c2694005800e00240d58005010e22ea002c1ab08ea007400284ad0356003c1c98b1f002e00240d5809702560fd200bc005095a00240d5800f07262c7c23e8417117624b4315820712e612c4495400f925600240d584ad0fae0064007892f000a1ddc23e892d01ea22ec512812b08ea156c01284e31226194c1c688b90e320ddc00b82c5118a10ac0fd83df13f200a41e5815114a1005e4d787d7125a081c047812b009e0e3423a872d0056057c00185d500ca005c514402b8fce03cc10984be804b06ac23a801d9252002452289c30ab6055403e827a803300142568019001200d400481ab095a1f5c2698221072200141c688b9090e122c3bb847508fa265409588bb125a023c103801d088624ac1bb828504ba1c4c4f980250f3e010a00ec46d0256138c1c684750a2e0ffc45181fb159e26a41f180b106e627ca00cc9290e3224aa00bc935137218fc4b9400f800a12b40a4400586120c2c4ca8005148a0062002c47500120c2c00c800f0f7a0e4400284ad125624bc17f892d03562794117801706ee1f5c00e80f50f06088449488a3149200ac3778713023a08b40168033010e0e52019c28105e60b9c172874312720d842f0402d91360f5453d402b888610dc21e8a0d14460d84380401d9256047423a87c102461cfc2ea82810bf20eec05d86d102b2139200bc005003224ac1bb804b09ca0124015812302f9001600481ab00320c2c00787bd023a12b44f28725072224bc19d892b04e61f5c49480050066114c3e081230e7e17e422285bf002e03e4530401780120f7c02e4005925609cc6148929095a00244f2822903561f5c1448c4107221c9400c8cf9067e32dc19d8337051a0c2c00787bd023a2d94050833d16f224bc17f892d0df2323c63d830d11be013422188ad1162014437788a300ae1f3402a801d000a096c1f9802d01ba03542e88aaf0e0e1d0c2f48a991036205c4428835062609042188405162e276c30d83970ea6217c00b402d925a24a445180570f9a1bbc6148c411256028419e86f918f6237c02082f3059e039c55785e9110a10c44ed875300c200fc0168735018e1fac4af87e90fca20842fa806b020101862f48835067a221449486ef185227a439d8a9910360c4c1258405162e186c09c405585fe24b41468337125609cc02889291146015c377804d08860cec0d580190616003c3de811d097a01041408055095a24ac139892900a20bfc49686ef03560cdc1858019001e1ef41868a7b006e28ec1ea875f0e3a118a02ec4070f85015e4fe86c300ad015649582f30a8e0a02028c04d088624ac1398929095a00244f281ab00320cec19b828d0616003c3de811d044211d43e081230e7e28541e683d5077e07ec1dd8051049e24ac185800f0f7a0bfc496804105e60b3c0258759017e0e2420f84271405014606a86e4809b24ac1398929095a00244f281ab0fae006419d8337051a0c2c00787bd023a08bc026892b04e612b44f2822903561f5c14483910e4a0064146830b001e1ef4117892f05fe24b4186830913b21a9c45e892903561cfc02885f900ba12fa028c00f001211d4081812300de28444b4885d1131013623a87c102461cfc50a85f9079a0f541e982ef03f60eec049824f01660bcc25e87590e0e00ac063404186ce1c1c01f80c6805b03f439a85ce80330c2c00c88a71255006626188cd1255002e4978007001206ac496828d124e002c0aa8151098624ac00c8007001605540a884c3125600240d5892d0362010426180070356249c016892f125a0a341ae84c510d61fdc400807300a20a0c25f82650121010649487170dde28a448e88ba803311d451288bb0256156c23688b9011e021c4ca804101b208fc38b8a0d14520d0c1be837500e61f8c0018043027a0a02005c92b051a001c0048391007227940d58927005a24bc496805500060064003800903560d74494871b0e2a22ec1ae892906c20d4c496881f124e13f4004839113ca)) (q (ReplayFast.packedGroup 5 0x664938847074a1f7442d88bb00d2023c2a540158d262972008c005124e0034000800b1092212c3ff8007001206ac1d284ad108e292400f8003125e0f9c00787a7099a0684495847106120c2c26188a7132a00741438031005e2834541803b00b6179438083f10a9a00642da80b90b621774065837d0212006c140400b800624bc006800101ea008c00088a3000e00240d584ad0fae0084448800d002a13d4001892f000a249c1f3892b1642003c23a838d142a004437f800b13921a3c2a889a7014900862568007000624bc0068005124e0f9c49589130eee0c24185899500420a2c0188a0d095a001c00489e50356285437f846d10e2107c0384021895a06ac497800d000a249c489877706160c244ca86a709861ef453d81e91429002e00f81ab000a12b423189c90015007e0018207061a1dda00ec1a1132a0ab445388b48033003409d89a6802f05142bb401386ba00a2000c007001211d4497800d000606ac0028927095a00742ad812b08da28941f38067125600040a5805f0d2627944e28043034e229c36b8a0d00e100064958007001206ac23a812b00ce000c497800d000a249c00e83e7144a11b42ad84ad0002279400981f303b20e6c4538a0d0076107c4e8894d138a010a009c38d000624bc0068023000a249c0038009035611d400e83e7196e323c37c8b7916ca2ab439e8339163a0b0c442812b00ce20d459684350f6611f463d8c41000205dc6148a1d01fe217c4f08ced0b5210c452b87530a46004c0038009035612b423a892f1342000c3cc8c8f0df22de45b28005155a1cf419c8b1d058622140958067106a2cb421a87b308fa31ec620800102ee30a450e80ff10be33b40068023124e00741f38cb70b5210c452b87530a461544007892b144a156c2df80190ca633e42fc8675133e0fac3cd839b040212dc15588a7021e011c01c80631551004e1f587710266004c300814119f21322008c4ad000e00240a589e512561a4c001892f001a001449381ab08ea00741f388bb0302060c3e7839b017a287a000c4ad000a249c0038009001e24ac0d584750ab624bc0068003132a05440aa800107320c2414287990dae2a3c4e48149002e1dfc2be8024801b001c004800d08ea06ac25684d30722248c0aa855b0256289417a8aa5002100364978007001206ac25682f5000a0034269822f124e24ac00f82cb0ae220dc06088ba803f12b400280070356000c1d384d3045e003417a802b003e1f5c493802d0f2200cc1d288470362116c2668a73139214e42a885f50a3a19c42cb85c3047600844c68564806700b40018005001a249c02c81ab05ea1dda016c0070012) (q (ReplayFast.packedGroup 3 0xe342568023001a000c497800101ea001c0d582d5061a0c240058005124e002449480130aa217f41ae87d7001e1e0c4d080170b7602dc3f48011048e24ac13980150d4e1a9415888910efe22c4456842b12de228414a840f004e04640bc4015924e24bc2a884d7078e1f2c11c856f09fa014a008c927125e154447789a70f95002e0068005095a249c003892f001224a400985510bfa000c00080f5001e06ac1d288491096296c3c189a1134e1ffc24783c680130004497800d000e00240d58005095a007c00583a5108e0044495847508ba00541d289a1124e21242a887d7001e00644f585f5134e19c4282823b123d) (ReplayFast.packedGroup 0 0x11d4256800d000624bc00080f50a42))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840000040000080900000000000000800a0084000001820200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840000040000080900000000000000800a0084000001820200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000040000080900000000000000800a0084000001820200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 59, 60, 86, 91, 101, 103, 115, 172, 175, 183, 206, 230, 235] 0x840000040000080900000000000000800a0084000001820200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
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
    exact (j15.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
