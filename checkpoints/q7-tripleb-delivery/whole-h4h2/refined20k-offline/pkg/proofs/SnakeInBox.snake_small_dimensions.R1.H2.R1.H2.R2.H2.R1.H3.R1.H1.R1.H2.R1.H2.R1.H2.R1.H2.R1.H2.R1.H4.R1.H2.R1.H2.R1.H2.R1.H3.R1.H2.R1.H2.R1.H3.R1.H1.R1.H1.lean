import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d21a433829) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023f460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14224447889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xbd5732e4)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ea1d432855) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbe16c2b853)) (.fork (leaf 0x1da2f45682d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xdb5af24a)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1141d3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xba1540e815)) (.fork (leaf 0x1622a452889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x121812)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15224444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xe65c5250)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21b43284d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239454869)) (.fork (leaf 0x16a2644a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc4d82302)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021e42c839) (leaf 0x11161b268))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2844f897) (leaf 0x145683286))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xe05b9370)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61d439863) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x123896)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15a2744888d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb4561234)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1c22844f891) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xecdd2254)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61b43582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x5a034)) (.fork (leaf 0x10f1a5) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a22c448889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xc157b2f4)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646a899)) (.fork (leaf 0xee19c2b837) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc5582f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xdd5b3364)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021c437869) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc568ab) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1722644b889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x122894)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ca31452865)) (.fork (leaf 0x19623445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ee3cc6b8d3)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4e899) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1298a2)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1da1b42682d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc8589310)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe35bf37c)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ae34c63857)) (.fork (leaf 0xf21d439865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x10c147) (leaf 0xba15426845)) (.fork (leaf 0x15a2ac4682d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2023c4748d1)) (.fork (leaf 0x17627c4d88b) (leaf 0x141852))) (.fork (.fork (leaf 0xce19431843) (leaf 0x124898)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb8569236)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x15629451883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf05d9256)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d21a432849) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16224446889) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xbf57723a)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xee1cc33857) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xde1ac33863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x105163) (leaf 0xdc5b1360)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ba35469855)) (.fork (leaf 0x10716f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xee15c1b817)) (.fork (leaf 0x1d22c454889) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x13666527e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xce595242)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3b472865)) (.fork (leaf 0x1922a444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1de39c678c7)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xe75c738c)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 2 (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e234467891)) (.fork (leaf 0xfa1b43282d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc6d8623e)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021f43a83d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e2844f81f) (leaf 0x146685286))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe25bd24e)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61cc31853) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x114a27)) (.fork (leaf 0x13e2744d81b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd5da4246)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee39c638a7)) (.fork (leaf 0x11218d) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb6565234)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844e891) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xee5d53a8)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x73066)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a472869)) (.fork (leaf 0x1a625c49883) (leaf 0x13c848))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc357f23c)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23646a899)) (.fork (leaf 0x106a0b) (leaf 0x110619268))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1de33c5788f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c434851) (leaf 0x105603262))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62b4558a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b22644a889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd1d9c336)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15626c45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb255d2b8)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4e821) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xeadce252)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x13a2340e80d)) (.fork (leaf 0x15229c52889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16e27c4c897) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x2023846e8d1)) (.fork (leaf 0x14624c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1822c4578a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2fc4f897) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xe45c1380)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ae31c4b857)) (.fork (leaf 0xea1cc32855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd212423809) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2c45682d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1f63d4798d3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd95ab248)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xba56d236)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2a4528a3) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf25dd256)) (leaf 0x1be344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d21c434865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c728a9)) (.fork (leaf 0x1a224447889) (leaf 0x126645488))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x11d80a)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd219c32863)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17a2844e88d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xdbdb035e)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1b2354698c5)) (.fork (leaf 0x10116f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x10210418821) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22a452889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xcd593242)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15226444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3946a8c5)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xe6dc6250)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c234467891)) (.fork (leaf 0xe21b42682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3b4758ab)) (.fork (leaf 0x16a2744a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x11f88e)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x102a03) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xe0dba372)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c69857)) (.fork (leaf 0x1e61dc39863) (leaf 0x10760740c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2744d88b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd4da2246)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d239c638a7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb5563234)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023e4748d9)) (.fork (leaf 0x1c22844e899) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeddd4254)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x6a054)) (.fork (leaf 0x1161a5) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d239c64869)) (.fork (leaf 0x13625449883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11e88c)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xdedb624c)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba35462855)) (.fork (leaf 0x1021c437831) (leaf 0x131832))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda19416825)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1422644a889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd159b244)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb155b2b4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822844f89d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xe9dcc252)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x19222424809)) (.fork (leaf 0x1101a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x120890)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x116a2b)) (.fork (leaf 0x14622c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x148689510))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xe3dc037e)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ee35c63897)) (.fork (leaf 0xfa1d439865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbe15c27847)) (.fork (leaf 0x1da2f4588ad) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744d895) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd85a9248)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb956b236)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x110a1f)) (.fork (leaf 0x1662ac51883) (leaf 0x148860))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xf15db256)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x5602c)) (.fork (leaf 0x1ca2d452825) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e23a473869)) (.fork (leaf 0x16228448889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xc05792f0)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23646b899)) (.fork (leaf 0xee1cc2b837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023e440879)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63cc59873)) (.fork (leaf 0x17a2744a81d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xdcdb2362)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x10a16f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1181ed)) (.fork (leaf 0x13225c4a889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcf597242)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da39462865)) (.fork (leaf 0x13623445883) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1de3ac678cb)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xe7dc838e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1a233c48851)) (.fork (leaf 0x1da1b43284d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc53827) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1aa2744c895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc758730c)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021fc3785f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e26c4b88f) (leaf 0x144858))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe2dbe37a)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61cc29833) (leaf 0x10960b264))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1121ab) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762744d88b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd65a5348)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee39c53867)) (.fork (leaf 0x19e2444788b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11b806)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x14227448821) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12b826)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda1ac3284d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a472869)) (.fork (leaf 0x1a626c49883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc3d802fe)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e43a859) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62b45588b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b22844c889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd2d9e33a)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13a2444688b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb355f2bc)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1101f7)) (.fork (leaf 0x1c22844f899) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12a824)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722a453889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xcb58f240)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x202384688a1)) (.fork (leaf 0x18628c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1622bc54831) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3545a875)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1288a0)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d432855) (leaf 0x133836))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1a233c2884f)) (.fork (leaf 0x15a2944682d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe619431823) (leaf 0x12581a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e27c4780f) (leaf 0x125643274))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xbc5712e0)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12c8a8)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de3446788f)) (.fork (leaf 0xe21a432829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c728c9)) (.fork (leaf 0x16224447889) (leaf 0x126645274))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xbdd742e6)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39857) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x20238440861)) (.fork (leaf 0x1da2b44682d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ba2844e895) (leaf 0x142854))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xdbdb024a)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x13a2540e815)) (.fork (leaf 0x1722a452889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x121892)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19224444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f63cc5d8b3)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1458da))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xe65c5388)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 15 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c64851)) (.fork (leaf 0xe21b43282d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1aa2644a893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11f80e)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1be2844f897) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xe0dba24c)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61d439833) (leaf 0x107607262))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de39c678af)) (.fork (leaf 0x13e2744d893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd45a1246)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3a473867)) (.fork (leaf 0x15a2744680d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xea15422815) (leaf 0xb4d62234)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1822844e899) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xed5d3254)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61bc35863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x5b036)) (.fork (leaf 0x1111a5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f23a473869)) (.fork (leaf 0x340580a012223846010) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11e80c)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23646a859)) (.fork (leaf 0x1ee1dc33857) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2c45782f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x12681c)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235462855)) (.fork (leaf 0x1021c437851) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xca15424845) (leaf 0x14227c1081f)) (.fork (leaf 0x15e2b45588b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b22644b889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd0d9a244)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13623c45883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb0d5a2b2)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4e891) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xe95cb252)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ae35469893)) (.fork (leaf 0xe21bc3382f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x15222414809)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744a815) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x120810)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be33c4f85f)) (.fork (leaf 0x12622c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1622bc56891) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e27c4d81f) (leaf 0x148689288))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xe3dc024e)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21d439855) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xea1942a845)) (.fork (leaf 0x1da2c4568a5) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023c4688b1)) (.fork (leaf 0x17627c4d81b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19e2bc4888f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8d6a236)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x10ea1b)) (.fork (leaf 0x15629c51883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf0dda256)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d21a432829) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x87)) (.fork (leaf 0x16a2b452825) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a224446889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xbfd782ee)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c64859)) (.fork (leaf 0xee1cc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63cc69873)) (.fork (leaf 0x13a2544681d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xdcdb224a)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa34c62855)) (.fork (leaf 0x108a0f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1161ed)) (.fork (leaf 0x110197) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xced96242)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da394628a5)) (.fork (leaf 0x11e23445883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xe7dc8250)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e234467851)) (.fork (leaf 0xda1942682d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x16a2744c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc758723e)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1da394568a5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2844f81f) (leaf 0x146685508))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe2dbe24e)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61cc31833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1722dc1c837)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023c4768e9)) (.fork (leaf 0x1762744d893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd5da4346)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee39c63867)) (.fork (leaf 0x11518d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb6d66234)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1c22844e891) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xeedd63aa)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b435865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16626c49883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc357f2fc)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23646a859)) (.fork (leaf 0x1021e43a869) (leaf 0x110619430))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x17a2d44e895)) (.fork (leaf 0x15e29c4782f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144681286))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xdfdb824c)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c428831) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce12423843) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1722844c889) (leaf 0x140850))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd259d338)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb2d5e2ba)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1822844f899) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeb5cf252)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e635c69893)) (.fork (leaf 0xde19c2782f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xda1341680d)) (.fork (leaf 0x1622a453889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ae27c4c897) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x2023846c8d1)) (.fork (leaf 0x18624c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3945a875)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x128820)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ea1d439855) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1da2b45288d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1f63d479873)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd9dac248)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xbbd702de)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12c828)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d21e434865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x85)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239c72869)) (.fork (leaf 0x14224446889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11d88a)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc2b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xea1cc32863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xdc5b124a)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b235469855)) (.fork (leaf 0x10616f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722c454889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da3945686d)) (.fork (leaf 0x16e27c4b817) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcdd94242)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3a472865)) (.fork (leaf 0x19226444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1be35c678c7)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xe75c7250)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 15 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1c234467851)) (.fork (leaf 0xfa1b43284d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1aa2744a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc658523e)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021f43a86d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12781e)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61dc39833) (leaf 0x132834))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de33c5786f)) (.fork (leaf 0x17627c4e89b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd55a3246)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d239c63867)) (.fork (leaf 0x10f18d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb5d64234)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023e4748b9)) (.fork (leaf 0x1422744c821) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee5d5254)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x72064)) (.fork (leaf 0x1171a5) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c54869)) (.fork (leaf 0x1a625449883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc2d7e23c)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2bc5582f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xdf5b724c)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c436831) (leaf 0x1318b2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x15a29416825)) (.fork (leaf 0x15e2b45582b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1de3ac738af)) (.fork (leaf 0x1722644a889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd1d9c244)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19623c45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb1d5c2b6)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c22844f89d) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xea5cd252)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x10813f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1111a7) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13e2644b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc9d8c240)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x2023846f8d9)) (.fork (leaf 0x18622c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1622bc56831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xe45c124e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1d439855) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee19c2b847)) (.fork (leaf 0x1da2c45688d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ba2744d895) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd8daa248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb9d6c236)) (leaf 0x17a2e45a8b3))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023f4768dd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xf1ddc256)) (leaf 0x1a233c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 14 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d61b43584b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x5702e)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a228448889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e634c59873)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xea19431825) (leaf 0xdd5b324a)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021c43786d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1422644b889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x122814)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da39452865)) (.fork (leaf 0x15623445883) (leaf 0x1378be))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x129822)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x12222408809)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1aa2d44c895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc7d8830e)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021fc3783f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1be27c4d897) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe35bf24e)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10960b414))) (.fork (.fork (leaf 0x109147) (leaf 0x20230440841)) (.fork (leaf 0x15a2ac5282d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2023c4768b1)) (.fork (leaf 0x17627c4d893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x124818)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ce31c53867)) (.fork (leaf 0x15e27c4888f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb7d68236)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14e29451883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12b8a6)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c2344678c9)) (.fork (leaf 0xda1ac2682d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239464869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc4581300)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021e43a839) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14227c4d897) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xe05b924c)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22e44c889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x123816)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15a2744688b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11a804)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x112a23)) (.fork (leaf 0x1822844f891) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12a8a4)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x10d1d3)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x130830))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x13466127c))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13224444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e27c4781f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xe5dc4250)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d432855) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2b45282d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f63dc798d3)) (.fork (leaf 0x17a2744d81d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12589a)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x12223c46889) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xbcd722e2)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023f478881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xf3de0258)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x164a1eac9c1139228921e9c3e114ee0f8a1e8c25d09450836116820c850b0a241428234879f285c1d483b101160fb411c43cd941e042c21a817e8793042c1ed43c78dca26ac4c943bf864a0c8411c43b7832206cc35143b58646121c18b41838306283a1d7c9ab135e0bb21d5c36f08dd0b5e43f83aa85ab0b5416b82348757220c11d407f80fe073a1d2ca13091a020c0e743a1905e20cc11b42e79426076452e81d483db285442c81ed10b90b6611f82e705b201921cfcead1d790b4e1698cf487370b4c679439985a633c21cbc2d319dd0e561698cec84e309c4603439384e230121c8c27118050e361388c00871709c45ff427b84f62fe21c4c27b17ed0e1e13d8bf486f709ec5f9437984f62fc213ec27d17b50dde13e8bd886eb09f45eb436d84fa2f521b4c27d17a50d6e0058bca867b0a6c5bc433b85362dda19bc29b16e90cce14d8b72862b03ec5ab427f84fe2d1a186c27f16890a061408b38853b0a0459b427596520a7413a8b1a86070a7458b42f9940e183a175ca0b0a910b7650384e480e7281403940459412011212cc2590f82285a16dc2cf046901de03b823485a733a40008cea85872f743058bde82ff05fc50742b3969e2d4414cc5331421021e0438a1284fb2f3c1208bd084f72fb45f781119426044450c427797ba295c5ef42739812302c09bc1370282283432b8a0e84e32fec1228bfc84db2ef45dd8a51172502fe05f8ba68017002c5db8ba704de002c13c829b176e09b45b48b791716002c14d80fb176e09b45dc8b9f17422e4c5c38b7705662d9a137cb7d149e2dfa136cba716be291c5b0400b858609c414d8b7b04f22db414c8b5d04fe2d3413e826f04e609dc13d826d00163aec75c8adc8017002c575426d84da2be213dc27b160509de13b8b1084e709cc590426f84de2cc213ec27d167d09c614d827901f609fc1408b8f17222dfc5bc8b6916d62d845ac8b4716720b4c13a827116322c6c58a8b09021a2c1a169cb290b5a2c92161c29b04f203ec5d18ba517260a7c5c58b7916d60ace5ab8b4f14862d4214fcb9316fa29345bf429d853a2c1411e8b06853b09c4584429b96de090c5b8427981f60a645ad40fb85360a7413c827504e22cac5968b2516322c6c58a8b0901f62c1a14ec28116750a6e13f8b4885330a64140827d16790a6613f8b4a85032ccc0018b3484ff2d0411f8b4284fb09bc13c8b2e84df09cc1378b1e84e709dc1398b0e84ef09ec13b8b0084f709ec13e8eb91d6e2b6a13ec00b15d109ee1368af684f309bc13a8b1c84df09cc1378b0c84e709dc1398afe84ef09dc13c8eb71d6a2b6213cc00b15cd09de1368af484eb09bc1388b0a84df09cc1378afc84e709cc13a8eb51d662b5a13ac00b15c909ce1368af284e309bc57d827104e63ac47578ad284e7002c570427184da2bba137c26f04e23acc7588ad484e3002c571426f95e209b65048aec8017281456f400980122a44005426380122a3c005425d80122a34005424980122a2c005424780122a0c0054007801229bc0054005800a28d40034245800a28cc0034243800a28c40034003800a28bc0034001800228b40014241800228ac001423f800228a4001423d8002289c001423b9416281c51042399412281450f4237940e282c50e4235940a282450d423193f6002a111c9e3001508764f0800a83f322f400541f78fda001a0f8c7eb000d07be3f4800683db1f9c00341eb8fca001a0e6c7e3000d072e3ef8006836f1f7400341b58f66000a0d7c7b1000506ae3d68002834f1ea400541a58f4e002a0d1c64b000d067e3248006833b191c003419b8c8a001a0cbc643000d06563208006830b18fc003417b8c7a001a0bcc63b000d05de31c800682e317c4001416f8bde000a0b6c55d000d05ae2ad800682d3155c00341678aaa001a0b2c553000d058e2a8800682ab153c00341538a9a001a096c51d0005049628c80028247145400141218a22001a08fc50b000d047628480068237141c00341198a0a001a08bc501000d045627f800682271354001410f89a6000a086c4cd000503ee265800281f3001c264800481d3001c263800481cf001c262800481cb001c261800481c7001c260800481c3001c25f800481bf000c25e800081bb000c25c800081b7000c25b800081b3000c259800081af12bc00440d589520022069c4a7001103462508008819f127c00440cd893a0022065c453001103262288008818f0a0400240c584fe0012061c27b000902ee13c8004817309dc00240b784ea001204cc2730009025e1248000812b091c000409384820022048c1250009023e0918004811b0484002408b823e0012044c11d000901e608c800480ef039c000407181c60002034c0df0001019e06e800080c7036400040618132001202fc09500090176049800480b702440024059811e001202bc08d00090156045800480a70224002405180c60002027c0610001013602e800080970164000404980ae0012021c055000900fe02880048073013c002402d809a0012015c04b000900a60168000804f00ac000402580520002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1452075c24106e603c407544c3847e158c26145a1847a13122cfc23f010601922cdc23f00d60afc0324403848204e408380ea801300242014599847e106a2cbc31914ee0c6a2c9c31d148a0c5a2c8c597153a16722c7c20514c60822093c24507de04040c580f5024d026e121809a8b1b1a9450743db87b628622c5c709142116263838a108b0f1c3450845838d4e283a2bfc68d14190bb61768a148af700043db44ab91aa285a12ec25d13d1098e13184aa8af3216c50a42eb810e0baa2bbc85d1429144e00185128aeb091c45f43a98752285a2b0c24101d50bbe1778a1485e30bc450a42f585ea28521b5c24706d50bce1798a148abf08fc0324283800a0a0a1d8c3b1142d0e9e1d38a16875b0eb450b455d87ba28621f2c3e514310f8e1f18a1888bb09140934249849211720c0c181141d05860b08a0c82b7056c506415782ae28320aec15d1419057e0af8a0c8ab709042fb41d383a6284a0eac1d5142507460e88a1283af075c509455991b2285a2a7c68b1419147e3438a0c8963236c50b437584c627e219bc70514210a0611f851e84df002425840a186ea02845e28bbb0bb22ef2050c54f066e2e9c1378337174e153c050828117322e0419984eb05660c3414e850d06062c4c51c8b1484df2e4c5cb826f050102865be80a116fd114e6d684531b5d155e50885311356182c382415982b22832057ca1909222864085827c815b02bc05682348aab1de429885988aa730fc35b8c408a1b14345934337866e2eba205c40b1d0115462058e7e8a9f0cdc5d842b385662d4a275c4eb16c51536146829112be24c22a4ca13010a08cc0e745478d46283a154cd5b055235722a2c2430a5e22742b045439b5a22146d7453f8d8a06c411d853d800a08e229ccccf0456333229bcca3190e31fa29ac893144914ce08583e28a5b284c248807d039d148e50981d7039e0f8c02b848e8a43250c268451d942a0efc28dca1505720d2417a4187830e283a28cc1091425145e4d289a11449145615c83448a2329e41a2450f92be126449844db910221f451244a3942e09441f683ac87bf284c042835b8922073a19dc6590cba08da115c22b14250ce610a82048647071c0e28234862b0ce44428a14853f199c334823685370f7c50c427d8876128a13dc23d09b509e6331865f046d09de508870d155a1c22138ca11135203ee3008704817f0c8c18f8a22801709dc287827104f609fc5f5827d06760c5400580fb04f20a6c5e58bbb179a2df414f80bf16fe2ef42ba8b50817f2d5c5b580bf16fe2ef42cf8b60817f2de45b38b77171a2e7c05f8bb2862b0c545c3835b04da2e6a19dc35b04da0cec5cf8bb500162f32287c273182909de6148c270a1e305c13b8c188a1f09fc5f3838907260dde1398c1284ff0ddc2878337176a09fc19d8ba08a1f2f2419b8baf174e2f1c5de8a5317750cde13f8b9d17360a7c140c275170509fe13a8315171109d619b850f0a2209fc140850d04e914461598b548a1f13ac5b2450d964613f4592400799b6001c66e450b9a32001468d45098522349a283cde7116637a2282c5070a0a285c72989471ca9141e5068e5308623952282ce53085a3952205c40b1cfa128473d440b8816285a281ce9d04c63a7a19ecea500123a9a19dc315171a0cf4275827916d10c5619d850305660c52281c4eb16cd14066868a1904d6342a0e7c1cf142513fe50889a909f3182438244ef8202062c0c344ed941e063c01e818289d72d7c0438b6089cb2eec5de85ed0bce08ea26ccd551ad235ac6ad8d5d1a9e29f46a344d78476090c11c44d5903e132a269ca110c1228444d487870e15134649b8acd1265133e3858a10899b182438544cb904a08ea264c9431269131e50b81f703d62352262c56509be136a261c8370a4e147a260ca170f7e236c0e681f7102512fe0888087039d12f624f84bb8ac6159411b41ab942a14b42b2885b035608da25cc52d047e20dc29b841a896f28444d58706896b283c3528179024208ea0b6c16502da1712259c703142106ce0d98a2282f3283c23381790d49078615b82ad0471077650981d7039e01f411c81e103ba288a257cc93192a1d7450844ad9b5a36bc193889b142912a64c88acf132d0b6e16582da83b3076450944a792662ae449c44a384d20f6a0caca0f02ee065435144a19376284224fc5c702aa12762e9823a893704240e744998fe21fcc11b448f87da0fbc11c40a78146029c11a41558b8e05542e14487840a083c536877288f7234c50b446d912e227411d44678d42283a232ca1707de03d41d6445b943209841f6845987ca296c1ef44579d06125c742440b9cf639f420589ad142911563548a950d4d114e447888b047511466228c5a889f2a5c2e6444d90c22852225ca0f0312296c0c144499cce0924734444794d208121f9c22507e50c9e6d683271b5d11166bf8d94888737d41238df688833a1c220440988123a42220c4091d1d104e2098a14887f1e5c3d183f3142510de2e48a950b95108e32d89f1126d108645984fb07f5106e2b1851e88270bc453982f2881f38e41f88e3a881739ec2408e7c88133a2c12e8e8c880f13ec1fa44058dea1bcc11b43e190760f82201c9ed13f90fee2e18aa50b890fd63cb85670b850fce0de820287c320e411b41898312283a1ecc16b032e08ea1ebc595154a)) (q (ReplayFast.packedGroup 6 0x3102355ca191c52103c30f8e311c821ab224ac49514310fae1f586aa8daf324c3ab8c948d6f185431886171b9e186c1cc86b68dab22cc27d881484df1824506419b8336133a117c22f087209ba297ca150a5e05b42bc46d39b4a36ea08cc0e501c2046425a46d199ee095c67c46cf827e080a365c9291246163208ec51f023a153a35dc93f128a289235cc33b12651ade30f8e0f0d5a1ad670f8e311c810c5618a82388d63397421e8e5e8d5b189c28384090bbe0ddc22083928d570fa451146958d2a2862354c22f14451a9e53d83448d4b31c464346a38d362b1c350c4f312be205a34dc4f312be205234cc603066d1a561f4843307c51a4e00082368d2311ec0cd84b08d1b080c53082088d17174429d85c88d131954332833914191a1e109821f041119463be86508a93284c248810b0a9109664de8481142905a619b8169099d02a641588271449029605280a90469095e12c82571429132e26587570eb61a1a265c7530eb61d743ab84cb14491a1e414823a8d0b254449e89388cfb06f425046778eee194632887728c9311e43244671941a056c52a81608cdf2854129832105e919b604380850b8519ae3dd87c90af519664088815039612d232bc37306e208d2327c66112be24c2326c07d03a507be2ac81ef08f5128605584a08c9726a44c9408b942a285c12a83a90762022c28e41d99426075c52481d88c9312044c9464781ea057a322c1bd1425190e0e181c1046919060c5818f077d0df6126823501e20df40e0863f820a158231ec385070608d20abc15714be056231dc18b031e08e2250c225042a04ac107445988b22862240c4a10902285a31cca0d006a063c0ae45218cb6148231bc9a7132518d62b78280852b0a4c14a82348c671f4c2bd46319b7636f41938da10c5f360c6c6462d9432124408483da8c57385c71543979c1237741cb46299b66371a309c5011b4517966c48da28bbb36246ce45db9ac235da2e7cd371a95142669b8d50872b0e5428445c1993232b21c5c38b190516ee6368c828b7331b4644437986f2316a139c273186d16d660e8c368b6709cc61845b1983a30c22d7c5390bba372229cc50b0bb636d2285c5010b9e367a280c5010b82362a280c37b0b7635e21bdc30d0a72358a186c0070a163532003c501061a0dec0038cfe8a03140469c430d8b5e0c342dc8cc48b5f16b42da8cae8b5b152c2d98c9a8a970e2c2d88c8487170e2c2d78c6e87170de42d68c5c835703a4073816d093e158c25e81b503550de6142838b188d0a161398379186509ce1b48273183d028e007800d0509019611f80a300d606ec03244d7856e208c41682ad09ad14fe35e81a90a7d106e41d8525047e1b9c2a0841a8a0b25a43e3450393be184a252c9f513b911264fa854a80eb129403a427584ea1792159c27517560acc2828bc286d309d41b485031759102e224840a8a1b143420545e188921782313c50d0bc1189671b8e468c4738d472346219c6e391230fce351c8918767088e248c37384471146179ba60e6a30acdab1b81183e6d48dc08c1b36ac6df45ff9b5236fa2fdcd7f1b2d17e66c08d948bef355c6b645f59ab235b22f9cd591add17c61c88d4285a732e416945ef99760b4a2f6cc91194d17ae6318c788bd3319463d400b8016314a2f3c00b18a117965d5836884eb179413a8b848bcb2e045cc433d9d2a0cf21c9ce9306790e2674a8e9886ef3a4c74c40a1814230ea181c0a11871002e050800b187909fe1818c20814317941bb83930712028413f8be88bcb0c0c61245e38606308a19ece97067910267448408881739e420545e19cee102a2a8ce750aa1177e739855088933944224450d9c9e1122283ce4d0a1913ae72584ea873737941cd43999bc60e62221cde10886141c6f74443888637f22eecdb10bb7366c2e7cd870b8335d42ddcd5f0a733524285c5011a690e466838390871b340c1c643879a020e1a284ccfd06f5140600385090a1633ec2808d0e8a17142c68e45098a1234a2169cccb05a50db6664836c8667331c199439599860c32003c5b9072a001c660853919a1001e0038cde8b7332ac2dacc970b6732042d8cc6b0b5f31642d6cc43071730bc1bcc27318350da65e082b284e71414139838b06f22f845df836884e709cc60645059752140e5c08b94853b2c5414e439f96260a7219ec39f067a140c751433d867a3aaa1cfc39f0a0a140c7504505867a3aa2224c4491cca141472d4449889239ba286c50d1cc6141472c450d889239b2275c4eb1cc2141472b44eb889239aa1cdc39b0a0e37ca1cdc4431c010e661cc85071be10e662218dfe872f0e5c2838dec872f110c6fd439187220e5c2808d16872f142c69243918a1234c21c6c38d0722140468a43918a16348a1c6c5091a5d0e1e1c3838d0a02344a1c6c50b1a410e1e2848d2c86f70dec1c385011a210e1e2858d1e86f7142469542d385a60dec29c8cd886f7001c673436d87360db429c8cd686db001c672433387320ccc29c8cd48667001c671430d872e0c3429c8cd2861b001c670430386060e440508be5070d0c0e1398c1085670acc1c6837b06da2f8a159c273181d0a7619984eb05660c3414e83030a1916ae3068a108ab71804372855a86a737641a98dd6898b0cec24c823709ee131229acdad1b5e12b429a45a785a20d9428845a38692) (q (ReplayFast.packedGroup 6 0x2042af471193561c423e5ce411b9e38c41cc87c98ada387a3e3ca7105e11f1650c843507b51f061ff8a188f77285417a8a4105dd094e12982388e2328543dd82550e22285a3ddca1506ae0bd23dcc08506311ede3bc8a108f6b1c9c00182388f671b8c4d5899a8f63000c19682388f5f041c1ed47ad93560cda3d5c17b0b051ea62d5816881e7284407980f1066e26a450b477b941a03dc0ae45ab8eee1dec0ad40f781ee16ac50b47a79a8e359c69985ce837f06fc50941b1987e31040d481b104711e960428312893b174424e43af93520ebc12a8a168f4703f42b0479f818e08e228fca0d0c12250c28f46778f2e19da2cdc0830b351ab6122823a8a5f28542268578873f0e7c71986250e6a1ab21a9c39f06a638146b58d7d1aca14ba13fc2c3185a283c5068c19032609fc61a8c4884370e7c1a98e0504351aae1cf86aa8f3b0e7c356450d873e143230bc3530c2d0e5e7028353072d13ae1cf84ea88870d4c22145e38586178a1cac6d10729001e16186d1053a001c6a843878da20e1a2d6c2c3053a16b4659438d8da20e322f8c6d10be10c0e16183028f370b0c13f4273853a0b0c13940a185860282280c29d0da20b0c2808d9c861b0b0c368829d06190e2e161829d0715152e161829d0a95142e14e86d10586142a1bdc29d05861b441bd8d768b670a7416185b28f2b0a7416185ad19590de6161829d06f10a16161829d05090da6161829d06d102a6161829d015117ae00585ea8bd3002c2f4461385861b4414e86128c4f0e7c313440b873e102a2f0c39f0bc1141e1cf85068c3b381430e461b9c0a186a1ccc35307310e6e1a98dd507351e4e7028e0c8adb3814707456b8ad615b411b478f82121582208c411085a24d23c4c23505b6099c18947518ef21d4209cc139027a08d23c3ca1504aa0d2415c82ec8f0328643bfc10b03ad1dd63718a13044a082a3b2c53718ce31c23b0c93d128228923acc75b0eae08ea3a8c7970cc21dca135c26b14311d3641a8837046d1d2e21a810702fd1d2650a82b9077e104a3a3cd5b09ae35720eac22b03a91d16145828f04691d0e2488a128a2b0d3428a474182620ce2327c9f10c9d17665de85d917751cfe5be856916fd09be50a8d85064e09ba39eca130922042c0e8473b846e1ef446e47398bce08da39bc22504151cd67218e291c591cce71c87271c751cc614e82c3050a11441bc855318591cbe50782250216061a396c4090bbe11043954729880228622f3ca17134e1ef423d400b8586179c3968c2b0d621ca4005472d8606002a358c193182d0b0e5ee86b117ba2f7c39682c314211cb607b8a0c8d63285c2d58bde873f286472f86b10e250a76396829d09c60e7a396ca0d073e00ec14e472b9d360cf2394c27f01411b6e04e822d0db504b62a98c18824b04b409285c284fb09f450c47279242247c11d4725827e050449946478316191a337c7030cde08e221ec43d086a24e2091c2610642164a086c123021a08da391c26906c20c7208bc5c9022e170a390c2990a620bca38fc5d50bae2892226ca9d08991c7614c853108251c6e0f881eb0af11c6611d84f1093d1c5e507895f09f609e432c471586c2257c36a471392be283a387c6f5141e042c40c881b09fa10f40bf46f592be13ec4084041941e0104507843b021604f40bf46ed8f161e14103812b1419065e19b81970b151a6650887850d310d661ac88a314291b3e04180648d6f05ec2a3448389061a9e238846e811f0f6c1f18261011e08e2297cd7b0437364c6d286b68427122c237408b844a1b3a036c0ab06a20d1435388b300da022c10d82150432084c506852f14260d94376836306be089450c849102160fac14d8309039d1bb6507868912be13ec32c858d02a605ac2c38673051a24d20b5c16302d617120b3ca190922059a33ac9c90dd9163e04381ce85fb0bf417d84588a5f284c240c28f05161ba220cc7b90af5022e03680ab06a21a9c1a288b30a5e163c1028a0f08321a244af8935085a13ec40a86590b1a1bd426486750ce605a404589ab1421022e50a848104aa022c01986ca8deb02ac1a88345116614bc10486a70b1e283c344820512be284c11384fb0cb2054c0aa816d00522834098828b046a167c0358a11142a26ac2c085768d970adc151416784d61bd20a9c16702a61712297c0ab142629a4103802905161ba20d0cc3f03423102269c553185a16c2159c255054509d623f826284df3634136cda11b6d069e50885891552162a054c27504da0aca036c0ab142e1c3c036821b042a09bc5088a0d1352250c269816903de15640d1823b023a1a2409b8a0f04060894509406d8e1e285c05583510d4e0d14459858f040a283c20c80290cca257c4988935099227b44f58a0d051600dc2188131046a0d9436a84fb0d961964509859f00d601b450889a9142214bc465825702d2162415181a70eb202a2388c9a914211c3e147828b0dd2284a386c06f0c7509be10a826f14211c2e69d8d4e8d9330fc3648c408e0f38e44908e3a8e07285403783250825064e61f819318810cc66d683311b5d1be650682390c7600c433846f79c3638b237ac3eb05351bce1bb83928de330fc3628c4088db36b42368dae8ddf05940a985768ddb256c00446eb887a283a374c1b9037608d236ec815158e205a36dc2150256081a36ccc3f0d7a) (ReplayFast.packedGroup 6 0x3f607e80ed0ac1241e21582a2920b1f9c6a3445788ae284a2f4c8fd18c217a229bcc8d0a6d066e0d1819a87b3079c509411b8dfe15542ca811b07b1240e332812f141d240619b83d90b1523fe078863e91fb31540df8c568ecb31fc645876491ab38b46db88d491f71f2471848f98b76138e2e782bf8b820e5201dc4e300762832032c083057e019203cc0790122076247bc5dd0c510c6e18d8a4906391936246864c91eb324c0f18c9491e7079c6338c9518e21f72478c22701621a32477c0f502b923b624c86dc91d71cfc5d385d905090da639f836891d331cc64387ee9117021444548e78ea2354a04fc09f0689239611a808306251b8636f86e1046d0da62ec836891c710144558a128f5f286431e82690f5d238631e84028f4b00d401c815c869f14ac2594347868e0d3a356c32d112e1ab2141c4910f49094e12983bf0472123c14148df9ab607846ae48dd9ad213646ad8d5d112234ec41187d111b70ccc64e8cb091b3356c1eec3dd1ab9235e046823891ab1fec70d48c7918e2642091c26f0ff501ee1df8123063201ec11c48d38a120aa21d3ca1701ea0fbc1d348d185da017417a48c9821203aa199c61d06650e4630e8390872b18741ca436d8c3a0db22f7c61d0bdd0b4e30e82d2861b1874186437b8c3a0dea463cabf1331230e4ce871e9183285411c83bf049e0bca45fc2ad102922f614386f49177126c0dc8a129173124403e83168d5b1ab411c48b78eb2076245ac95f04f224ea340ca110a621a02455c22504051c3617a82f1049e1c32453c47308ee21a2452c47704c51f864af87e0809f013402781ce87cf042c1f34051809a014418948a3863a0164189479d8912124c4cb46b5935620c44ca45f99a76355426c85f31afa17e46c885ff1b4a185c6dd861f10861ad43ce48578ace1de43b940dd81be037450784fb10ad1cae6c68da70c2a185c30f862708121cac22085df0a0e390471887c9108636ec31885431b31226e3e08729047122663ac8a108d9b30fc3668c40912b1b5c5084893941e13ec3cb81789123356c4168d5c8fdf327c63385ba8f6b384c70d454f8e521ed208ec11d0fde153a07bc0f7142114a650885290dce0cda447c4f30d6616323dac7c10f6922362a085c290ff1d2c19b4793942a21fc3c9488b844e073a3e2ca1902161f12444c6eb0ae1221e0a083f2910b1b9437382368d470464351488391062862206c6eb081a24da441c43b0ae110b62168431142e250c506461d997e1d2c65e40a18c3a02844408c34814302846264881987e31046168a67185521f66b982d11ae11bae3758a1890f728444d4833690e7284437189ab0a6203dc3bc833688bf096422f899682c300ac0b0486f89ee08da05cc09901720bca436c0c701860bca2b8ca1909160f222b7c56f0ae208da434c191031a288a140c52705012196008800f143218f424581090535218649c8ab7126109f650c827d087609a4424ca850ab91a0650889ab0f0a1b94424467f8cfe1a0419b485f983216d45068c491896064c61585b090b702ac10a844690b3283c11584fb0b19111e223820690af283c13c8466903b159c3b947eb9b6e36e42a18d990bb9181650686af0c0a153a3c9c7bf0a5d168606d85a0869f0d3c511478b8e9a1faa1c0c37f07021b0a2d0c33b0b410aa66b282a90f4d1ae64a186b88bdb17b46458c7e8c37285c4d4847a8adb2e9c39f80a88a47148c50c439b873615b21c3c39b0c350cce199838686070c0c626461d8142313a2b6c56d0c3916be2b68e208887110c6d98dcc87230e5c368829d058616ba1c6c38d0da20e446a24781871a35023a8c38d1a7d110e2218792873337441cc46c38166207235fc327142a11b436186bf0a691bae4b386ea8e971e2c508473b934e1cea047c08f14311c6e2b3875085cf284c248807d05ce018418b400992ba0022388c2590e21125650984950f01191e3238a0c8ddb04ec3a546d58ef21bb2344c3610da919d63308688883b1074215842d141a196c2684653907218ca299c6e10a5218d227aca19091614ca226c4f50ca50f7641181e1105a1ab20f8c1bb01660b3c2cf41eb915619d2062c1eb142a07c4226871a816f286405b80c507b901ce14c80728f87095c50387c28b6b178c2da4853844e284a428c0b10689213e1bf8381046921363718992909317f419b4847942214c4422c78509fd210e6e78398907f13ec2334833885e098a414c9a71331207605a823489bf283426f851e8e2f283c38b86f48b33149c2cc47178fa61c5a405c22b0d1920260de82128fbf1f7c50b44bd846e08ac1138225141e13d413c81790979185e30b861a900b34cc69d48038fd20ad451147ff850a0de4228819318551ff66db87fb8f26372c22147f98fce35923fbc9191c750c1e1838d988fdf067c11d47ed9c26386c71986250c4e102439584410bbe1cd639a850686eb26d41ba42b59ab60ad46ae47eb8f7a15ea3f4cd5d0562356a150c2a11ab51f9e6ad8a7d1ab918a631483968fcb28340b08a3b02bd096612c8a108fc704c409982348fc309e449847df8c12250c23d47dd990e32723edc0b305291ad62b686b48fb300fc22544ef89de283a004c7a100111f5e1ed80bb07c51f561058a4b0405194e32985a08937284c248849a8fa3324c3ac8c948c17283410a815a81ef03dc3058a0c8f9f)))) (q (q (ReplayFast.packedGroup 6 0xcb443e493b85c207c43a240cb81960a8a479c0c5112e1b440db852e86f7114400288f303610ab66a78d331832283415689291b1a18c46d0884307360e5c3fd85df1b6e27141bd42a99aca0aa43a383950db226d247ccc19141a38e471d87070802247c3a384e50bb60a1449d88f88c6b06f41f9822507ba082c31a856093ab0d7c51149d39a6617641bd48ff825223fa4e8c281046d273e4f8884c939b26d41ca46938d261b0a4e5cc93099632524e3cc93192a25260f18948938b251c4b249bf9a6630643cd80a10bd2248c63a85ed19520b4c2f88c7f142628345c9836910be24843b28c71196a321c1b68751050e12046a388f11aa626fc4e1cb93183228345d385d9072126fe2f9821b8b761fbc6998cb111ba0ccc4168d3b0bf6086a3dcc3650f7126f644887d0843736646e1821b1252234c1ca85c11926325436b81e30e8e0d4c6a782871a8d26ce63f8c9d0fde26cc3e849bb992632543e881e703c614f204fc365013d26de2d78e30904f356c4138d5c936b25d42e042ad9aca356c60c8a0d11a635941ca8d5d0b82208c15689650a9518766ad8d5d112218724d9c6f108a1234e69988d28fcf283c61681930a951e9e506821512190cbe49487e70f4d0ca618d88a306510cae6d68daf06560cbc511490d941a00dc48649b1857202fc18e417d985a05f461541cd83ee0732496cdbb0c2e210c3e4892c935f04c43a249ad996a0db24d2c8c90d8526861b280b105b6144244dce39113638ea4cfc133026223924cec29f126d2666624892092cf10b449b47f98ff2259a1eec0b30e890e7e6998d3b1a9e13644168d911aaa17cc2fd8e13073e0f744948e391c761c1c6b284010e8d261e09888c891cb0b6c472439f9c2636646d286150c2e285c6c686311b42210c709839f0f9238e471d87070fda10044c2c7b10ff9260e6b28928930326ac37389928c1700dc305497f8b6211424becd8d1b4125be49a8abb127102b61b280ad0a211f3e6a38d331b3217041ca87a7125236343188da110861f247188e410a0e102c20486f3088215442758e3d1c5a386c3fd8db712de177a22bc0ad0f9d0f766a985f3088a34cc6cc8d3b08ae353c6d68daf06a622741ee8d5a92f3356c1a943dd9aa617cc2228d331b3234ec22b8d4f06620f741a9497788a231ca4bac4510b751ab66d68daf06621ab24b9c365016214424b8c4eb0aa21102271c4e30bb525be60c8a0d1b5a36bc1988947113a06c41c585c1072a25b62e788d90bb5259e60c8a0d12ce35924b5cd3d1a9d1ab644e86ac92cf356c6ae87a7055a208c4b2896692d335944948d8c92cf0e541c585c092cb30fc62081b104861af24b1cda10ff925864d3899a92bb32c4199495b88a231cc643479f863a228c3cf438b97262e9c2ec838a911f210c30f87c91c623904446c5070bc11c9e71c87271c751fae4478a0e8bbf363c6d087eb0bbe36da13dc56f046e13dc13d472b941e1cac27d88ad111925662e785da909b26ac42644f9942226e427c495799260f6464a4853837e214c10149558fe2221214ec29d0a1636642a1862892a7089c05882029117222c509472d89c2174c2c84605846e08f426243b1941a19544a18604875b0ec41d682590e59253e3a98a248aff283435786030afd1ef661587bd141d2536508853104e1252e29880fb937203ea08cca0f02321a6a3dec5b3127518ce3de86328c6b1d2c07945278a4e150431a494987b208e24a3cdad065a36ba49dc451025a0e423d8cdad1b5e0cc43d8846c91fb1d2c10547bf81ee285c4d387bf098e246c0e6c1cd0da11eae50880e301f205e4115820b116e1d2c25946bd8d7a1b1411d419d833a1eaa43ec7bd0a5d194e3de86528fff125c24589988f6b1e5c345472b89321caa39fcc9319391ade121823a832b0654259819d0d6d1cae50784fb115a055438b46a7890a1a9a108c211043e082a368c817152e206a355c2110442082a30ec823047517e61088221040d177e1938d828a73177c220447188e211d4511445790fa115c2fc439f88ae1caa1cbc4570b5e0e7c35587b4872323f439f87fe858721f439f88fd07210a7643e873f11fa18741cb86d1053a0b0c29c8dc68fdb115c3f6492d88ae1aaa495c457073d0d4e43e845706a51cc647e873f0e61086e22b821a8bb721f42ed400791fa1cfc30e80068b5b1cfc47e85ac8bf721f42fd444590fa1112139c73f04e5140643e873f11fa1874280438b8e7e23f41c5454b8e7e23f42a5450b90fa23f439f861d0a150dee39f887d11fa0dea2d9c73f0b651e5639f88fd0f290de639f88fd06f10a1639f828481531cfc054445191fa11422f5c8fd0bd5002e47e800b18c631ea309c87d11fa1cfc30e86128813115c204444188ae1102494c87d1af5248e47e8c60924323f462f482d90fa35f2227c44f0b9107b645684f71021046e0f6811a81e303c42b0472d81ee0cda350c8ad0de90a96152882d0d411a2e2b388ad0d161c62186c8fd10fa1cfc18685db120a0dea2f0c4570bc21cb2250c6e909411c9e44d82430e4d246e07b84aa9233250c32d893286530ca411c4917913615723e2c4910f89245627d81550cb1244e47e873f0b66114435883788b1b283c27d895f0b1924460888466921f26a4426490d88560562485c08903b1010e0638091047100b6016804308952426509810b03b1) (q (ReplayFast.packedGroup 6 0x35a0a8cc190f3602842f4892318ce31d42f68ca905a634cc2f88a0d1426286402188f10ada217c4908c710a6e32d41b6875101a2285c0668d471aa617cc2078e15142239c4724885b138616e463f821b1c510516507848101b9035e2c0857681a3283450c8a13142226ac37582a701ae0a2c24088f101ba283c06884fb10b602ac14887410cea04cc3f1868d126a0b6c367822b119a144429788b30842059432c40d19432283450980d7051603745068a13143223c427d80d705160a9c5088531092226ac37580d1120604c409987e30d860b6c041868d0a2208ac459842108ce04440e982910d1222f449a81190cb2072c46688cf0eb205940aa84b30afa218a068cc2b054e351c6998ca918fe284c5c9836910be24845068a19008623c44e188e919620ccc69d8d4f0bb22e9c60c879b014217a44918c6718ea17b416985f10eca32d41b687511aa617cc6388c871422237441685fb01ae0a2c6e184911ce236643758e4911921b0c346822b051e08d416d80830a2222cc1488689117a09ac0e5831701a224ec0a2832d192505164948d831b26369430a82ac81bb04ac4d288aa81af0a9c5068a13142226ac375829114f20a3c145848111e2035c42d80ab09421d0448187e30d1a283c16d86cf045613ec1a288b308421964377858102a9035e5068a190086284c2408a791c26284429889ab1ce2319c724828901ba0a9c6a38d33195231fc5098a0d1432010c24088f10ada217c49089c311d232c41998d3b1a9e319c2dd8e49142239c47098289172630643cd80a10bd2248c63a85ed05a617c43b28cb506da1d446a985f318e2321c46e882d0bf617645d38a790522370c2988491135636643758231028a27ac4f681a901ae30ac0be843314b610e409589090eea1aac455874b042e0f741a1834101fa18fc07b8151029e1efc25982a3116e07a41528003144609ac19441459422010c5068a191426370c63f82a71a8e384c24088f11a6632a460c879b0142248c6338c750ada217c4908765196a0db43a88c71190e354c46e882d0bd217b416985f10be617ec5c98e491ce2270c4748cb1066634ec6a78ba71b3238a41cf89bf1b0638e471d8707064e10043a385ff1aca185c4948d931b4a18c442183970ff6177c47c8c93192a1d6c0f3854e81bb283c2198a5b087204ac11289090d5622ac105852d07ba1d2c10b80fd0c7e03dc0a8814f028a12cc151844b03d200fc06e8a228463353c5068a1311e22e9c6998a11008626ac7388ca918ce366460c8e49132a18dc11889eb0352035c615817d025622ac10583dd0e9603cc31f41a9987e310436c81a90d7e1d1c2ff8d650c2e24a46c98da50c62210c3e4892b1c361fec2ef85db0b9e0e542e08c93192a1d6c0f3853e85130ecc71c8e29137d0376155823881af34cc3ca83950b9e234c4948d931b4a1854318861710861f244958e1b0ff6177c2ed830d1ab635746498c951046132a069ca0f185a064c18640d19aca26f43fc40cd86c209a4248828b133e232414488e4819717fc6d2892c819315b41b486db1725010e1668a131432032c40481bd141a010c2198a5b087204ac11286ab07e6082c1ee8217121214b407e878f019e053c0a8834714460abc1514043942606f416680cb14320a1c7148d990dd6283c021826b0776098471c80c91856283c60c879b014217a44918c6718ea17b465482d3141a23c42b6885f124231c429b8cb506da0e3469987511a8e354c2f98dc30bb22e9c5088e49015602cc1ee8b93138626bc07e878f0b72232446e8e13105a17ec14887bf12ca152c64f8cb1066634ec63f8795072a173c46989291b26369430a86310c2e210c30f87c91c623904283840b08121bcc220855109d638f47168e1b0ff6177c2ed86d713a5032628888b305221bd2021ca0d1432284c06581bd091228444d58531050e23c450784fb059a202437580430dd6283450c8489059a284c0de80cb101228441438c7f11e2370c6a38d330ada217c4908e291952319c72480ab0ad202cc1ee89c3135e042407e878f119221944748a171c2632c41998d3b1a9e0a443df834118321e6c05085e9124631d42f682d30ada217c4908c710a6e32d41b6838d1a661d446a38d530be6321c46e882d0bf630ac2d88a0f09f63664189831d0f3e021c16f80031b061f446c882a91b4a24a430a86310c2e210c3e48e310c4a158c3838733093a1734068854480871a34288822b01ae087c459835f07f6021c18b82df019a0a4434486f511e60374088829b03a603240308091068e288c02181e101a61c6206eca0f09f6037423385470356240c090844708c208ea3e7c08708410abe15582af04711b5e36b87468e3300d415144618e960652068c22b116d032e50981bd141a28641c283830d861a341128a0f11e215b460c817d0b62087c06b822b14220dbc50b8e13076638e41e283c319521e6c050892318ce31d442f892118e214dc65a836d1a661d442f485ed05a60e341668e29091236643758e49050e351c6a985110be622cc1af8421010e0c5c63f81d3190e237441680d10bf611846e182910d121bd40e589b319620ccc69d8d4f1276360c6c88da50c2a185c30f832d0ac6085433a8351006e20cc49a8a23085a032a2b1c9c30b761f3a196c061141e26e464a86d70fa21d6c0f18719000604642b1823904f2) (ReplayFast.packedGroup 6 0x283c5068c170aa625fa36fca1506aa11fc12a82f485f70bec6d643cf879a061c01c808e84a3285c11c8251079d1b6e205895c8daf36e43fd46cf8f5a2842365c63b030d0d5e02d86ca840f19041ab419b82d2066c11d40a7814e1a340e3820680bb017402983188d97285403087c70d95134e2f18a0f185a30d42694207842a081a365c06100b60bba35ec8b306891aa612a82f685070b6c141427b893209ea205c3690bc630d44cc82aa86ff2864133837f0815068628381a08d47283c0c387d70c7517864a18932865338e471d870708021ec204fc2b9013d06ee63f8328836306ec50641a193e21782061cc3f188206c45068553141e0684061469b8d861ba44554651941a0efc32088ee8853286432b845884eb10a413a464d942226a42c44517844e1ba434641438a2e050a322c3d5133515b6714856d14310d6e509810b06b518e63cb8650810302040e74635880a264a30ac0830bf5171622285fe8443088435443fd8a6213e2119c5cb154e17120ccc77d1039030e0cc82388133030c04c407f846601fa1fbc94308f50c4e1fe83f71445026604c855c84bb34ec26c8d550a6617cc6d285470c2a0c4a0a1c25d144904ee0a1813a8c6703fc0ed44d389a6189635889988c171fdc71c45fb9426122c08581ce8be3284c245877e8bdf1f744ae44d38b6a266426984ea8ac728642448562827704ec11a45e9993a0db22efc76f0ee224c22c9c3690b25176e41b8835053e17064c589308b5b35a42a345938b6a26622a0c60b1419149e338877b10fd13ce3a58531066d06d624c81b5102112f63e986a087130ae416f831d0b261f3c18b433d87120cf2090ca0f0d3613cc090437b86f62842153cc7f054d04c620a813088631de413b43999b6e0e621c9c7811aa50dee2988779032d0486090858286ef0ddc1c942b18ef60cda157c37b0e7d0aa650886df0ef2252a138c6a3141d071605485b0829f35a429941318262071c0e287448263053c4f88a191426010c14380d7115a28340988383070a1b0c346822b044a283c27d83fb0a8214ec3fa8716826328442988a191426053c506898d0262296c09586348263053c0218a19050e035c5098a11083616b44c68531115a1bac5068a0f04e20b1440482e903e20a443a286a10f9a04c2138ca110836283c2d682790a6222b450682a9059a09c409883dc84e3283c27d88ad0d1a144411584210a7621e41384131848204c43c784bd11fa03ca138c4b5102506960958736829f1bac021814f0b5a28443bc85310dc61ecc43d894d04ee15ac0d28527053d06964e489a7126e1dcc4a0893d1196069415783d4829f28640218a0d1422284c0de841b050e16b40a78383070a1b0c3468225141e09e42a6414f8b5a284450981bd0836122c29886eb0b82240c1088279141e10cc21c8a5b07e6089405a80b30416075c3a5821704e224e42188a7906861d14237824101be033c11b814f1446044c15182b111d9170614889308b5b1fc432945a19306037444885cf0fa20afa2cccda71b7506b661f81ad18810dee63f8a1313660dec3f7458191aa38f2103c7e3040d153e71c854f1c7515de61f86bd188115b62d787ed1c62103c72086251119046e50a86fd02350d5e50a83570e19158e008800f0f5d037e0e2801111c1036e06d80df0f150e362f7838c85a70b4c1c645518bde17c2204c2d30be10e26204838886ef10241bb4547905a17ea2a2c82d1b2514ce4168d9086070c0c49140a18142248a1b6ccb706d913ae6258920892f125c5094461837e238a228c6e310a511064178632881b1e94506440b8f8a28621e9c64d1425036606c85a0877b089442c439f837e1dd21cbc42d08190e561e98a1886eb1bb4507404589fa011217cc0f705f10d1e2ef826e80e7014c025807284db09b41ca40fb81f628420e1c1c103861d12199c0350d950cb6450837486531e541ca43138c2e36ec44742af89b6227c43142ad839e015c0eb42ab98fe23a2154c9b90f250a9e2d6833284e31fcc3f88a11083622141388498854b324c64a84af129d0a2622885b884ff16ec4b2845084db319c3ca42319166144210dc8850d6907a613683988377057c51b815c835309fc490417d90be248206ecd671251010e02189f1008603744e78a1081bb037450b8a111432010c06881a914261b8c50887790a62283450b842b075a0ef442b871b0c8a08ac50783a5135e05f20d4ca110086283406e8a17143203443308903141e296c509817d94221de42988a0d142e10ac3718873075a089431c83a9091e118c2964151844a09dc0e881e903be288a06eca190086284c06e4145919e25ba06ec56714221de429889b909121bac0de80d701ba159c50887790a6226e433086670ed21dac5078277032e296c11281cf1212021c3ad8533053e1264335849d047613c42e640dd92621fcc3f886e1066e1c6c3b98601141e08ac24c8a5b0b1e166206bc2cd12e503461b789ce819b06ec3c440439426286450680d1142e0a2c0a28a130902286450680431426034450b828b081e385460c879b014217a44918c6718ea17b465482d31a6617c45088531135639c43758e49019a23c406e8d470ada13ec42f892118e214dc65a836d0ea2354c2f98151120604c409987e30d860b6c3468511045622cc2108c7f190e38a43fa821b0cb2270c0b281550d9e))) (q (ReplayFast.packedGroup 6 0x283c1ad8a1300fa042c24889091c521d4469d8d5509b217cc2a38d4f079a0ecc71c87f905520a021e6ce290e3200e405b889b12f1031e5078a1904d210ec391855d018e1c62011c84f00460f32211c4b51421107e50886e30861101e3b489308363250c2114097812e283c25a8a1082b328340d8841f02b10dd624d8788820b284c31f8a1101ee1edc37185310e09025e14380f1142e07fc0fd80b3016227c40828521012e03c408280b313e2285c14a8520820b03c40ff89f1040207ec506810506ea1bac4af8a19142e284437189a90f3a1a8c29643f581661d121baca19020a28340788a170ae607fc05880ab13e208040fd81f514260dd41ad8491010e101c3518291102220fc21e84fd0ed6199c21681890c760e5c26183f4892b02cc3a243f58932204406d886e872f0014010801b142a0ae41a4824f11821474508829904b21de40cb8337093a03dc0d8815686eb284c03e81cf1422125c246851e820b284c082828b0d85025e5098a190922126c1ba808707ea04ea02bca13021600e42f885fb00ae1f72046c08d0dc62842046c0b1115a03c450b89f114261e8c50c810b012e08040ff81fb03ea1a2c002808d0d1602c445680f1142e27c43d18a19040207fc0fd8573107620e414f869f010e101c1cb8799092a021c00288ad1426042c37e86eb12a219dc39785cb0c761c6c02b85f101bd1bf614682911261125650689430dfa28421cbc83910760a7c4f88857142102364228087080e1ed424a80570e3210d42908a0d011a18ec3b4844b09fa0fea046ca0d072e023411c815f806a063c0ad408d811202340af47b593221ef44cd469f93e217ec3e28a108d1702c40788a1713e2284c3d18a190d3e08040ff81fb0f6a1a2c24e876910a622b44f8808704660a4441f48538bf61f1450848459426042c2fd81cf092e264241fc10b09fa19dc1e689308f47283c25a8a108d3f1a7c148828d0c9d1a7e50c869f141e03c450b81ff03f627c43db8a110dc626a43e284cf0eae17c23bec89909651a7e0788a170c0e2842347ca110dc6133a19acdad066a36ba04bca110dc6025a33bc4fd0dd61a7c0bf46718c121a3a02fcc67054d0166507805f00b218ea04bc09701e21b0c4f88a1714320e143e2453d8c7a01342fd452390d21f92078c0f1016602d432b8a1888bf125c22f45198e3207620ccc65b0331009e04b802704691076375886084a328342158250867f23d429e87d084a319c450640f1852208040ff81fb0ae602cc1a1833f051a1d144f88a190f4603c450689190efa284c084878f14221b8c33b8557141e285412a841d10c21bac01c8523092e117c468825081e303c428c46718c8e19041df80350ce120f641f8a0e86eb13f427d83749067283c0c786710056112a3d1c0ef0f4520be35d8422905b096423c80de81ff03fc485467b807619ec0ac482384aa146a140c74d046e1cfc140481d80860f92291ca130216148a258c25704aa12c22b6cc2d141e2e4c2ec891282f7210c3fd839b0ad905de0bb817a8a7f310461f8c93192a255c3ad853e89a7285403784d282f705ec26746158c2a284a103c20702b51eb64828982879f074415f437f9a9e260c3d68d5c83a3255c0e8413b941e2864085843506fe01f409d83ce8ff328546c2832704b90eae24483aa8fef257c50c8a0f04ce0f220b6c4fb02d91fbe041835a8fd7211c41a8837110a1b9411e84c483a31f44509800311ea08e202fca0f030e28fc0c4405580aa017c0e846b78d921adc06142638cb6195409b88ab141d086610c8262826704cc42d4453941e257c3f5431588a6000c18a40d5942226ac298858a819f024c06780d514451fb61308321062d1f7638c810104711f3e50a834d0e911f1e15e89928f8b26a406f47bf853209da0f7ca170c12250c0f747bd84b2269c10982c514291ece11581d686731f8c19c47af8ec61d1a3d6c9830b42208c6ad47a58ff60c9c6db44418fe211023cac83112c106c601d859c81eb283407a818b03611cc63a6884c8dc30da437043918e620e44506470185b602b216bca1501c2039c16b88310af1124e3a58779040905460a88a1286070c0c61f80a10f36306460b8a651881102e50c849313b50b0650a82c110790b7601d82dc82c30584506411b8e02046a13dc29f04f50de61bc840a8db70de436d44b58dc612d2377c6ef142d18e62b38638883f107c4b341c1870a07043c740df932e2b444c9400f801e037a18ac3151b591bb6376817c8f1727544d8476d8036005c061476380420074061415582aa05ac3b1876d0b1505ce08881730b051dfe32a84c88eeb283c095872e8ee308ac0e743c98dd6286424883c883031bac0c0476f9432124422d4077877e0c6a014c097005201da0abc15714191cfe043835a8e6f284430488850f0a21ea38dc9a311851b863de86e08e33061c01c88d6896b27c438d406187f614ec25a405380b6014c0e8405980c201640e843159b5e0cc418a4717893a08ec29d85ca8a3f1b8c4d4899689db283c11684ec85db28343c2851e830728541a6806b05d9058631d823902c2060a0f6c7f303d9097e12f8a188073061c01c817e8e1b297c0c044d3864a0bc20bec4d302f91bf650b8609135207ba379c2f30532211450846ef8c1226a42ac425f84be220a15dca150576092c17946ed9332154c0be46e19856) (q (ReplayFast.packedGroup 6 0x4d408388370932071c50980bb07a21bac2ed4099816e026415141c7837a284a0b8c46b0c2a18f209ac107026a28641b782a9142d04d64c5898f020e20d441b829f026a283c3cb8857142104d6234812b020e20d441b829f131611a450c817106c60d7c4598135131e088421981c70456284c22881bd0ebe013448480cf090d071e0e38a12844322cc50c84891426042c11281c70fae1e5c0de8056838f08943b9812b0e9606f4026820e82e30b4412083dd0a2104d62b381079422041c120813501661d1209ac469026a04ac0838241131e2b3c0b8860107e6071c3a2417188d204d409581070482263c5678447142e11a409a8291051a041c4c7898b05a205c42e086eb04420dbc50c4221852224cc2168a17025617e4288828f05160d7c1b183230a62124c34682050906286410b822110d20fac12482970759111e1f981c70e890fce2798204826b041c234898f159e20dc41a83f304821f6c5078135087e284413c895f107a284c0b784f3088d0fce507898b106e20d414887e0820f0fcc50940eb820e03aa1f9c28d037a11a44c7898b159e20dc41a84990fc2283c09581a507e61d2c50880b30a620cdc07b8a1903821d1224aca110a621b3a234c4690d022832234c837106a1d3411e84c51419115e6a38d4f052911461668808813f0d3404f443191121c4a1d5c2cd0755108e508877b0f51101e71c8e3b123e1f0461f8c410eda025c3938a0d0d8a0cbe0c98a0e852b0cbc4c1429394221a0439840dd9306037448285ce84cb2864132888280d70a4c14a80a500d6167a008c0130022115a202ca1902060fbc14d43db8dd2232411a43d1941e284c50c843501750f363a5877704110f2e00e8017142a0d243a443c581f222621e0ca110f0a13321dcc6eb086a24c21d9c70d02fd0e0624c84bc8103125c040420d825608321bac135088d0d4e5078c2b0aa6068a0cfc765135906160cf81850b050d0e2eb88a90b950c4e09c88aa85671b842dd40ff81fe284a0afc15f14190abe0f180d485571e7c1f240bb941e286427a85710176015a140c217085e229212ec5f30bea24146a9420186d216c20d8c2af12b9068e61a899882c3196c29084d1142e10b4159408f8072023c0c3411794460f441898a18820b0dbc4044101826a02c42288a10812b087c1148a2280e3286421d856280a314240284067942e181c0d187550e9e1d842ac40518f5a1682013c0b11432009c1e1808d009a22cc1e08051076638e45448e490dd602ac5c983690bc6028400585d9174e09cc3768c770bda04047148d9901e2384c50b80b50c7a39c40d889f11a66283460c89c318e614dc2a88067096a2842033ca0f185a064c21d8d4705560db46e187511aa617cc03382d1121e2842033c8a311b235a42a383531a9e34ec63382a6804f28640788a17016a02cc31e89f1004e125c28f8a10804f28641c080f1142e27c42908a0d040207fc0fd81f5004e02541e582610d86019c03884b5142101c650784ef02c214b2013c1fb0402023402688b3016628641c080f1142e27c42908a0d14320a441a180270c9e01c427780390f3e1572080c08d143202ac5c98e29009a36640788e13142e08040ff81fb0ae603841218dc3016a02cc05883810c7a2e9c73889f10202286405a80b3011a02c402688b303fe07ec2b987970ba213ec50985cd0922021c1ba41018ada04041b485e301d2039c2728ba704e61bb450789f114321bac21d83c50782351c54b82ab022e1da420289308203041408083690bc6028407480e709ca2e9c13986ed18ee31cc29b8a0f001617b42e8824311662a5c45488b105560db41c6825d0e7e173212eca0f0a4228340c98c19185a39246cc87690f1a13443b08a13121212b4397810b00be1c64699818f0f02097413080771b05045e2e8858f0b99041671c8727077200e2080ca0f0042040428c40c7987e310436086c71449013602684b51421025e36686b680ef0ae403b404d851a15cc0ff8a19015601344f880f1142e283c04b826b040207ec0fa874314260d6c085807d07b614841e48a0d052224c421e87690ed610b433684fd089618ec24a8397134e0412026cc2d0606002c0468a1901562e4c1b4817d18ee17b450780971b3203c47098a17040207fc0fd857313e234cc5098c7f0a921d94484835b174e1544043804d0bb215b4474836d0ea202d431e8e710a42283460c819300be34ec6aa84d90be6151c0638d471a9e045c6e18404822f01f473880871c9238a408b89f11432283c0858e71092239243b489310dd6370c1e641178cda045c2e488010ba235743998dc306a5031e4078807101a101c2e1409781e2285c04b89f1018e11a4168890f1421031e0fd8201012e28642118a13141e07fc046835b009a008c4f880ab17260da42f180a1001605f463b85ed0eca31fc2a48ba70ada23a41b6838d0bb201f40858491121230b46cc80f11c26285c2b980b50a7a39c40638d470a420a0450c8a13141e0d6c02680230ae6370c2024281941a30640c9805f1a66370c3c08d471aa617cc69d84d90a8e353c4f88e49141e28641ad8a1300fa042c24889091c5236641e686eb076624c471c86690ff2036c140440593e239241b485e30142002c0be8c770bda1d941b6838d1432283c2a485d9174e30b429087f10fe6283460c819300be34cc140c4051432) (ReplayFast.packedGroup 6 0xdb663f8c870ada0db209ac8db026a1392274cc7f0ac6284a205cd330815139e69d8570894b31fc5098d3311ce12241d986c909ca34ea21ac9ab0b15102e205837f0d9225d2205cd331a9e0dfc4c187af12e90b764bb851e8503142406e41c7943212440e340a58d3a13f405282dd050102964f88a0d142608ac50c810b0a06029216ec28d03f50a0634e8a13050216f427e82dd045627c414687f50a8d0b7650b8a0d142a095415c822b1432042c0528439009a04ac29e851108961b7c28d835f08fa21a2140c4e914321a74115877909fa284c08587990f1a2a9c2d285b70502283405284f109ee1de414089f1098615cc4dc89f10952286421a86eb141a284c3bc867d0aaa164444f82dd09ce1294205822301a9102e3b0840b088226722b9c2a90e61140e3b487f507710516154833709320512274c58309fa1a7450c828d0456284c08580a50dd62a9c2d284f109ee15cc50b877910e626ac2c2859105ba13a428189f1092a0dec17c86670fea24c22c2c42b006e08540ab4583941a0a3411585728af334ec1bf8d8c8ae727c414885468ae30fac1d9456398ce1a942b1456f98fe321c50985e906da04d42b6cc6712e9158e272813511b5151e5098919142e286408588610cee04f40fe835b010604e432b87f687b3284c03e83d900aa026a2a2ca1504aa11e417a43af8b0e1a3c14c83ae8a7b283c095864108950bbe3bc82ef0e4209642c543ef94320fbc1b7810309160a6a0bdcdc302f514ce1bc82bf1a6625643d7830c8a4f30ac50784870b660752254c4a9016e266a290c95911ea255c46f44e383a2138a18ac3151c35147e64384e486b336b46d7833112b2227446c407f80fe284a177c2f50f760bbc14c83590ef216520baca19046a18f42b0817507290f6e69d83da8a3b284437184948a270afc09a826c89eb34f428444f38bb20de2276ce39123a38ea1a3cd99068d13ae2d68369088d123605683531831121e615848688d3025c4ba43b3829e11a41b4c9051a9d08163a5877704090c66115879704050b5624682cd063107564bb812d06e905564c981bf0a9102b61b4899909d6220410040a7816208b410140a58766283a036c0a7141a01b414580a5051e0b54143829106a2075455d8345116613cc145806d03aa0a3c16a80ad06a202941a288b312f6029c506815509d913ce279895f0f2e13ec33e865889e719f450744e598ce13920aac79709f60552276c67d141d13961e88c7f12e912862d582b084c72834215852683ab029c03681d50cc2283433e8a0e817321b405c855c83ab01b40538a0d03aa1e5c33e8a0e83ab284403686e310ad029e0368a190e8a0a2c05281c304c627c42a68a0f044a042c1d2406d94320a2c0528745051a070c148808300da08942fd406d941e257c33a84fb12622864245828f05aa070c4bd8351051602941a288b30e8a167c14c8a110b362854041828705221c5437a81cb00da0a3c16a8351051602941a28291051a0a1c05688b3038619d44af897b0e8a167c14c859b0efe24d450684a10d1a08ac32c816d02d6139450a406d942e0dbc05b89ed131a27ac036822b03aa029c26581a71419139605b898d096e232c29744d98eb21d4c3ae881f14490c563fd83151b6d13565d385d90b6513364ba86b106f1131650a82b90cdd12f650a89b90af112b60508764838f071c50c449b81e60702244cd33029e11a43a38d4f0ec623d469d89770bdd02a6054899909d622040e24487846230d4275835318320712241ca0d182e154c2c9432f86ea25dc60c8553065e305a064c5eb019105f61e280a10bda1d940be4397803e0e5a1f9c3f3142109ce118827288d335ac29944519ad61512223cd6b0a8d0ff66b4854484bb1e0412e43eb8f0235521eec75104b90f6e3a88d5486db327c1b643d1993e2572181c30318ed002e181800a8143028463b43c58142002a1c8c3910b710de61c885ba86eb0e44639436986d216d21aac3690bc502a605485b480d70ae403540bb8176284a009c0130e89015e02b8a0e80bf0de402f413b810604ea19fc7dd141d05560a9815482371bfc08d43238fc60f6a153c83314190a5e1bc82a685030ff4508427d81ee19ea094c365084103ae09480ea80230b3c008423d86aa0a02110c0e307890276699809c841b27c448740c98bda03220cfc21506e905f64d682d28193067c169409d942203242048ca90aa2027460c879b0142319c63a8765096a06a2064c09d18321e6c050800b0bda319c63a409d82fa02842f180a9174e0c0c615809d0f36305c10a8c2d142208340648220841b08342408a12819327c4064417d8016319c63a85ed08121544654876502fa27c4654417d942631fc6458a1119421b8c11e8a110dc60a3431c865b0dc605f409a8999185a30d43cd8c17033204ac3cc85a90b7e0a4464a8c930eb61d4c4ab8895095e134443086790d061aec37584d509da144c19f423d8c72283a06cc7f301b105f65d38639015205f2118c0a90bc50886371863883f727c429040d989ee03620e3c10b04f904d64ab876d0d9a0cfa083ce13119e385205bc98f131620dc41a82d1020e0a7c09a874d0ade09ec27b80b704561dcc0fd81c7053e0a3428741c7941e08b42c282310b8d02de09a8107106a20dc14f898b016e0a3428740b7826a1d3411e8a19141e05c42348a0f0256))))) (q (q (q (ReplayFast.packedGroup 6 0x93c04387210466174c48040ed8636165c133826107860eec0418239046a03b407e81c908b902f614c858a804b28644f886e3014a284c06586670cc219a4506812f006e023c3758349004a063c0c5863b04c2093c1488077054622cc0f08814804b009460c879b078a19840d480a10bda28340c98c2d006e2e4c10089770a6e00ac50b8a190dc6284c065812f135234cc2a88e130ef208941938e291a8e366432084230ef6153c46c851d0bee361422285630bfe239c0a78da51b760e1c30f81a1017a0bfc0e1835a817b168c065402598321e6c1e28661035202842f68a0d032630b401b8b93040225dc29b802b142e28644f886e31426032c3338669025e26a40478d330aa21bac7098779044a0d2415c83271c52351c6cc844b084605743bd84a10a9e236428e82990a4a1c842fb8d8505760bc424c8257049e11142b1891b0bfe239c0e6819b029e000c6d282391b7603b41c3861f0342118c2cf80250469023e2b382250572283450c84910216023c0c381590c7600bc0a487ed072e020c31e873080571b8c5098779044a2834097866101962864248810b028a066422580bd143210cc21c825506920ae4506802b005e123c0af871d03b209841e18239075a049c0f1827683b328642488317010610a20afc255141a0c7c12883bf024e078c06780d5074e1efc3c340bd942628645068661025e1b8c11280cb04aa0d2415c82a3017a1c740af419985722864248863b0ede1fb41b980830e89057e0ae826310e6096417a40bd941a194432087d8806f1b8c5098779044a032c1a482b9141a2864248810b014a00dc0af807d064a22e4037859704d622cc1b1835f0332109402a809b017a079c06780d509a506664f886e30cce19a40cc832500de1c0c354874d0c910666506812f0a820c94388806f141a00dc3bc86690cce1b8c4f8819102fe095c1488811124a11ec07b815707b21cf406a80cf06ad057e50989f1044a1984506812f019628640af842d084a10bc0828291087905fe17b82f3114e1cc2092c20d0ed20492082ca190922042c0c3803909de063431d82610aba041403b415f941a00dc5098225025e198406583491432124408580a502b21bac0af801b00420984127807705220a8c45988be82bf283431d854082b30d240c380990c7505161f686ca8283260c137410587f20d8c3c540cb9426285406580d901a21a043a640d1844a1b8c0fd8a171432124408580d10d2a03443bb89cf01e214c416681bd020a1a9c21a8511121211d40ef83a4819728544d58a131432124408580a50dc627c450680cb142e12a43bc81410a8e24f44a0815905a220d441b85670256215c4b9878d0f3205140438343144a088c06a4159928224f450a85310ef227c437189ab095208342b38857044a06f43c6879901ae0d6c04387050686232c512821d0a5d0516216877103e614744a6827d04f5050650a85310ef227c43718a0d142628643338669025e1cc424d82250282020c3a24141837a0d6a065ca0d0856306450984b5185a28540a08159010a2e9c5c985d9141a064c3bc86e30256089403e815f00be021c26180b71ce21e6c0d480a1040225dc29b83c50bda158c1c68dc30a6226ac6c18a190922042c6cc817f128e0fb406586eb028905fe3718779044a28344398531135618ec3f2844b056207cc06a802b129224220afca15141a21cc3bc8a1314321b8c068876f0c76112c215840d04720abc09341598dc6159c4f88779044a28340958a1510e612d429889ab14321244085815f106a20dc14f835b0e7a07cc1bd80d5054e252400283ed093a1bac0ac415f93e228641128a15109a06f41ad4141941a04ac50a88730f4d03d616487c68197285c70a8e490195017650a82b90dc62834095842b00ba1c0c103845f01e9032e12e85a5088a032a087cd3d1a9e0a5203dc2b906ca01ea052ca1913e2284c11286e3014a215c0a084fd096a042c0bf8439033228342258191031e043c50a853d0902124454b804d02be085c2d1835f03ba076412780cf0a35057e240820e80bb285412a8a0d08560ae42b387790dc60e5c128815f0c8e1c7436f84130a3608e412c847d08be0cdc02e80f706c60d7c291410f8ef21b8c4f880a5021e159c42b86670e9a0d3c4264207942a283401b8206871f0a4443041a19c9239c40d08dc30f9503d6506842b01ea1be4486838f08b50fb650c826107da1572110cc950442324a00fc021003e237a071c0e101c6187207cc0e901f2187200cc0170032237a2d2cd3309cd161e37185868b4318940564347868e1fea2acca151b0a0c9c47b454793e21342242c585190d044e242846e821f044c0878772874b0d7c1b18a22869f1b8c1d2411d8ab222641a7811c874b151c50981bd1432122c085822503ae13f416683a509f62a5c02685a1041e05fc21c84330a220d7c0678213070a1d122d0c779028227c43b9459b8baa175c38d864480a30afc02845958eae180c259447986de11e22c9c28909c9163e06e8d8c8b0f27c43e2456d837a15b216ecc7f05b916161ba86b112ed160e5d380a90bb223ac2b7c231095a158c0c98a0d182e0dd42b74177851e1c020b4c17702d208ea2b9c321077e2524319456d844a0234107456392ee0db22aacc870269151e3b380a48a3f1d6c2a74479858a11e4404450393061142271c74709c5) (q (ReplayFast.packedGroup 6 0x23ec19e8e410249051636981418c2e210c09dc61f11f604be0658e41024f0ddc092c5070181047e6db8442822f18ac71f41058b5e38ca07fc7c90c4103c63e48e3281db369c6de40d39b4a183a068cda51b79033e1e285ec8017002c2f640cb9ce2189a060ce710a71012e0258a1880ab015450c4015892e245a006c00d0e89004e00a8012817b292409d40b99046285201ec03d141d01f62ca8a10809313a4508403f872200c60568374803b02e44f88005003a20c4426401d803a0124018818f00fa285c50a834d142628640858255044a12d40958189007e241a024c01d142a01f450b82550856001437189f1143228541a68a17105a0e9c262401d817227c4002801d1062213200eca19142a0a3400e834d142627c45068225021600cc25a81610522012401f818110c1007637189f1143201f450b8005017a285450980ab1432042c03e8a17000a030400e806f0f9d030650a8a19142e123c15c849105360c2c28840bd942a09541478a150cae20b416381828173284c05c867d141902e650980b9000a0a3441880d0817301f450b8a15058a0d3400280ab068a0c042a240af899612ca052c2731331026e222860c812328641c18264811f0ffc48f872909c502066498c9512ae147a03eca13000a161c33e8a0d051a07ea03dc6c90a6501e60dc837311fd01de1b886570dd20202025ca130916042c32185fb0176015c31e804b017101d661680d304da324c64a822112b21d6c30e40738dba2064135843080e326ac1bd4005851a001202ec4e10b3900ae2a9802a80b7153c71e405584720984155405388d20afa026c32b0c51011e1aa8c350b4216cc2c28554808b272c15f40418ff600640a0403d80e2286450980af044a06f41c180410c2a08d201dcd990c6200d46d240379b32183c2ff8da5064e360c273403587fa0da4228402f8c1613b4512402b850a164a013cc7f1a8e366416e89751a760dfc6a784511b4a18c2012c22111ea2612010c36510a1006e26b8248802f00f42254005850e032c5098a190922042c37189f1000a1ddc32d81fb142e089442b828b0036005c192805307b203541e54017800a27c450981fb142e12d400b86eb071d006e0fe813901061dc200bc2251432124408583ed09021462002c0cb14262864248810b0dc627c450682b90692006c06582b91426286400b800500fa0c942cb88b30099001650680cb1426286424880a5004a00840c7818b0c7601ec0024021804a005c50989f1044a1984506812f0196286408580a5030e112c0608005004210b4148843c8043005c506812f1432008401a8239004e07fc07e83f480432834097801703ea056a00dc01b00fa0c9445c82670ef2215c112877100a60f640f986e9075e00bc07b8157085a151a00dca0d1426286424880a50036063c0c5863b00f60664002401b942627c4506812b096a2864397829107710016248801b004209841908005116601da012c0f1002f1b8c50989f10ef20894506812f0cd2198433380cb06920ae450c84910216009403e83250b2e0d8c1af8017085610b4212842f142e26a4015822500aa063401d88690962079404d82e3022d00ae0c3843d093214940a84017814a032c012832514260ae450c88b904d601f42cb88b30cc228342488017003a01ec08586e30ef20894133812f0cd2199c0158a17135201140528a130196199c3308669141a04bc01283250572286445c826b00fa165c459802b1a8e06a46168c19006e2e4c10081930f3602844bb85370922005c00e807b0ac62e9c2ec810b13e20894633829707260f142f6838d04ba0d7c1b1826706920c9c7248d99032200ec023802f028e0a842d68d330bfe34ec6a7898308a236946dd805b0216070432188a7046a076c16c835680b739c4398826f02f5011e50b89a9064a01f412185670ef20894506812f0922042c12b829110221c3c49284b10d22186c0fb80f7093a08ec0ab811f00a61cf4067859105e101160c386eb1022126411f852510f6128407b802f024a070411a403b844a05fc029402b9432042c11282b9064a01f42cb88b3117209ac015825505722864192807d0b2e0d7c1b189f1044a0d245068491021605fc02d81db03e606f4398805c8057061c3758291102100963308a0d142627c4112812f01962864012842d084a10bc08287f50879009601b8567141a04bc33486610cce032c50986e313e2023c012802b0c76052412780ff072d00ae0158a17141a009401a889b005e00ec3308037143227c437180a51426032c3338669025e023c3758e130ace08941a482b90922042c2258045141a00bc01a8c190f360f1433081a9014217b40c98c2d006e2e4c10089770a6e34cc2a889a90dc6284c4f88779044a1764334866701960c9c7148d99008e0d945d3856307ba01cc17f83bf05722864248807508d618f42b980bd0abd01d617f8a190922042c14582fd0c8602440ed40738e6236146e184450bfe185c30f81a11b7636942738c67052d011e2d180ca808b03b44598365008a011c03a8005047201cc45989a90dc6284c4f882250cce032c052824b00f2264c09281b5053d01ce03982b9051601e2039c73105de0bcc4a480730e7903fe3a6804280f32864321807906120d6a03cc643143212440858317010603fc03c8174800b285c4d4877906920ae437180050fda) (ReplayFast.packedGroup 6 0x256400f80f903a2319c10c8c7e81eb34cc6548b9306aa283c616815f01422e9c14d85d9065e14dc4d688e71356033c20483dd1b3238a450c8a171c261f7c5068c19062a064c36d8d3b0306043c2ff834b007638e471d8707030210043a382a080830c9c6cc8b9306aa283c616815f0142033c6548d3308122e9c14d85d9065e14dc4d683dd1b0a11142ff8e29143204141938d9917260d545078c2d02be02840678ca91a6610245d3829b0bb20cbc29b89ad07ba361422285ff1c5228640d78c170082103c1468e4901ea3854633803f04a904165068c19062a064c36d84e71a760c0428482951b1a07a41cd8105081e0a34724812f1b86048a082cd3319522e4c1aa8a0f185a057c0508ba7053617641978537135a361460c8a0d03261b6c2738301064e3664067840907ba11142ff83151a76142414a8d8d03d20e6c6d08e291432285c70988fb041a0a3472481050196047c19e85dd0182141c7208e391c761c1c200874712b20a1c6a342559b860d1207ace49036a0d246c285d9174e32a46cc8b9301ea0c841928dc3050e030c6a386db09ce34ec180822f02460dfc1c58c7e8083305c0da8349064e36645c98355141e30b40af80a1019e32a46998409174e0a6c2ec832f0a6e26b41ee8d85088a17fc7148a171c2626a407a81ef06420c9404b86db09ce34ec1808dc3050e351c6a7828d1c92056c0c08041113506be5c98355141e30b40af80a1019e32a46998409174e0a6c2ec832f0a6e26b41ee8d85088a38a450c8193035e103c1468e490512286450781af12860954148843c85133854633828909ca139c6e1815a8583283c0e38a12835f1e1450b89a90c9607bc3ef81af0f86141442082c10a4a13fa07ac9a901ea1bca177c2ef09c90d2e6548b9306aa283c616815f014228340c98c19040225dc29b89ad174e0c542ec86db1b860e4c69e810f05050d160f3813514250cee6548b9306aa283c616815f0142306410089770a6e26b46cc8ba7062a1b6c69e810f072600ec6c6896303010cae38f88a90ae9095650c8255141e0d2432582d10fd61bcc320877514250c7e091824a863723d446d424b90860e6c12582c9045d0c565068a0f032630b42ec8ba7183232a45c98c6703750a0e6cc828286172864714840f02f50c066cc83270da50bfe5c98ba70bb20de2171cc2d141e176415742d99b321562103c1230303210c117839b040e384c082412598fe321c2f4853f06d9041670d8105041a032c714812482eb0ac415d8617108623ec311818102e9099e1718958845f210c1cd812f936e04ba0fbc14f09ce007c07c896505b902b663f8b93015a2e9c475803105b103a60748491130e04ac35588ab016a02cc361865704ce0d0411789b108660fa41f341479c5238540fb8543028d0bf63c286090e09029605289771952139436d8c1705df064c17742f7844a242217ac2e502610bce15f853f04d909d61f584ea81d30d2c10b827481c30384074823a85e3113411b42ef98ce0a2200bc12b002d07a66cc832703d10b8e00f896485b3321c0d8411388e6044a164c2071c250b1e2f287a485770c9c2cc42b1864e1832157cb93174e0a6c26642ab8d860c4a0c3cd3d021e061a153ca130216089424582ac854325641a34283806a056c317815084d30d9c134828284f72e4c13d429f9856283c5c98c19040204b214dcb9309a909fe00f827e830f061c131427d816602d4124412d92ea04b411a427b974e176415942779a8e26b447385a5029e236c110874684e736646c68da10ffa1b5c19889470bba030c10c426f8e8e184a132c10f1b19098e6cc803b01a6050211dc23b0e2e14ec2b4880b07f5094e001871684a338f46d68daf066222742a7424f8cf224d2125ce1b020a083406583770e6a0302124c28b064508d65c984f2845b25d40968378824f1ff409389b71c26081c09741279c3604141068181024d088e6c681f4843b250c32a8936843334cc186420f922a283a106c6231c51008615c8020840f103c50c41f79c2a285c50c8e29081e07da0ffc7fd0dae0cc44b685dc83fb370c0a041f782f628520fac32702c107ce1aa848c83cf361450a815703cd04f609e823883db0c0c3b241e78b4a11140ad41259c5a0cf47218124831f185c72486d3108604ea00bc18f045a005a0adcd99064e056a09dce291432285c70a840f027501be50a806f064a0bca0f2c3930305078e1f6851883bf0cec26841dd837e0d6a0edce49025d07661f0887103d904f61308252803b0074055813d14261204455400993920022029c1d100a506a606181a88387126443086eb12be1f5c38c413d94c604f450c828b0272070c50941c99a7600dc01d81408387020c248810b0dd2073a0dac25704aa285c30489a907ed056e2ff815a82eb032c0ba41a983a227320d0c8b30a29066623a82188323025c0d1415f82be02b20c6ce490a0d062e375895f0175062613586f4830f201401a4183900a13aa0c0ce29143239047218e391c761c1c7168401062905fe26c88210eb1056e30b815a82f70c9c0a3c60d0b320e1c0a34175824a0cf20b0c60d0b3205020afc6b1034505766d080e312d102a605486b1014904be311812e824f032c093415b8da6051a0acc0c106ed03fe31180ff081e389a078ce1b01e1055e69983dc82a3034c6d0861701a2051e30f88430196))) (q (ReplayFast.packedGroup 6 0x1acc27086708047008c50780051421008e0118a10807f351c0f24023941e0a2c0458023014e25cc16781388047022c5078a190046285c14580c319522e4c1aa8a0f185a057c05080cf174e0a6c2ec832f0a6e26b41698d3307ba029460b80f5174e2e4c616829b0bb232a4509813518ce00fa07acd3b04ea34cc6548b9306aa283c616815f01422e9c14d85d9065e14dc4d682871a8e239c0528c171432008c50b828d1c92370c2078e151c5234ec0e48d4f06fe260c00f80f9012e319c2a540c3941a04ac07586c31156284a052cca917260d545078c2d02be02840678ba7053617641978537135a0b4c69983dd011628640118a17051a39241458dc3081e38547148193025603ac02e86c31a7622ac1f584eb18fa072463382c11a8e102a045c481142501765078c2d014901462408a128047283c50c802314261244085822500ba073c0418051051604e415588c900822832028c0230a6226a40978e1300ba284c5078a190216124411281cf01163924616854905360bdc6548b9306aa057c0f689ad02fa01446c180231b8626a46cc8e290326069434682dd0e9615a412e844501860c5469e83eb0766034c1438d4708ae03d2097ca0d0f0a18244a185e70e0a2214082c65d09bd03d64be8058818714c430481ef0e5a1df202ec481142501660c387071a7a043c01d8187049638e471d87fd0e521ec2028c0231b8632a45c98355141e30b40af80a1019e36647148349050e0a340108d471c922e9c14d85d9065e14dc4d682d302ae31fc0208a0d18320c540c986db021e34f46338393007600d427580d304960d1c69980748083284c1128a190216124429889a90f0a18244a180d90082073c38280830dca1b9c44284990e761ce400080db07e20aac135837308b101060df84f88047008c6e18ca917260d545078c2d02be02840678d991c52286450a8d85064e0d2414380211a8e2e9c14d85d9065e14dc4d682d302ae11142ff828d1c92284c248810b044a1204020878501b231fc0e7804701061694180824b0246043c02886e50dce26244428499000219ac189856918ce0abc15f8c9504421f4437d849d00b9014650c8491141e089408581cf01060ab463f8609142a06d43c289a9051a39241a480210bb22e9c15c8ca9185a38a45c986f30e0a0c8429580c30a9e09b43a281fd182e01e47094041942a0c9c6cc8d85050e32a45c98355141e30b40af80a1019e0d240108ba7053617641978537135a0b4c0ab84450bfe351c6e18a0d18320c540c986db021e34f41c9803b063d008e6548b9306aa283c616815f0142033c7148a191a66102402081bf142631fc0f68549135a2e9c14d83dd0bb20cbc64380231c9204bc5c98355141e30b40af80a1019e32a46998409008207b44d683dd020a360c22281bf1426286424882250216073c0458e4900a215242ec8ba718fe1b9c3728d991c5212646e180f5062a283460c81930256017c6338d3b006e0fac28480dd007636340c08da1068e1ff403a8dad128e01646a3412f942e385420781c71a8e239c6e18c67055e0f4469d8183017b0dfc1414023942628642488a0f044a042c0e78083027e02f401188aa820b01040df86e50dce01445098a190922283c112810b039e022c6e183271c9215242ec8b9306aa30b40af80a1019e32a4699840903da26b41ee8ba718fe36647148499050e351c47380f5141a306418a819300be043c6338d3b030600ec03a85ff068e060207ac6090d72250c07a85e680a3010463f8a19037e283c2a48ba717260d54616815f053617641978c870142033c6548d33081207b44d683dd142638a450a8d85088a04147248051142e385420781c71b86056c0f382770ec61392082ca131432124450782250216073c041813f017a008c4554051942a0c9c6cc8b9306aa283c616815f0142033c6548d33081201040f689ad07ba361422285ff143206fc2a485d914261244112810b039e2e9c63f86e70dca38a40458e4900a2384c0e384991b8603d44a18a0d1832064c02f826d1a76139c22b8301040d014602081bf142628642488a0f044a042c0e7808b1c9228541938d9917260d54616815f0142033c6548d33081207b44d683dd1b0a11142ff8c7f0a922e9c14d85d9065e321c7148c67055e0f4469d84e70602370c0ad81811c7238ec091891f07fe074402840f5941e284c1128a190922042c156843d0e4a078a045c083141e089450c813f017a008c0454041941e010450c80f513560554168897281eb28540208349004101065c98355141e30b40af80a1019e32a46998409174e0a6c2ec832f0a6e26b41ee80411b06111450a8e29143203d4207828d1c9204bc0208a1501b20412097ca0d18320c540c986db1a7600dc1f5850901ba00ec1438d471b8608bc19d8359068d04164d589930d021d3207acb9306aa283c616815f0142033c6548d3308122e9c14d85d9065e14dc4d683dd0082360c2228a151c52286450b8e130c961fac6e18a0d18320c540c986db1a7600dc1f5850901ba0a1c6a3828d1c920a0c194833a80830c9c5c98355141e30b40af80a1019e32a46998409174e0a6c2ec832f0a6e26b41ee8d991c52286402089ab1326370c143884b106e20d46a388e7051a392407a840f020a03643408236820b283460c831503261b6c69d8183021e17fc01d822f068e) (q (ReplayFast.packedGroup 6 0x8c0df8a190a92283a01bca0f044a04ac3ba814d041500963f087d3050e1a82011ca1118fe003420d85d9174e2e4c01b828d1c9200941438022804b285c70a8025141a30644758c67045a36146548b93174e176401d8355095a26b40be80ad04ba111463f8a13142a28646e182871a8e16941858d8d021e0bcc6158079011d00de6548b93174e176401d8355095a26b40be8a131b0a28645078c2d05360cbc1468015141a306418a80a71a7a319c12e83eb09d615c401b8079011d00de50a8c7f185a392450c800d0bb22e9c6c28ca91c522e4c50b8e131b860a1c22b8d8d02ea05ec02885e4804b19542a6402392be1f14372849903b21a8443b88c680430a2c5098225014900565098a19141e042c1128491001a106c50a80d9002a0a2c008882d037e1b940ee8909055a1264041886102721bac01c83ed067d00565098a0f0216124450b87c5128606fc37281dd09a21bbc15683e109320c4409b88c7087a00e400a40119426283c11280b9060a22ec047400d8046284425a8a19001a25cc1678a13010a089c45d8744801b32a45c983550046003424180a1019e28341468d330812154c60b8a19004a285c2078a111c2a39247148ba711d617640ea8dc30a6e26b41ee8a1318fe03a469d83eb09d6072401b828103fa09b461581c718ce009a006c00d1432009450b8a13002227c413e828b051e145a006c023051a28640128a17142600444f8827d1952370c63f828b004228442078e151c9238a45c98355174e176401d84ad02fa319c4d680a3183202b41bc825d050e351c01f8393030e0bcc615812b00f2003434d40a392be26ac29886550d02028c0df86e70d1a126412783bc814719fc14889348023008c50884b51432009450b8a131952124463f840f142238541468e490042008c6cc8e2917260d5405e80c3010a089c61581f318ce22ec0f6817d18e226b464380a31a8e0044508802301620a340108655078e26ac06d401182ae306410081b1007e370c0088d830b4a034c0a886171b1a187c08780cb067a03042838e4111f6210c3698dad1b5e0cc44a388970351004615c87b90e8a120417080108147028c13440bd80460a340128a11195231fc50c8a17081e38547248e2917260d545d385d90076370c256817d135a03b460c80ad04ba319c11a82871a8e00fc1c98d33017903b6011828d0042284405883c71356195406dc9930dce143a058ca19004a285c509827d0b4e008c14680211b8632a463f8a131432009450b840f142238547248e2917260d545d385d9007612b40be89ad01623064056825d18ce0bfc6998d3b07d613ac14180bd1a8e24140e3898318560bcc28440bd9a7602f2058c835106e09e4340850e804b0a340128a0d0046257c148877e804b008c010828d004a269c4f8864f0fe61fc431a87f305521d32012c02501620d9428882cb14260a3c28b40cd8cbe09e424c80da8187284c1138085117612441b28549051e0332012c023004a12d450840a9995217645d38b9306fe319c1bc40a5814a0922047ca13044a12043f7874480b338e471d8707011d00ee05481f2804b28441468021004603b41468021050e370c0118d47142631fc65485d9174e39246cc8e2917260d540618d83004a030c6c18021051a0a1c6e18d4718fe284c65485d9174e39240118e2914322e4c1aa8041015204ac60c8c6702fa23ac0568583025a09742d28393007e0164709828b00f2003434d4025985607cc293829b03da05f4074812504ba16941c9803f01a6319c015812d18320bcc69e810f007636341258da1004a09ca076c02b141901666cc80d300b2363408782bf1926325411088f512ae1d6c3d8854f028901666cc80d31b4203b402c824b02820afc3fe870711ea1ec2061c28d00420a1c6e18d471432284c2488c7f195217645d38e49004636647148b9306aa0c9c15c80c3185607cc293829b03da05f4074812504ba0e4c01f85ff18ce00ac0968c1905e634f4087803b006a092c1a3805104c6384c13e85110fea22cc14784810dea092413580830abe0b8418b40519c7238ec20383ff00a1030e1938021050e351c63f8a13195217645d380231b3228645c98355008202a460c8c6702fa23ac0568583025a09741c9803f0bfe030c63381931a8e32a470980f51a66009a07ac28d1b8632a47248e291432092c0a08e391c761c1c39483ff123e1d1c0e882bf021e0d1c6998958805728444af8655108e03644aa84c8804328540158349004100ae0158023096a2842015c28d1c9228541938d991b0a32a45c98355005607cc0508ba70bb2149c29b89ad019e0e340118c2b053603a412e84450bfe31fc7148dc3050e351c50885a50602092c0918d331a760dfc633827a81d331fc6438a1305ba236c508876d0de226ea028c91f03a20862015cca90bb22e9c50a83271b0a008c6cc8e2914322e4c1aa80a9014203d450b8e15081e370c1468c671c9231c43b280c9135a01440ab84450bfe050436985a5142603a45068c17005503d65088a15051a39241938d991b0a32a45c983550bb22e9c054817d095a26b41438157088a17fc6a38dc318fe284c0118e29143203d44af86550522132207aca0d183202b41428c670b4a1334180824b0246043c15f8c93192a255c3ad854f0282384c061c48101d1029e0c98ca905dd029637487ee8117) (ReplayFast.packedGroup 6 0x9b42908218807314c42b485650976118436a80fa8047003401b8017141a370c143854317260d545d385d90076028460c80310a6e033c65489ad071a055c4758d471c52283c18a80a71a7a043c01f8393006a183401c8d831b1a1664421839b051a392409d81270bca34cc0114039802e283450c8a0f142604ac01c8079008d00e6507828d1c922e4c00b8c1911d628340068287006e17645d38031014e0c5469e8ca906aa00ec0508537135a351c1c9810f006a319c067838d02ae00fc0c98c2d18fe370c2a18e29142e384c69980751b1e0584040807e806f28445c98355174e176401d80a1002e30640188537019e32a44d6838d050e055c6c28445142a23ac5068d471c5228646e18039015a31fc2d28037142e38542078c67025a012450c8037142e005c5068a13025601e4023404998560a341798e49021e088a01bcb9306aa2e9c2ec803b0142005c60c80310a6e033c65489ad071a0a1c0ab8d85088a285401c8a0d015a16941588c7f0022370c4f689eb11d6351c7148049006e005c5068a13143204ac03c8046809330ac1468e491a6634ec0548d8d0576092c1638c67025a0bcc4ac8d5d01f2272c133830c806f384c6548b9306aa2e9c2ec803b0142005c60c80310a6e26b41438d850072283405685a518fe370c067838d02ae111450a88eb1a8e319c146812d1c9234cc2bc80368073005c5068dc317260d545d385d90076028460c80310a6e033c65489ad071a0a1c0ab8d85088a28544758d47141e0c54053810f0b4a363415882bb10860e6c01c8017141a283c50c812b0092284c03c8046809332a45c98355174e176401d80a1002e30640188537135a0a1c6c288eb141a283c05385a5142a351c18a810f1b1a033c1c68157088a370c7098c670fce0a347248d33006d00e601c813a808f0a2c147869a8047319c5078193172601d463f401799522e4c1aa8ba70bb200ec0508c670eca26b41438d471422005c69988e70a621a0400688310a8603240ab87850836284c7148a1901b2008c24c80a31b8608dc63f8a171c2a283c61682e30fa615ec20c8047081e0a3401f8d3b1c920dfc01a81611b1a363c6c1885507ae13843e882bf12b2007c04b8219182e0a3c010403785760ac471480771431005e5c98ba70bb200ec1aa80a11952319c06482870eca26b40ab8d85088a28546388a111a8e00347148a191b8602bc00682871422284c50c808b006e0894145835b01060aac1488241002d00de1438a13006e285c63f808b14320a34724840f1c2a08946e18b93174e176401d8355014232a463380c90eca26b40ab8d85088a28545088d471c5230b414d804905c616940fa8d8d021e144c60b827d0d1902be5078c2b053631fc074822d0b4a029450b8e15081e0a347248d330af207d2052ca1101461b9432a8785115a18244d4894300ba156c0b487cd05221bd2051c41b0932005a045c481142500de50c800d050e028c5098a110f0a004406c808b135218241128a15069227b44f5841b115a02944c486e5110a12643e9866b09220bdc1ad82b9006e0c1440d871d015d029650c800d142628440458225142a0d240da835b05720c1437940a3928628444d48609001a1e1420d81ef0dde0a34051865512be01743bf819b0dca1262051ca19050e284c508828d1c92384c5c98ba70bb200ec6338c7118fe321c6e18355014232a40648765135a055c6c28445142a351c7148c2d05c60a6c0238d33094a34ec158837f1b1a0aec03b408b8902284a03dc07b043101fe15886170bb22e9c1438d47195200347148b93057607d44218e391c76101c38381270e5209ba03bc1f504960164163405d8f0a022a01cc28d1c9100be36c80e10aed009627d88ad1c7238ec383802509f622b471c8e3b09da182c3838727123e127c3c884db005e227c412832a8047110430240118022284200bc6a10fa6008a008c011001a005c1438a0d142620c41e38a190072285c4d5841b01b2126406f87ff046e06fc3e986a1141e0894085828d039e218401bc6eb1432042c18888490791005e01b8287002200345098831078e286401c89ab118e037c4c087ff037e040424c80170fc21f4c35040179426089c50b842b1432283c00b810b051e01fc15680770646123c126845908ca096c11c4037850e00440068831078e106c4568499006e1bd43e982790a9900de6548011001a2e4c1aa85d9174e00ec25689ad050e351c616829b141e064c02e839302fa055c01f8c7f1426319c1718039142e28641468e49083620c41e38dc30932103c4d580df037e34cc69d837f006a051c6c780751832107401b40398022003401c88310c6e023c2208884811f28343c2810480730034008883114320f1c31b8829037e1b9c1438499011e040401c8549141d023e3738441046e12644e089c9097613dc04788ad106226ac50987ff037e0894085812b051a0e7c0e786850e96021c2e583430baa1c7c3b0832c811f283c39588b50d421e443b08875068500e632987e0804b247c129402388360bc2008ca190072285c0118a0d0022284c006828d05220a2c1478323047e0092011c0110caa1532008ca0f143200e450b8023001a023c50c800d0072004450b408f942a20b40df8548807300e450840519286077a01cc00d051a1f1437286e700720a1c24c87e10fa61a8201cc00d0f8a)))) (q (q (ReplayFast.packedGroup 6 0x10650a8d83008234cc5068c19062a239c0c9868d034a04ac02f896b18ce169403a8027016a09f404982170b1e01e42ee884302e2384c6d086170dae26dc05d8623086610e4026808e8043360c50a8e29143200842ee8da10dae034437b884311f6188c027808f1c7a0ca431440579a8e08642ee86d7011e34cc14e404f8c46029c06940219a66018200bca0f004228440278a15137214c43bc800d142606f450c82250bf6021c085848b03ae008c2b386e313e202dc3ca87050f261804303849d083e164444c811509ba08cc00b886710f9013e0068021011a0b141a4829100461af450c8a13091606f45088a0f044a17ec043810b0dc627c40fd80dd0d0a2834095856d009e27c42b3843d0772250433486670ed20f842cd85c8809f1dd402b814b02920262025c307061e1442010ca0f0042284402d8b93004617645d3803b06aa32a40be80a10eca26b40108a111a660f7450a89b90a62150c6c1800d141e284c0de8a19054e08946e1810b185a122c63f8e29083602dc1438d47015e239c5068c19062a04ac0c9868d00be13d42c78c670092013c05a84e700ce16642f2863d10861ff405d839b136e04c4311825706fa0b5c709854f0095016e50a89b90a62284c00681bd1432042c245822503ae106c4c5898d0f260bf4506868d034a1d2c0cb80d5093a02f444c404b8dee025c71e80b88043003450981bd1432283c112810b0916075c5c980230bb22e9c01d8355195205f40508765135a0a9c6e18c7f185a0a6c06d8e2908f20b14709802112f628446338051006e013c05a89ed13d6262c4c683d10c7a09740898213012211dc6a383930522012c4568a1112861e1430486ef078207bc0cd84cb09e201ca025ca0d18320c5409581930d561a8c4b584330872288c4018247066a140c03b8d330c2e01d403082bb108623ec311804b05ea3612025ca0f032630b403a82c70dee023c053862900f6142c1bb82a50102182c71e4021801a0b1450c8a13091606f423c8a0f021608940eb82a7142226a420d8051009e02d431e82130096008405780b705ca04ac09886a280970a446548b9300462e9c2ec8a0f18fe30b414d80db143200345098c67006e0f441aa803b01421d944d682250916042c50881bd08f2075c16289a900a2013c05a863d0122351c1098477022605f412e8e1306920a9c6e18e291b0a16940258a0d18320c5409581930d561a8c4b58433087202c451188030c2e34cc19a895912d2179416382bb073226dc37b8623011e029c314807b0a160ddc64a80810eb6016a048ca13141e08940de8a190876024412f813900ad014636a868d110e283417689430c1207bc270811c8097284c50782251432250c02885e1087a1c940008887016a012a003c327000e36642c781e91b4223ec08f86230dee023c05382c300f600641bb889b018503763cc81ea81b700ec24240d3810201ec19e408f811e029c03d8377010238f4164811681971d8425340c9839a131c25581b70da1031e2c78da101a2210c47d809700f60ddc0408e3d03fe1bda061ce3d010102f62b4800d143212544a6859101ee13740078692817301ec040837681630c9c04d40af88820142054cd3312d6163a003c297037634f4003407194221b8c03840a79c86063204bce410319023e70e8e2c811734f41f540819c9225c203fce49019501ee724850c80f3111406940778b5a1832033c4470c19018606e8d8e8097012c507403f807615ba01cc2f7142500de157827a806b133415940318372261a004c8af001100be1c68156804b101c4ba80588047035c0064021941a14c4220808f0e6d005e1d0856b13a1005661f8c41035a06ca006c00d142100466a3807a801b004425a8015001a00442c38a171432283c1478020802b283400889f1051a036414980148023004450982271432021414588bb02ed00465088a190022005c143800d141a008c509841b004a0a4414786a1005e1f4c13c402f92be13ec456828b04fa1ba4148868d0d42205411587cd00c1009650c8017141a0044509812b00f2011a008cca917260d545d385d90076028400b8c19006214dc4d682871a8e00440068037141a008c0568393019e0e340ab803f12be31fc50989ab083627b44f58e29142e384c22082791a6634ec054803500720a347248067005e363c6e18543088227b44f588ad02c200942b2821b10ee0a4437a402f9856306450685d9174e351c6548b93005e06fc35a8c6713820a7c02480c705e6209c4ac402f985613ec45685d9174e32a45c9802f04da25646ad8d5d01c6209c415806104761e440c2819d09b60f540a1406792be13ec45684c10f9a249c37a40398022003401b8017141a30642ec8ca9004602b41438a17088234cc69d8b9306aa2e9c01d80a1006214dc4d68d47072631fc50980a9006a384c067838d02ae00fc6e189ed13d6150c714812b044a00e40128077001a285c0088a19006e005c50689eb00460a1c4f684410256284c1128039004a31fc60c8c6705fe042c2ec8ca9015a34cc69d8b9306aa2e9c01d80a1006214dc4d68d47072602a401a8e13019e0e340ab803f09f626ac2988dc3115a38a41468e4903ea363c033895f09f622b414886a1102a1f344e54067857e256407180f9104e1c5c073860700ce236425b81bf0a5901de6c18d8d02c20a3472440499a8e) (q (ReplayFast.packedGroup 6 0x5f40508765135a31fc63386a5182e0a142a984e504ba34cc27380790c2e187c1ed81bd075609646a38027108623ec04b80b91c7a1bdc007898d0a99000e00188b6802322144c687f11261003e6338c7f0046305c17f8a0d0f0a14c40068a190d32155c236800f0ffa30ac0088da0804b28640068a13000228440038a17037a0eac23a836f059a257c27d84b504fa0a1c00b85110d1a22cc1b1835f044a087c233811102ce1fd437a4007801a28641478035016618f40128d83002636645c980230bb22e9c01d83550002284425a8ca902fa02843b289ad1a660f740158007050e351c473895f0522132460c828503ee01e46e1800d142606f427d80b7005e384c30b80ad0e1624d449e854d131a27ac4f6828b0a6226a463f8e29143215a405986c30fc6042407e878f18ce03dc07982ff019216243a58783034a082c29a8c2b0f5608ac36982f3093a1d1c24f88430b1e113c45488fb1b42058c15286230aee015a01ac00d0002008c2a6898d052228440158007004a0a1c29882cd12be13ec25a8a13037a005c288868d084222cc1128659041e119c25c816502c6159450a8a111356285425b870902de15f411b883510b900be1668a19091611bc13e839d0746005c3468131044a24441f1402d8dae1bdc04780a70c52094405c4025801a001c05b8a110a6200ac000801313520b344af8a13037a2864245828705220a3c145854d126a13244f689eb131a10b401683850c7a1b0c04181f10a220b84012402d9432284c23c8349059a257c27d848b08de0ba417281f102621d143f1862d021203f43c7826b01ee1bd440b80c90b1222cc19984cb07a60152012c8b303120c5a003c02b1726008c2ec8ba700760d540008a11096a32a40be80a10eca26b469983dd0026370c00682cd142606f46cc8c7f1c52286450a8d8508f20a1c193823d0b8a384c6a3861711ce00bc4f689eb005a306414281f706020a44147828b006a0e1431e86c30106144463388b3000e009437a4035801a008c0008013143238a45098d99037a284425a802b142a361469982871a8e1764654802d183202b438584791c26370c5c98355174e00ec0508765135a239c14281f70602210c47d817d07ba0c9c2e286170c460a2c148802f13d627b411e89a9059a257c63f811318ce00d4003851101661b0c3f1878f01ee032400a87fd1b4225a42c780451ab9009613583b4802b1bdc04780a705b202e40128e3c800f0a1401a82911a8e257c27d8ca91b3222cc1a0836306be1c5437a80170d1a00540e58225043e272c615865910060afc2808243000d00b6006802f131a28540008a111352284c50c87851286182402e802c805f1534000402b800228444d4800d12be284c50c8a0d05da1e144a18609043a13844c6802d00562852016c47903de066c377401394220004009841b050e00ba009c03d001a008c5098001142206f44af88ad09f612d40168287007e28645098013142e00c40598744807f005c34682250522196201eca0d14221e1450c800d142600040098a1708f228544d58531050e028c37285fd0e0900e6699870a802f08ac3cb868c8027008c0008a1108360a1c017800d002e257c4568a131432004c01c822b044a1fd4138401380460004508841b050e00bc27d88ad002e12d4509800d037a00b44af8a1900260fec04380370522196201cc5d3142612d40de895f09161a342b48437010e12fc01b855b0932048201bca13037a08942fd402f8cbe0e0413c4013850e00040068a11096a286400b841b1352284c0de822b0d1a02cc05a863d0012257c27d848b00261b0c3f1824102121e3c105854d11da1ecc07b874b13d626340bf84ce805b039c07040178002283414380a4800b1e14396400194320034509848b141e042c00b8a1714220dbc0008005059a0a2c0de8225054e11e401c82130c2a0aac50a82590272090420180eb041603dc506874b092a14a44c681c2802331fc50980230bb22e9c5c98a0d182e144c0544001941e008c2ec8ba7172630b414d8017142200fc0008779142e00b42b38a1500e234cc5098225001a02dc37180d50a3a046c1438d4711ce0d5401d80a10eca033c1c683dd113e228406e85431b0628642078e151b86042c2458e29037a02340eb85fb00961d4c3ad875d0b8a289430e861712a2053c30f86d3108623ec04b80b91c7a1bdc3fe8da112d21c2c4178a0d1832064c02f4001941e28640068a13002e285c1b781bd005e008c63f8c2d0bb2283c00b8a17142200b450a8c67006e2e4c5d3829b01b632a41e8800d142628640de8d3306de0a1c6a3870b1c52103c6e18e1506aa00ec0508765019e00fc1c6825d0a86360c273809b0c2e187c11280b70836122c06c8681046e126400087d30832004460b868d11fe1b0a008cd331432103c71485130b1e166442188fb012e02e471e86f70ffa1794008845b03a100be506812b11fe011a016c00d143211e450940179b86008c616829b141e2e4c1aa85d9174e00ec050876518fe284c067800d1c52286400b8d99142200fc0028ca9037a089401e80391a8e00bc0208a19001a284c5078005059a06f401c848b1352089430a85fb007a0a9c1a4847900a202d40b882130226004c23b82ab0272100c10580bb03160224049843308721e2c51180bf04d6098418482910da208e40f0802d06d5) (ReplayFast.packedGroup 6 0x257c146802f142e284c14884810d42193c208868710ee21c40148a151356265437280a2806b36640178a171c2a103c6e1829109020a3c3278687195226b40ab8031006a2e9c04282271176268201acd83141a34cc6a38c170f360d4c61581ed135a239c63f8a13038a007c244802100f2210c1c3803391f6076a018c01d141e257c50b865501560a44208802903421bd2014c0ab142e06d42d180650e8a0d8c1af802900d2018c0b3847f075100be14884c8805b00cc15b82a28057054c0b584b2801b0034265402786ba109c0cc401f98fe284c6158a0d182e007c0e28134804b0dbc3bf8a168047283c357817902e61eca010cd8309ce1c2c6c18a150da603440ae846c803f121c6158a0f141a305c2a981c512b5006e3cd81a318ce1a9200ccc170f3628342d2814f11b6007c07c81910d4900566a381350e16001c4b4801f01f2014a008c9ad0021004e003896904fe0afa008c5a5063609da005c3030015001630b8004801f1154507400d81ca05fa003cd4704c9000e07880ff00fe0ddc00180c0800b1b4c30f884300fe23ec04b81588007025c053840f1c4e1bda000c28d1422001c509800d143211e450b89a9001e34cc714800d1432001c50980010006198423c8e131b862e4c01185d9174e00ec1aa8ca902fa02843b289ad0caa306450680ad04ba004c6cc83271b0a171430b82870b4a0c0442188fb0c46285c6a3828518fe1c2c148828f0516001400080030cc232a401185d90caa306450680ad1a8e1c2c714800d1432001c50984791c262e4c5d3803b06aa05f40508765135a09740098d99064e36142e286170b4a0c0442188fb0c46285c0de82850cca2ae463f80b30d8618f4084856118ce03dc17f801501921ff46d089690b1e007c1e74005910e30ac63382ff002a0bcc00287fc801f001c000800300260a1c00682bd142606f432a8a0d1432122c148828f001e22cc1a086f5002e09ac0948389010e084c18b863d05c207c2007c00d1432001c5098001000611e450b8013057a06f42458511016618f423782df063a0b541358087019a1b9c2614007942a284c0068001000619840de8655141a199432f801300462864007897b131a0b34508853109f600646c180131b322e4c01185d9174e00ec1aa800100061984654817d01421d944d68655183228340078a11015a09740068d3309ce01e41668dc3125e198c50a865f0e9a284c0de8a19091631fc71482871a8e1c2c633800712d20bfc6d080d110860e6c0088e1304fa144445986f504d60dbc1d5839d0746207200cca1704fa00c400b849307e614440cb858b05f222cc21087450c2205ac11f844905d500466c18a1511f6188c01685dd12b2016415f8097044223d405c87b10b01003e5088a151356003c00680010006198432a8a0d142619940de821100260b3450a89ab0a62198c32f874d1572286424584fb050e0044709836f075610ac13e839d0746221c28880170926010c459836306be06541f2839508e209ac0888103076e006c40940118002000c32a8c1918fe008c6998d4718ce0bfc6c180131b322e4c2ec8ba700760d543308ca902fa02843b289ad141a02b412e84e700f21c2c6e1800712d2368406888430736003450980110ad2221c61582f312b20082008cd83002636645c980230bb22e9c01d83550002000c3308ca902fa02843b289ad0caa306450680ad04ba34cc27380791a8e1c2c6e1800712d236840688843073631fc17f801111021b6429f82f30a660082008ce291b06004c6cc8b93004617645d3803b06aa00040018661195205f40508765135a195460c8a0d015a097427380791a8e1c2c6e1800712d236840688843073623ec31184fb001a284c63f8a1905fe00446158697006e021c33685cd068622c42e985d10baa1ccc06382bf095e0a440654011809209b4010400f942e38546c180131b322e4c01185d9174e00ec1aa800100061984654817d01421d944d6865518322834056825d001a284c0de8a1906de0b34353866504220eac23a827d0d1a08a44018887185631fc63382ff05e6022c0a780790926005c2078a150a622ae42458e2909f606546e185110c2e0d8430f8d47007225a46d080d1108623ec04b80b91c7a1bdc3fe87b105f61012003cd83002636645c980230bb22e9c01d83550002000c3308ca902fa02843b289ad0caa306450680ad04ba139c03c800d059a285450981bd1c5228643f482b5003e00640718727138e1ab436988430736187c0078001000619846548655183231fc0118006801f163c6d087fd136e025c05c8e3d0dee384c1b783ab04fa1a9c23a80950d19001e15f8c6705fd00162c78da0800728440068a130002008c0de80131b322e4c1aa85d9174e00ec050876518fe38a450c84b5195226b40be84fb12be0b340038a171c2a103c1b783ab051611e46338259142a360c3528531016e370c0128a0d182e154c3c280d9050a1394699825d09ce0f6c03c86170c3e00ac45983611a8e009c42188fb012e02e471e86f70022069c19b8557000628342b486c3000a003a001c7f5126a1c5437a842d0ce6031413584a3077a0fbc1738203047205cc001402b850e008c5088025141a28640068a130002004c0038a1708f2285416685110ad2001414586c31c52103c70a8dc31b0636645c985d9174e00ec1aa84b51952))) (q (ReplayFast.packedGroup 5 0x22cc03286f503561962002c01d1856002c5098a190922222c5d3848703da38a40558a0f0cea0a446cc8a171c2631fc4af8007013a0a343278931126a370c65481330e8227ac4f68745135a0b6c35f806503e2020c0ab851118ce28546c1829903a61a24352800d096e231469980111c760012005c007003a284c50b85870016284c240801d141e001c50980ab142e161c42d866511e20022005c0ab141e216c332895f09f605e42408016800b17140024009941e005c45684fb12be1fd40708658800f28645098007037a00745078a0d002a1abc32a80ab059a0a1c4af8291077a0f341d88a1706de009c146806d0a220424459836306be193c37a868702cd001e1438a13141a005400e8a0f0caa02ac2408007141e257c44940078d0e2864003828d1426120400e8a0f141a195400a895f001236646e18291126a251449f84c90d5e0ef404e8d33182e1e6c1a98c2b03da31fc11087d50b1a00c43d087911b0614d40054009906202ac00e8a0f141a195400a86af1426257c1de83cd052226ac00c801d141e283432a857f12be24d44a2893f0d5e284c1de84910d4200242c688ad09f6003c011879110d621dc43c87d3102a06140ce81730c3201f40a183df021a07e421b4019939e080a005ce151a8e32a44d68c6702ae239c00c85c5031d001e00e8a0d182e1e6c1a98c2b03da31fc50780150442002c32a8553142a361400d8327013e2e9c4af81c51126158c6548c67071a055c00f89750b4a0afc04d80070576285400d8291003a283c4af8d47064e0ae41a68d85002a091450686551a6606d403788df12b217941cc839b051a13240144015850e005200dc3610156145200ac015004a286400e8a0f12be283432a80ab142606f410282cd0fea006c50a89ab01ae01b428881c1116610fc27d80f70056196200dca19003a283c32a895f037a02ac01a802e802b283450c802514260074507828d05220a3c240895f0caa132450b8935085a00541a8801d141e257c32a80ab00ca14540da87450cae22cc38a802d0f1e03bc27d83190cb2135c01b40159b06285470a8dc3013a34cc60b879b06a630ac0f68c7f0aa602ac32783191952254c00d8453135a00445d38c6708da055c04d81c5002a185c2cc8032806f090c09e4035882a105c148851500d622cc0c4862c8067210c014ce291432285c70a840f00650096014828d14320074507895f141a19540558a13037a0b343fa80250c9e13243438a17004e144403688b306c60d7c03481670de900be3fa84790992285a014ca0d003a283c146809d1c5228644af8c170f360d4c32a80ab1856284c0f680350156283400e8a0f0caa) (q (ReplayFast.packedGroup 3 0x5f461581ed135a055c507895f015619d410a8209077a0024148819f126a19e460c81c5045613ec0bc874102660b6c6cc800518fe351c699828b11ce0ce403281f11b06319c14c84890d4a01e40d8870b0042002c4f589ed1b86144435f884311661a241cd86f50cb204640e5816b02da1f440098da10ffa000c70a8107119a19344c484bc8017283c4af89308013007450784b51426001c478801d0156001c507895f09f619d400b8179001100165098481003a283c27d895f000e02ac33a801708ce16340bc8111000a0074507895f09f602ac33a8007002e0a4450b89a914261b8c372813311e21d0416d85110e8a) (ReplayFast.packedGroup 2 0x2844000828700060b344b9828d003a001c05587f5000a22cc2884005941e19844af85df0009001e50980ab0006001c0de874100d9000e0018481142500165078797041d000e0018291003a283c146864e800700740038a1311e22e9c2438ca90462))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808440400900000400000a000000004000000088028000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808440400900000400000a000000004000000088028000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808440400900000400000a000000004000000088028000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 75, 77, 87, 91, 122, 157, 159, 182, 204, 207, 218, 226, 230, 235, 243] 0x808440400900000400000a000000004000000088028000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
