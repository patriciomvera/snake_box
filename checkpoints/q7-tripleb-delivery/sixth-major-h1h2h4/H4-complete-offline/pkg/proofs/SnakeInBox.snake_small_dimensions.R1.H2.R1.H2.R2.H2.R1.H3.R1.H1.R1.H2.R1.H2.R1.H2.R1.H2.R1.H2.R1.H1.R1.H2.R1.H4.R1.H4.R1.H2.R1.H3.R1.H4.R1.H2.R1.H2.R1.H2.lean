import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe61ac31823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1d239c63867)) (.fork (leaf 0x1be2844f897) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ee37c6b897)) (.fork (leaf 0x18624c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x6604c)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba3344684d)) (.fork (leaf 0x1e61dc39853) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63cc59873)) (.fork (leaf 0x15229c52889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16e2644b893) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b232463889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a472869)) (.fork (leaf 0x1422744c821) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15e27c4780f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1422741081d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2c45682d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1da394718c5)) (.fork (leaf 0x1b627c4d893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ba36c668cb)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x15222414809)) (.fork (leaf 0x1822c457891) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762b45588b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b22644a889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822e45a8a9) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a23346584d)) (.fork (leaf 0xde1ac3384f) (leaf 0x123896))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x114a27)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16626c49883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x20230440841)) (.fork (leaf 0x17a2e45a895) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622bc5382f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea39452865)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xb4561234)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19631461883)) (.fork (leaf 0x1ca1d432845) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e25c4781f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1c23646b8d5)) (.fork (leaf 0x11e23445883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc568a9) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d439855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d22c454889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822e45b8a9) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b43582d) (leaf 0x122894))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da394668ad)) (.fork (leaf 0x15629c51883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b634c6585b)) (.fork (leaf 0x16228448889) (leaf 0x131832))) (.fork (.fork (leaf 0xe615429843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e62ec59893) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021e43a859) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3a472865)) (.fork (leaf 0x1422744d895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee3cc738e3)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca33462845)) (.fork (leaf 0xda1ac3182b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1822844f899) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2b44888d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13a2540e815)) (.fork (leaf 0x1622b448831) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635469853)) (.fork (leaf 0xf21dc39867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2f4568ab) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ce394718a3)) (.fork (leaf 0x13e2744d81b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a23346288d)) (.fork (leaf 0x1021c43786d) (leaf 0x124898))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16a2744c895) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xda1ac32863)) (.fork (leaf 0x1ee2e45b897) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x2022043c861) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023fc60881)) (.fork (leaf 0x15e2ac5382f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb8569236)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ca19431825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19224444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1622a452889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d232462889)) (.fork (leaf 0xfa1b435865) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1822844e821) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1941a825)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba354698c5)) (.fork (leaf 0x10c177) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2f45682d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ca38c62865)) (.fork (leaf 0x17627c4d81b) (leaf 0x13783e))) (.fork (.fork (leaf 0x10815d) (leaf 0x1ee3cc6b8d3)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21a433865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14227c4e891) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda1341680d)) (.fork (leaf 0x1622b454831) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2ac4582b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x202384688a1)) (.fork (leaf 0x13e2744d893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1622bc568ab)) (.fork (leaf 0x17e2f45d83b) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3346584d)) (.fork (leaf 0x1de1bc3584f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2644a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xda1ac2684b)) (.fork (leaf 0x16a2944a835) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021fc2f83f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1622bc4782f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ba2744681d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb6565234)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1c632c61883)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c53867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c6a859)) (.fork (leaf 0x15623c45883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc56831) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c234466851)) (.fork (leaf 0xfa1d439835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1722644b889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1722dc54839) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1131cb)) (.fork (leaf 0xfa1b42682d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3345686d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1b632c4d85b)) (.fork (leaf 0x12e25449883) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2d459835) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b235462855)) (.fork (leaf 0x104a07) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239452865)) (.fork (leaf 0x1ba2844e895) (leaf 0x1388c0))) (.fork (.fork (leaf 0x10815f) (leaf 0xb255d2b8)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1c22844f891) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f637c6e8db)) (.fork (leaf 0x13e2444788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1da2b45582d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62744d88b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1ba354668c5)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a23344684d)) (.fork (leaf 0x1e61d439863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2744a815) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1be35c698c7)) (.fork (leaf 0x12622c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x85)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x125643274))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xba56d236)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ca1d432863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1de39c718c7)) (.fork (leaf 0x14227c4781f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13224444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x6a054)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e634c59873)) (.fork (leaf 0x1722a453889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1da3345688d)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43584d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239454869)) (.fork (leaf 0x1c22844e891) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1be36c6985b)) (.fork (leaf 0x14224447889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe214426849) (leaf 0x7a0d416825)) (.fork (leaf 0x1762dc598a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x106a0b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2c45682d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ea39471865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ba36c6a8d3)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2444688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc48831) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d432835) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x109145) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1762bc5588b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x2023846e8d9)) (.fork (leaf 0x1b22844c889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10a13f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x13a2644a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xda19426845)) (.fork (leaf 0x1722d44a835) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3b83f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17e2c45782f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13a2544681d) (leaf 0x139842))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb5563234)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19631c61883)) (.fork (leaf 0x1ca19422825) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de39c63867)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19623445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc56891) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233464851)) (.fork (leaf 0xfa1d439865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c237c6d89f)) (.fork (leaf 0x13225c4a889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822e45b839) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b63346588b)) (.fork (leaf 0x1da1b43584d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3945686d)) (.fork (leaf 0x1c62cc51883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f636c6589b)) (.fork (leaf 0x1a22c448889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3646a895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d2394628a5)) (.fork (leaf 0x1422744a88d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb155b2b4)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ce324638c3)) (.fork (leaf 0xd618c2582b) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14227c4c821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be3746d8d3)) (.fork (leaf 0x15a2744680d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc39867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x107147) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2b45588d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b62744d893) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x133836))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xde1ac33863)) (.fork (leaf 0x16e2cc4b837) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235c63897)) (.fork (leaf 0x20220438861) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023c460881)) (.fork (leaf 0x17e2bc5582f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb956b236)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1d436865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19226444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1d22a452889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1d234464889)) (.fork (leaf 0xda1ac3282d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14e29451883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16224446889) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee19c1b827)) (.fork (leaf 0x1e62dc59893) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e43b859) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1d239c728e3)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1b43582b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1c22844f89d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15a2744888d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xde13c1780f)) (.fork (leaf 0x1822c456831) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e639c728e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x17e2ec578ab)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da3346584d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63d4798b3)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba15422815) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722dc59837) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2022043f861) (leaf 0x12b826))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11b806)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a324628c3)) (.fork (leaf 0x1ce19c31847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23646b899)) (.fork (leaf 0x15626c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12222408809)) (.fork (leaf 0x1e22c4578a9) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e234466851)) (.fork (leaf 0xea1cc32835) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e2b45582b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1422644a889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722dc4c839) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da344668cb)) (.fork (leaf 0xe21bc3582f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1a625449883) (leaf 0x107607262))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2cc4a835) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ea3646a855)) (.fork (leaf 0x1021f42e83d) (leaf 0x12a824))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17e2c4578a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da39462865)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xb355f2bc)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d239c54869)) (.fork (leaf 0x1822844e899) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15e27c4888f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762d459893) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b635c69853)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622b45288d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1b62744d81b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1ea3946a8c5)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19a3144684d)) (.fork (leaf 0xee1cc31853) (leaf 0x12581a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x114195) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee35c69897)) (.fork (leaf 0x18622c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x87)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3a473867)) (.fork (leaf 0x14227c4b88f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1c61cc35863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d239c53867)) (.fork (leaf 0x1be2844f88f) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x6704e)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61cc31853) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1622a453889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae2644b893) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ba3344e88d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d232463889)) (.fork (leaf 0xe21b435865) (leaf 0x121892))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239464869)) (.fork (leaf 0x1822844e891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1f63746d85b)) (.fork (leaf 0x12223c46889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc214426849) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62d459893) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e635c69853)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622b44682d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea394718a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x118629450))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1b235c6a8d3)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c64859)) (.fork (leaf 0x15a2444688b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x1e22c457891) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d432855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x107145) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762bc558a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1722844c889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822e45a899) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ba334658c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x10613f) (leaf 0x2023c4778ed)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xba15426845)) (.fork (leaf 0x1ea2e45a895) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b85f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1de2fc588af) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ca31452865)) (.fork (leaf 0x17a2844e81d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb4d62234)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a631461883)) (.fork (leaf 0x1ca1d432825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13623445883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4578ad) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21d439835) (leaf 0x12681c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22e454889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45b899) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3946686d)) (.fork (leaf 0x1662ac51883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a228448889) (leaf 0x105603262))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021e42c839) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x17a2744d895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb0d5a2b2)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca35462845)) (.fork (leaf 0xde1ac3182b) (leaf 0x120810))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c72869)) (.fork (leaf 0x1c22844f899) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2b44e88d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc214427849) (leaf 0xea1541a815)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x104147) (leaf 0x1ea3545a875)) (.fork (leaf 0x17a2b45582d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ce39471863)) (.fork (leaf 0x1762744d893) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a23346284d)) (.fork (leaf 0x1021c437851) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc4b837) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be3646b897)) (.fork (leaf 0x2022043c841) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023e460881)) (.fork (leaf 0x1de2fc578ab) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13a844))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb8d6a236)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x202304588a1)) (.fork (leaf 0x1ca1a432825) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1be27c4d897) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15226444809) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x610a212422843084)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722a452889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16e27c4b893) (leaf 0x134838))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc5a899) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b234464889)) (.fork (leaf 0xda1ac3284d) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c22844e821) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f637c6d89b)) (.fork (leaf 0x14224446889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021e43b875) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1da2b44682d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1378be))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1f63cc6d8d3)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ca334648c5)) (.fork (leaf 0xde1b435863) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1822844f89d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44688b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822c456891) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d432835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17a2b4558a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d88b) (leaf 0x114621440))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3346588d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2b452825) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16a2744a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xde1ac2784b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2c45782f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb6d66234)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19623c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x18620c21803)) (.fork (leaf 0x1822c4578a9) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e234466891)) (.fork (leaf 0xea1cc32855) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15e2b45588b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b22644b889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1f22e45b899) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a2334658c5)) (.fork (leaf 0xe21bc3584f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16625449883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1722d41c835)) (.fork (leaf 0x16a2cc52835) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021f43a86d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622bc5588f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3b472865)) (.fork (leaf 0x1422744a81d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb2d5e2ba)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce35c63847)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c48821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be3746d85b)) (.fork (leaf 0x15e2444788b) (leaf 0x130830))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c69893)) (.fork (leaf 0x1ee1dc39867) (leaf 0x128820))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1da394668c5)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e61d439853) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023e440879)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ae34c63897)) (.fork (leaf 0x14622c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14227c4d897) (leaf 0x125643484))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xbbd702de)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ca19431845) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1de39c71867)) (.fork (leaf 0x17e2844f81f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15224444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x79072)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d22a453889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b232462889)) (.fork (leaf 0xe21b43582d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227448821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x16224447889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc214426811) (leaf 0x15a29416825)) (.fork (leaf 0x1762dc59893) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e636c69893)) (.fork (leaf 0x108177) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2b45282d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x1be36c6b8d3)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4e899) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c4568a9) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae35469893)) (.fork (leaf 0xf21d42a835) (leaf 0x12781e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762bc5582b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b22e44c889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722d44c839) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x19a32c6284d)) (.fork (leaf 0xde1ac2782f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x16a2644a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xde19c27847)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1de2c45788f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17a2744a81d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb5d64234)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a632c61883)) (.fork (leaf 0x1ce1a433827) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de39c53867)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c6a899)) (.fork (leaf 0x13623c45883) (leaf 0x12e82c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c234466891)) (.fork (leaf 0xfa1d439855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1422644b889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xfa1b43284d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1f636c6585b)) (.fork (leaf 0x340580a012223846010) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1622b41882d)) (.fork (leaf 0x1722d459835) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b235462895)) (.fork (leaf 0x102a03) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239462865)) (.fork (leaf 0x17a2844e895) (leaf 0x138840))) (.fork (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1822844f891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be3746d8cb)) (.fork (leaf 0x19a2b44680d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2d459893) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc39837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15a2ac4682d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e6394718a3)) (.fork (leaf 0x1762744d88b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1cc31853) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63dc79873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee1cc33863)) (.fork (leaf 0x16e29c4b837) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee3646b897)) (.fork (leaf 0x20220430841) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x5)) (.fork (leaf 0x1de2bc5588f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de3a473867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb9d6c236)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x18e31461883)) (.fork (leaf 0x1ca1b432825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ce38c63867)) (.fork (leaf 0x17e27c4b88f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1922a444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x640a813024043084)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21d439865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722c454889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc5a839) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b43584d) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16629451883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f636c698cb)) (.fork (leaf 0x1a224446889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea35469895)) (.fork (leaf 0x1021e43b839) (leaf 0x129822))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1ea3cc728e3)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1ac3184b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4e821) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235464859)) (.fork (leaf 0x19a2744888d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e22c456891) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635469893)) (.fork (leaf 0xea1942a835) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15a2ac5282d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1722dc5a8b3)) (leaf 0x1f62f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19a32c4684d)) (.fork (leaf 0x108a0f) (leaf 0x124818))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63d479873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x20238440861)) (.fork (leaf 0x1722dc53897) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2022043e879) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb7d68236)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23646b859)) (.fork (leaf 0x1962ac45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc54831) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc2a835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x102145) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1722644a889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1da394568a5)) (.fork (leaf 0x1f22e45b839) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a23346588d)) (.fork (leaf 0xfe1bc35867) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16625c49883) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ea2d459835) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1aa3144a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1622bc5388f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea394628a5)) (.fork (leaf 0x1422744681d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11a804)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a232463889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1e23a472869)) (.fork (leaf 0x1c22844e899) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f63746d8cb)) (.fork (leaf 0x15e27c4788b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622b45282d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x17627c4d893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ee39c6b8c7)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3746684d)) (.fork (leaf 0x1e61dc39863) (leaf 0x12589a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13e2644b893) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1be35c63897)) (.fork (leaf 0x14624c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x5b036)) (.fork (leaf 0x15e29c4782f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239c638a7)) (.fork (leaf 0x17e2844f897) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xbcd722e2)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19e44dd865687771c3c5d28708876f12e425d877e87330fb42018ab107310ed65598aa709150e664168a2f13d10e4645188a704c90e3e47281ed11d10e361a7834b04bd0e2e1a9835104bd0e26234843e870b22844b1438186520cbc134437f9f363eaa174c2e91be10df61748dee86f70ba46f6437985d237aa1bbc2e91bd10a361468d0686eb0a346824373851a340a1b7c28d1a010da61468cfe853b0a7467c4367853a33da1afc29d19e90d6e14e8cf286930a7467842a98552336a1a3c2a919b10d161548cd686870aa466a431d8552334a18bc00b19950c5615e8c7886230af463b430f857a31d2186c2bd18e50c2607b8c56856f0adc6234307856e311215cc2b918710afe15c8c36852f30a415f829718350c1615f8c16855f2bec157429b95ee0a6a0accafb02b1050657b8140813b2bec04e406395f6018a181c2cb087d0c062e38ae50f910bfe23482fd8ce61c3217cc7110cc61b5217bc6370c722c4a179c82b145e27aa178c82b145e2142177c26f0ade22bc2b142eb9c0a20ec70342e99bca00046f342e7912e226c589425995fe096433e877a8587020c03c42bb8daa2e0436942b5989e31442bc42a9999e09c4668429d99da19fc677429399ba2d1c66f42919a121a74685428d99f609d467e40f9997a32ec5a08c9281e703cc653400b801632dc653828100160a9415e8cb701f231a463c8c8b00160af407b8cb701f232e464f8ca11926321c63b82c318cd0a0663e8b3f18fd03e66538c5f166e3182005c2e701f20af463d82a518da0aec62e82b7189a0a441468293053a0aa4140800b1f523e9c5ee400b80162faa140c28117f10aa61548c02853b0a74608429385263082146c28d18610a4615a8c3e81f30af415280f7056e0ae46478c9118fe31e46348c6b18c231646238c3905d20a5c1488c191836305460480f9180d0ba6614860918490b9e15e82a501ee328c6528c930582322c63c8c6b0587315c6278b3118a10b066498c7d167631fa15fc2bf180a09b460342bf8522302215ecc6f04e631c2152c0f70576316a07bc2bd057e0a9414b8291185630b46128c191836305460480f7180d0afe15c8c3a857b0adc62442bb85760ae415a8c3c85770adc62542b99866000c61a42b7988209bc62142b5851a0a94617428d85260a3460f4293853a0a4c607429d85520a7460042a985520ad47d38fa517b50ad60058be885530a045fb42a5851a0a5c60e428d85260a346064293853a0a4c5ff429d853a0a947d28fa317b10a960058be6853b0a045fa4297851a0a44605428d85260a345fe429385260a5c7d18fa117ad0a5e0058be485270a045f94291851a2fec14882931f3e3e745e9429380162f82148c28117dd0a3614682911f423e7c5ea429180162f8a146cbf105032bec5f6400b95ee2f7a004c00916fe002a13ec00916fa002a13dc00916f6002a13cc00916f2002a13bc00916de002a003c00916c2002a002c0051646001a13ac0051642001a139c005163e001a001c005163a001a000c0011636000a138c0011632000a137c001162e000a136c001162a000a135cafd15f22c3a134cafb15ee2c32132caf915fa2c2a12fcaf715f62c2212ecaed0015096e573800a84ab2b54005424995a2002a120ca63001508fe4d4800a841b269c0054205909e001a101c84d000d07d6425800683df212400341ed908e001a0f5c845000d07a6421800683bb210400341d3907e001a0e7c83d000d070e40c8002836b205c00141a9902a000a0d2c8130005068e40880028343203c001419f900e002a0cec8050015066e349800683331a4400341958d1e001a0c9c68d000d063e345800683171a2400341898d0e001a0bfc685000d05ee341800682d31a0400341678caa000a0b2c6530005058e327800282c3169c003415f8b4a001a0aec5a3000d05562d0800682a3167c003414d8b3a001a0a5c59b000d05262cc8006828b165c00341358b2a001a098c561000504be2af8002825b1574001412b8ab6000a094c5590005049e2aa8006824b154c00341238aa2001a090c54f000d047e2a680068233152c00341178a92001a088c547000d04362a280068217150c00341098a3e000a082c51d0005040628d800281ff146400140fb8a2a000a07cc513000503de288800281eb001c287800481df001c286800481db001c285800481d7001c284800481cb001c283800481c7001c282800481c3000c2818000816b000c28080008167000c27f80008163000c27e8000815f000c27d8000815b000c27c800081570024279800a81530024278800a814f0024277800a814b13a400440a389ca002204fc4cf0011026e15e8004812b0ae40024091856e0012044c27d000101fe13c800080f709d4000407784e6000203ac271000101ce136800880e309ac004406f84d20022036c169000901ae0b1800480d3057c002405782ba0012029c1290001013e05a8004809b02c4002404b815e0012024c0ad0009011605580048083029c002402f814a0012016c077000100ae03a8000805301c4000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2da421b46f5922a244458946f3914a22a41f1c3e3160d17ee0bb82270435174657f8591085d1486233816f08810c86295888484a309443ff8afe862f08bc10a43118b221862184c485160d0b0633e8704857b05dc10a42a98cd61692152c119024a220a14ec54105270c84581428d84da148207bc8af11560992079ce590682396a005c2930de60a3414e82b719d60aa41888309001603dc15282bd199632ec6668c7d058203cc63f8cbd0ba23142079cc5718d603cc63f8cbd0bf63182079cc7918ce31dc6468c9f01e632ca184c309190e0c5c07c8c9a86230c5c07c8311193e32d40058ccc8de70a4468a42939a4e349437982931a2d1bce15b8ce706ce0dd41a3c2911a250ade1a386f3061e32d415b831119411bce664830f195e329c6638cbd168632ea187c2b7193a326c16082b9852e320a15bc2970612322214bc30f0de61bd415b82b90de20a5a37ac2b518a91bce3238c648de330942a08c22800f375c0038dd88ddb384c0028e148dd738841708e228dd33b844ce8ede8dcb3cfc52a8f408dc33dac2508f688db73e2c13e8f8c862b3e4c0048f9486230c2464683150c8e0a94634430986221b6c15a83088db7191c63341d583aa2bfa365cd8b03fe3632323cc5f0b263182320ccbb197a191c320826a8d93021403c46c38a4e17ba35dc85512f614a444246b992f614cc42988848d6f20b447646af8a5a1b5a354c6730e151a4e0f481cf13c91a464c2898116250ec61d885730be51a3e2d585270a411a3645a856d0ac51a2e33f85930eee0752344c5a90b560992343c12704d51a164f58bbd13d91a0e382817b0e110c0e23083028913122458346818b8e19763fa861889432a942508b068cab2c1c4db8a8b02c627a2329c61d0c161946314826a8c9f2a844d68a908c9b11142278b108c97114c0b984388c932ccc0d8464583c204ec0d9463b894e07940d746398186031c12f463788020ffc12f4635888e114458846159606268c1924613912a227c1354611905e25c44568aa111c90b861708b028c1f23a45de88ea8c1718740a286188c13085410f8b5f0f91181624d83ed091911e64868479120518060ea81d900d217e60f182688bd7190c3228b128bd328c45168a2b145e09ac31e863f1625178e7918a331e4917861358569078e23aa2ecc9651736259a2d3c721162516960d68b2f0361168e21e8b6b0871168657f848103a9167e2b685ee8b3b1cbc3958b1288db231c236459b8e8e1d140d2c85304c900e6462885312bd00de3cb8791162500d63868033970e1c2a013c929124609aa012c035006e00cc01c8003004e00941368a51097a123c332899b03490c7e18f8b028b3335046aa45979b16079c6c645138c5618b428945958c02182c2fa457d907215ee4868b91120d15c61fb8461086d0696528897b09e6120c25e848f025a15c424181a5083a04d4135881d10a622122b8c65f04c904b62c6812d08391596095816304c911ce1f68472836b06944298964834b06940da88848ac32bfc3fd858b0e9a136a2afc5b5118e25922aec7110d2e1964369455b8aca11c22acc65f0cad155621b8b71087513fe23084fe85ff119c17f45539ea609e47aa45518faa1f9410a454f8cbe099223cc14b08f115361258212897b1f5425e454b84d620a44764549933610722a3ca8b176e2a422a2ce7d1d25150e77582771dd9146e7ba851a8a732db4245451f8f062bfa28ec3ed090d140e5818467063d14062e985d70a061402272c4e51efd146e2728f7c8a3328b45158b128a2f16bc2f8442b8d2e19e4215451595be2bba289cabb156a2c4a288c6df0dde1b5a287c7f51006084a286c5030c3d142e0f782031105142636f86ef0da1141e3ea85ad0be114160e781d31105140e5c386208a03174c2eb861e89ff0f9421b418b8da2062c367448382aa120a27ec195031e1b32241c48304d513ee58184610641136e26d8afe89f316a42b144f78cca09aa27acb0308ce0c82279c97b099a12f42514483890607d444144f18e76195a277c49f0911135656484d489db16ec57289628907055424144e98e261c5c58944299e4610a479244e7924a2c4a272cf7904f63dea271c853118a207440d44e18cfa28720b4c16902f61b3226ec7510e9e099226dcac109ab19f43bc44c79182131a269caff117210bc56184330efe05fc13544d18c322e5430d44cf8e9a1d2c13244cd8faa16b42f744cb8b6a17ba263c8bf04c9130e57f8783176a1dea25ec7e5042912ee0ae818f04d512963828ba90e0d128e2f78b950bd90abe41d82ae892b057c135448f8d9e2ea4366447388e62c1a241c1ed04d511e6102826a88ef1f5422b4475905e2a844f34473893a122a238c8c70e9a16d42b1446d918a0992235cb0306462d9c18f432386462c0a22ec27b09a911661e9831e88af25ec2dd85ee859b0b34163825e87870b5c1e144358a621c5436b443392060774484442f95fe2b0c3bc442b84e21d0432e8656884b1c9c39583c6884708a410c441f9072240a20ec90b177e242220dcabf114a240a1dfc697077d106656c8a9f14ae2baa20acb07151e2f2c5454411937226ec1324407957e2c1a201c3f707c712e424243e19326266458943df897a2b3c57f43c792260f1a1eec35506ae097a1edcab9106e28dc50f43c9871e23a41e3c91704d50f0e168825e877f) (ReplayFast.packedGroup 6 0x25c4472427d92f209f43f0841886f33bec76b8378900b3ac47614803860e3a823ffce871d351cb672f8e74800f001c72446f19c6a3922375ce351c9d0dde1bb86ea8ddb36446d246e59b2236aa370cd651af51b6e6b28d8086d30da46aa4291852234ca2adcd1b1a6513c61488d2c86b7346c6964307860e2034744430785d6202c73b42eb85d61cb473042eb800e1bb4725400785d60c1c1ad80071bf50bae1758e36860f136418388091b79136626b88071b4d135e26288051b25131623788031af911be23787ff1acd11be1b486f11aad0da61a483691a850d2614883491a5d0b0e137801307160b0a148c31d05223472018c00f001a09b402e82cd00610f5e4d183d686cf1a8c4d882710cf21984278426784de16042ad414784ce051a151c46f0545056e262815a8143131405042b389b20aca14fc4d7053d050e26b8142852f0a5c1b342bf852e32ac15f86e519850c7614b831d0db632b22a9c5530dc1203e40786e09027154c409485d901e204a42dcf1f1e6121667908f2e90af3c7c79748519e023c42427cf011e1d2136767837c90973aa475f48499d4e3afa423cea91d7921167538ebc908739f474a48419caa39aa41fce571cd920f61b98e4085d336c4174481d9b660ba240dcd891b3920666c48d9e902f35746b8400b8016353a1bac00b1a990d9e655831c852f0d9c14b8c8486cf320464c43159f020c521a3cf811f0d03060608d36860b030469a400b8182002c69c42b7860a347a060c817068e0dd41b380c1056e33a240bc3051a4520561828d20862b3e1418a44e59eee1392370cf670dc1204e7b286e08edb3d8c3b648119ec21db22a9cf3d0aa5203e79d85528d873ce436146e99e6e1b0a323cf350c8d0df676e837c86f73b6c1bd45439db2150c3748ee48a87150c778480d9ce6202e72e872d9c8e1bb61758e3286e738041b9436f9bfe0dba1afcdfd06bd1bae6fc835a85d7001c37586ed1bee0bac70446ed8dda385a375c6eb1c490ba66e282e8868737041a1430d9b7e0c321bbcdbb060d001e4048377000e36e43968dcc800f001c6ed48099b46201e6c788059af2200e6b187ff9aa61bc669f83699a560d261488d18863b330415f42918dca0a441b4834919c232fc18e429185223432372cca90db7320464a42b5982a0ad21bfcc1305690c561bf83150db63e4218ac3151f310dfe1bf86e50db63e3a372c3151f2d154e2a98f510dca3d1a2a9c5531eb51b0e3618f4f0dca3d12361c5531eb1191e3238f4d0dca3d0a323c5531ead0df61be86e91dd10df62a18ef486f70dec3748ee686f7150c779437986f21ba477143798a863bba1b9c37306f20bac70843798dda387a1b9c6eb1c590dbe1b7837305d6383a1b9c6ed1c390dbe3758e2a86bf0d7c1b782eb1c190dbe3768e1a86bf1bac714435b86b60d7c1758e0a86bf1bb470c435b8dd6389a174c2e906b61cb46ea435b800e378a1a1c37d06861cb46e94343800e3782186c37b061a1cb46e8430d800e377a183c379060e1cb46e74307800e3772182c30506e60304672835e860b0a4468842bf857e0dbc1ad834319c50afe1488d0e856b0c3432382b5060e0afc18286f08c033d242348f4a8b4f245448885a7078d08b6114822d0d8502663008afe80f309bc04c80788ad305dc18b456384de15a42b146a98e221aa23f6c26f010201e2357c7150d5d02e613780b9013201e2347c05d16051a36137868c8c9309bc2d4868c8c8b078409d86490c89193e136868e8ab309c42ac45eb8c9e2c1a2f4ca2b145a17ac2f447cd8b66167a271c00109c513e613784f888e309bc23845158012145212cc24d04b10986128826085e3001417843bf84e20efa201c403160d0bbe2e6873d05dd1f062f88b8b0bed027610a8b53043100ae0158593013910ae4dd842a816f09cc05b448b89162c1a242c485160d1e063c08afe8efb1df457f477f8efe2bfa3bdc77b15fd1ee6000881a84f309e4533427b84f62b5a3d5c00510a1137e13e84de82b319fc0ac41578cfe2bec0ab47a78b26027213fc00104fd155e001855684ef09dc4d5413384e204ca34ac2750d291e8e13780788f3f09b401842c5800a0b1232bc2710cad075e0eb8afe83b3076457f41db83b62bfa3cdc27d15d50c961928b028f2f0c6c581479595162c1a3c9c00915dd1e3e5438b068f1b2a445834787951a2c1a3b4ca89160d121e2438b06868b09bc2b1430f8e2e292c36942b994a212844f340c1868a03046628cbb0c5e32f2140cc7d0b9631fa060c769061e329c140830f194e1da406082b9193232041868647056a0c1c15f86f1060a304c5938c148503324c64b82810571030663e80c118fd1e0e126821e804f3aac0138eac8ef30b6c16f825e8eef034c067825e8a0f14cc283477392ba2f044b147199a761c6469e477187e2097a275c00909d50bf638882fc8d070eec341871504d51dbe495893116251bc63788c26861f0c3c65746e18dc23dba3b6c6e11ed91da61878cb0856b0ad462946478c8e318a364c0d70d911d9e0d78b4903651d9641788ec8ec739641988e5a8d9309bc1a786c88ebf362c3c78d8c8eab3aac48c8eac807325ec01c895f10aa099239ac2e105ba257a396cdcb04a23722395cd991b36362c6c68d7f16ba35da380c77915fd11a62348b028dfb0f7424646fb953e2a6458946f9887a))) (q (q (ReplayFast.packedGroup 6 0x27fa407c601101d191e4c8884c86f32ca44c883788a87180432344d79322150a1bfc37f10290dde532837686bf29941af42b586fe0ad426b8daa86df29941b7483d94ca20f2182c37f06090ade1bf82b685230ad41bf829081830dfc0604307856a29941bf83071d35001e15a837f14ca001a262c37f056a1312175c2b506fe29941758e7489e30ad41bf84f089b30dfc15a84d8971b0ad41bf84d71b490da61bf82b506d10d261bf82b506910c761bf82b5063903e61bf82b501f111be1bf82b508de360240bc00b102d200e1bf8a65056a200a42ec60110b9154e30085529027180440946c38c021b0a374c6010dd121465948850909f2ca4427437b93220dea1bec9911da20df25c5cb291df92e265948efe96ff16cc2db826482a7054c0994b7d88960b4c10a843901ae03643b84b7b830a061c12f4b798b2e36625bac0eb0a7a194a5b5c6af0a5a1c545b54b718e8a1d1c3f8867d0fc20994496810105812dbe4738bb911d122ce45988b504c92bbe5508aee96db1b5c5b5cb9f0da12c5e2338183086d0b564ba8b1683b309443fd81d8859f0b3c16a825e96d32c1c3a48ac30f1d2d9e5618b638b12241a04ec22901392d8657f8ac10cfa1e025afccbd0c5e32ea5adc66b0cd206ca5aac9ad111627b25a9c181169f092c10d4b4d905a09aa5a5c7df0d9d290e7918a431e492d2612680bd04312d1e15a837f06921c642cc4b4392ea16e44af4b4188a605dc59fc43916ea10ea196c32b065a2c42047c08d011e2392349c6d30e2a1a4c1354b3b9c8a2c0c7338e69166f1d8c7268b319c5e38e2597ce631cca1d8c71786f0965b12742d24b278ef62ebc3804375819608a404e400b86fe0dd45968d29032e2c9c0054b2d860a002a0cbc1971a2d2ca677b89b31df10dfe66e866b19bd0ad615a853506fd264676a89911da52c9e15b80c08b1717042c58344964b05dc58fc461088124062e2853f120129160ba8b1e80ab0154012879e94872914521826a83d307a45124b2387560e7a419c5c10b8a0992349c1cf0d2611e44f241ed92e220ca0e7c1ed039e2432590c1f503a6243258fc03b0f3d2c7630f810d0c312c6e314852f13522e242f84b198c5618b45894b178aee239258acb8b11d92c3e0fa81eb11cd2c3631385850c3d2c2e2c584f896131f7c29984a2960b0604129821296032944334848e95fb0a2c57c4afb910e07ac4424af9855609fa57ac03f0f3d2bce2c884d08c671c44339870683d307a450e46318c6618c4589444d82ee113421c4af18e2219c43874aef935a1e52576cabf159d2bae19b826895d312e42464ae78e22198c17c8b850dad2b862218b10942f092c50b4ad78e2209aa56ac7130e112b4e561881f8b22240a214cf2b1e5a10a47898f16857f207c3dc42979b161e646c640f9852e03e415f4ad19c723932394cd3b0e5234f20cbcd3b032e34f22d3c5a704ee2c4a567c3c70af6107441b858704d52af63398a2503321c3255bc9170b0e2422559cf071e2d2a963ce826a953f20dc1354a99868e0c52088c2c10cfa0442548cd611ad12a3e57f86710e1a065428f4a8d95fe19c43c081950e192a2e09f81aa951312742464a879b161e746c64a8582c20544474417f8efe05fc3804a7f91da055447248339066048253dc2ad1205296637a890c911314c452c888894cf34ec38f8d3c94cb37cc4188df494c724340a5890294c320bc4f846598cb2195a525cac30b2217440bf877e822304443864a478cce28c44f24a3d8cae099251dcea31d7128de09381170e1d286e16e896c942f06041094a1188c210fa156c2ad04fd186e08c810b0c35280e1268212823f1b3c08f86d494033c6c79549ff90ba1ba42728811068e146c18a478b8f1609aa4fcc6970d3609924fbcd691afd22264438bb91111118e231896e892b16444848433092a187a4f0c57511dd273e297888712ce04945c485f48327279c0c989ee939b084c5a782188a4b149414649c995fe19c43c487808313066c0c487809377188c5c8861c935720bc090c885024222322a5c3c9078e15d42a549a98a5e18a42fa49a7878e09ac41488ea934b05dc4cec44d0b45265631385870c3d264e583898f893e121a4c6c44d0a41260e4178ab111c926062998a51110925fe2c6834492fb261c29989778aee1f7c2f7496f830210da4b6c18108ce10da4b5caff0cfa16445648700927b1f5449e4967824a04842f848d1911623421d8c66914aa27b2064c3af0c4e0ec2062c0c50192097a4aec1d7169607624adc6750f0125163e7893d8d321f2249bc469087524d64d986a692672a842508488926316143138624925f14a4146492d8d4a1a8c13246a78d4e10e2495c17304bd24a62f4888b0a5a1f02493cb130a3229244f549238fd21fe428c491f8c161874092888a9237092c10f490b8d421a7c13249018a560a3247cc56f1562238a478c69f0ab1238e417841891b315cc31385f291ab171c4ba85730c4e1f542f948d193de27b4415866704d507be4f681ef13cd230e4d789b104c922a641287b8911728bc518826a90f70b4c064880890ef10e45aa843e8ee30fbc3b8486b850e09fa0b6c03b019205b43cf4865960e127c2444863851609fa406c49b0919202e43d887f13cd202601e81830f3d0b962df834485c70b8c172825e900f26d44db82648fc306a40e18a1c8833) (ReplayFast.packedGroup 6 0x2ee2663c96d16052fe65728bf8998b07940ef8b10997b02f465e4cc3802e00442d78b8e99830ed465d8a92997f19fc0ed4b2b96060c945958292997b09342114cbb8e821d0c1324cb984a2086265bce590c26396a65ac6630f121c4434a4cb384a21fc42114cb183c6021c61848d998e22e0446c4a659b6e1f946da40c194ca03045ac8d30818303046a44b599a7634f45ac8d288b6f16dc4974caf900e28f2656c669105e32ae4f28ca9979a279a652ca311116328e2b983c89943089c06a81770f05327e234843680e706ac03981ac993b04c40b2826499370cdc5814c9987f6054a64bc08d046e06aa64ac46908c22892648caff158616440bf4c8f8b222c72646c39f07660e945884c8b90aa1492644cb070716263a508c3f71421321e4f48bbb13d911ce2398b068b7f16fc2e1826497872c0c03083d30f2d02de2b683448097240c5e18904808b09a42fc808b005f0114025802f016d32161f981329907032c1178214917f22fc20f4c81845218e410a44e7923a139a63fc7110cca1b5263ec08d035531ee416881498f30f1c135883712190eb61d68b1098ef08a4065821498eb20944c04c738ff60b02638c5730c4e17d25a6caa111162d545eb8665169931be1fc83fb14bd311e0d88b33966606ca61ec08b04d130e606a8b0481bf028406f4b5d895a137a40dc215167a086a40cc81b1032362c6c68d831aee2d746ba4c2792e222b44b44b898be205342f74aab8452087a124c9e7049227aa491cae50429227672c8e5b1139247e09281170c412146491891e909f14645898aab13d10df61be885086bf0df4427430d861a0d7a182c3051a9129960608d4a90a32e2442844d797123c321b9c4d71d623b221b7c36f14ca0dcc7214bd186de38fa5c5c36f1c79135e26b8b8a86f73b341bd4a5f81ae30f2235c46b17a10c6e5818a251442297c41d831a9793039461c4b8f87ba309a5bac2290196060448d4b15914215bc5c74afd85b20d2c57e4aa7915a2f224dcc8a5154d138e4dc883709c527fe22989fe92031a6c4804b0f81ca2dd2577caef160d292e5258afe8763112c1d842e58e7a15bc172480985ae2022161c00d05850ff616d8c46858f0ff4163464f8a7e193a4dac8bb171d231646289b4948b031c52241f583d607d458a8b0e95ef1a743df8212853720c414d429990622bdc14c455b86fe156a636c56d08e3163c2384c6b92ea16bc4b14b27964e2bfa634cabf0f19319e2998a51091d3196561878698c70fe41fd825e98c303343d14c5f960e18dc2434bc995ca2f2262ec64d0875316e13d8b1898b318dc13f4c5795422c1a62ac8070f29314e2dd8c518fe21d2449e4c4f960e229455f8aee989b2afc20a45bd92ca17642de821698970f0c624c44b0871311e1fc8af8988b3b2c1bd4c43872209940d4890c9883229c2c6841c987f08ac1108b10987b036412f4c3b914a2c1a61cc88b0cce27a261bca2f106e288261ac1e904d513e62b684f89867048c086870e97cb09444e6466d8cda1962553caa717c930c611481ae97cb1ce45f243f583a609aa1f9c3f307ea097a617c3d3073d0e164ba8384985b0334068825e985720bc4c046478c8e213a614c33b100a2c42613c8bd133625d44b1402f805e01040d74c259d6a308e5c58ec709ad28fe51f8f2492bb25c439a404f906e287a026c95d15fd012e025804f035d0116022804d035d0266010801915fe093404c4c218be62e042fa4ad78e2a2b5a60fc7470e8a099260ec19904d5306e556879a900b39644028e5a8677396c72c833b16050cfe19d833f1621201619f8b0286f320141bc485f9cb6217a60cc86f1c5d2e765ce81a590aa069260bc97512d1305657f85890f3a1dfc5d1877c982716f463f80f9194e2d7c05e8c93063930462da856b0e6e2ffa607c17102ea097a606c5330fca1b3a024c1ab009206c2605caff1aea1d7c604cd7f1b292d2e2998b4a8bf307842fc4c07869a127c2464c058cca279a601c7110ce21c320bfcaff163a05fc24a44d589aa2bfa217caff0b1e1d342174c01916e22ec1324bff9176163c1a242c786a20a1c1638af897fb2a8c5aa4bfb830e003416b803d17d92fe62e38bf295c31124570472b9b361cac6ba8d7e97ef086c59c821297eb26b44458a2497e722e44cd877297e31f7c5f54bef957e17aa5f6c25f0c721e7a543c69b0a4e0a3214bc297150e09aa5f5c97b0a6617c2327c69b0c9d2fa65c48f0a8fa71f4c526879a97cf023430845cf8ae609aa2e6c5cf0b9a099220cc08d0af210625f2cac315252f8e2348461157e289a5f0c56d104e09925efc2cb16052f7652d8a2497b71fcc3804bd980c2140a5d2ca27174a28825ebcaa1135a2f025eac57911d12f4e001826897a30c7c1918469107628725e4c73f154e2a4a5e0c9e9173e27ba5dcc74915822a4a5dbc38106492ebe41c87b8936b26d44544b3595fe076c59a81d6975b04dc5d4c23703552e762dd897b12bd22a642988a8847b08f40d54b9984ca104441c88530f7111de2998476972f26b455f8a92911b223409081f504d52e3e2e0897e95ab1fbc56a46518c4e1942594c61d171e188208ec1ab00d606ba08dc11b023a2c424ffc66914aa1b3a4c8c7f512891476583849b0a3921965838991080221924c8cb07093e122a432c38b10c9213624e8ae8902b2c5447346018c02)) (q (ReplayFast.packedGroup 6 0x2c0c663807f0112012407280ed00ce10fc67484690d510126581808919a60d4445e804900fe015c5818089087e11ec508846919bd019e22a844b1699015e22584550092015c55f8b0308f622f41a8807b00fe019c38a8b4d04e60e04035846908c2337a035c615159d019e02480090a82331c1dd87fb01322bfc6638049001215041dd825100d6015c55f8b0308f6005c00888bd00ea01ec00a8cbd19620e044cd8acf0006018c134806702b602843d385a10cfe05643858a15082e243448c82c480d70124581847b117a0d4403f8089000201ac21f8a1108d2337a035c42b133601ac55f8669117a2adc664406b84ca32ec58a4057957e0024663848108f622f4000804900ae266c00f801b04ea1504008801500d633cc38a87fb077501ae57f8cbd03c2018c56780670e2a02841dd87a703b1015e4d68aa104ea2afc6618aa7177202bc57f81e10b4a015c4dc406984ca32ec660856f1272252c30788f3068901260048541160601fc044869d0d3610dc4cd8cda80132c0c663848108f6005c00883dd117a0d4403d807f011200040248009135a01a434c869d0d3610dc2b88c9f00d61bbc4cd8cda80d72fdc128899b19c21292034c14f00d62c0c669827500da01a42d2866903ae26b455f8b0308c2076c4cd8cf119e5075e21f84550896266c291406d957e01ac5818cd304ea0c4c03681d705ea076c19189ad19e10c8e4cd8cf285eb10fc14982f4862726b455085a50cd217146688ad908aa112c1d88523145a28ac1f087db0e261b520a7caff03c22bfc4d68abf00d62c0c13a85a5085626e433f814f186e266c4d68aa1083500264cd8351002e00441ee8b03117a01fc044800100121a7434b869b086e09944d68cd6801302245818351002e00441ee8975117a13b4669804904ea331c240847b00f601fc000832301122c0c1a88975117a334c0248275090211ec03d807f0abe0c4c21f8455089e2a8463d85cf154214b438a8b6b0da61f943ef87e30fba19ac08e81b10af2078403681f100d207dc30788e515fe2afc4d6867d084e0cb4488891513aa002427d455f96060d444ba88bd009209d403d807f0526192455f855f154214f45d1432386461e5c1988469157e2a845d1852d0e2a2f7430d85b504ca19e4385870d021a094432f8c910ba61b5a30dc7150a5a25d44b189771502186c33f86790cfa099457f8ce50d19186e385810d19cd106e55f8ab7159e2b5c29e8ccf07761c2c1d881d913ea164c20d41db88d22a844d68bb9133610b46718cb883af1184213406b95422c0c66982750cd601ac02b8abf19a2115422581d71336148a0ebc1db166a075c128859313362adc666861b159d148e33e89ad0d0a2afc5508cf301c61c54349810b0a461c2c26789f5195e163c20d4cd1935a2afc21f8a1108d2334421f8469142226b455f8aa1085617144dc8cf119e6335449c8cf499a333444d68abf19e230c41e385790c1e25c2668c1db1372094433c870d13362adc6684cf58aea0f22679c3c718f2162420e4cf18cfa10fc23480e302222e1c66749b983b62cd40eb82510b26266c4198cf08b8b2afc66089b903b62cd40eb82510b26266c2e28cf1963a2b3a677c1e1036133b60d881ad0fca15e42f74ceb9542328c5a64ce98d3a168a673cc210be215e43f2811c99cb07842c981d697bb1c5429680eb04ea14ec328855689f72f74589404980fe01ec581804907020a4c27d83230c92157c4d18469117a0d44550853d12ea2afc5d180ed0ce62fd2670cabf19c61bbc5128a310a7a3382671cbf704a22afc55e853d19c32afc5674c91984217b42e58c908abf2afc4d18469198e005c00883dd117a0d440008cdb0d3a25d43548aa117461c54385867904ca157c2b6886711c9337e4b88abf154226b45288611105e15e44768917078e334429886d30da219a4335823c99b711a4663801700220f7445e835100fe02240008439135a114c5508cc319721a5c1328cd717ee0944252867d15fe09344198cd98b1a186266bc9750b6a0e142b68a8115b22b7c1a2860f184223d42f48be2997325d465c4cc395ca13745cb46499346005c00883dd117a192265cc6a915422afc63d84ed1746038c5b586830fca094410d4c918fca08625d1c3c90ae631e230bc6a918f6173c071861716d5173e2e783c88c9325c442a85c512c9185e34187e5197101260248a811985012603f801700220f741a888bd08f6331c04c85af01122c0c6698649135a1a6c550827319be29dc56c8adf19ae33644ba852718f62b5c5b687e50092338433581e305762bfc648896b14aa2e8c30b8cdb199d33861398049035e19ac2bc85ef071e183c3ee8ad70dea292415d4cdf954222f45cb4cdd8a7e31ca66dc10112c931ee4898c7a99b332c40438229186207f464880bd043209445b04c9195fe266c3fd8c9099af1a6c13984810cd2332421f8a1108d2334466a853b0776333c1288ba30cfe076c02085a099ab2fd44458673153e289a668c71515ae222c41b8a2699931a6c22a844b17fa1c5429186d28c93000466a8cd10c92099434b8cc899ab2a046614cd388a605dc2d14cd18cf20994324c58d0c91333e21f8a1108d207a456b870a999b115422586930e221b4a665c0af01661a5c32f8677195d332613289b70ab102665728cc2812f025c04c4cc780fe02246634bb995ca) (ReplayFast.packedGroup 6 0xafa693c67d1929349633b86568d070bf4135853d0d05348e41b857a848b0914110821a9a4319443e04b63922e2d8a05bc747016d05ee5188665137205ec15d4d1f81aa280a68ec7150a5a1b4268dc3df18f134466948d10823304642f94d198e92089c10a40b78b1e02da688c4f11a2134561e385730c1d344e09582649533090c10f49838aee260a2a9c5530eda2a62050c8a50141344638c8598965f39145818e3b1c9a2cba4d0c9a10f25343e4ca826a9a1b15b45854d0b905e2392684c133036e06c2392c82d199d1c7e63d85ce84c71f940d842618e3e1c94135415b9b1607e46c6415784c2055c0ad826297231944587853d0c472e443114d078a760992682c99b12d1263e09b813280a32c1c1a6898e804b009402842238446090c10d45298b7214a42f742d5904e0b52674c11104d52a66272851b1531037e7898f1701bd2046408851a99cf25d44508c6b8b5e2d1e4cd896494cb22844cd8c6a850335441408b468c0333a4300472d99ce1cb215ac2811aa20ad2421cce710851516673854485230a04148430799ce0a046a88a65060d001e1408d51000d13161408d51098913c614084f089b30a046a884d8971b0a046a88b8c86d30a046a8836886930a041a440f9850203e22cccd510b3111be6a8828108dd205e6a88816801735440058d5d1ae5200e6738d510502299440144e599d2139228dcce90a35340e6738e789a0335446ad4cff9aa2356267ecce71cf5260e4c3898280a301443cf478b8ce628c44dc403f807e0f72069c7890f1500fe01f80d300610bae6a88ce7050239141754cfb8b2e35d267cc82f02c6099407b812b11c5058e0b1816713cd33de6cb8d610dc11b96372830c99eb04e42764cf18942103441789ee967720bc59d4ceb827e13b2674cf7115963dca673ce6f117a39c2672cd850e552f665ec8b0299c717cc5c185f683f307f40fc826891d322844ba88e896f32bfc6bb8d8316f133864d98ce899bf2c1c1a6851c96e72c1c5b9848499b717e43b3470f9e2e3ad43874cd792a22504476494f929e24fc4764cd597d23c6a668c0ef01d6222c41b8ba4999f28bc4f7492b849a30b410c4043877a010a0bcc179125533063228cc0999b1bb41bb4cc992ca03ec2f7404380860c2a663c77116f610e2660c5f904d2022c0d94203945e2f020e9c1d304062e9265ecd610b2e35a460449cd849a03544e64205849a05dc11780bd043d07760ee8205174932e62828ba4920f20dc5d282050af524164838bc7120932c6529843a8f73099460087b899472c0c23382cb0f2d3246581846705ba1e5a60ec2e112da2c0a5f0c281194e2d7c1a4431d85020c7217acd6b1afe0bd25eecb8b1ca10e26529838897ab15e40d54b7396e6122239dc73b0e7a09925c2c779087507ce1c081f306590c765af831c96870fb44d24b3b92e223b259cc26f04c9240642a8900966b251c4aa861895d7112c1f6843e954f05dc548c45308752a3e40a8be10c1d2a3612887b70425275626784dd0c2e2bfa4dcca23177e28924c8c1510c1d25de0be818307b925ae0bc817307b924be3328684903b2bfc3fd896a8fb7089c15e43ad87460eb23d3c5b9125d1e461868d951b511cc63c886948e1f308c783421d844e0872349c6930f1d0c36532830c86ef29941bb434394ca0d0a377ca6510390ba653282e8800f299400342eb94ca0baa349cbb10f191a3654a8b188c9316bc30dc97b12d1185e12582128ba708a440d4497892e137a2cdc8550b35066e64381ef033609aa2e2c961179625922dbc9870a6617ba2d0c2dd08ce15522afce531675148e5838ae511721e3a27dcd990e561d7c54844ed895e06aa240c4a1154606aa22ac53f0b6d109e1ef84b9143d106e564858f0095105e529844b0d090ed6229817708710ec65a98b39142d0c8e57f8a8f17262a32189cd3b0e6234f217ac5971b29076e529844b13c9047e08f8c1d0da9076624c84de83af2b5c15d419d943a2f3450f4159922e04d4484414f933601b207ec7fb0cfa1e1206fc5e31e4d037672c8e5b01e62baa050caa1172d02665088b510ae1022603486d280ff1c3c386854108d21e5a036c83304ca21544b2404984a210ba020c6d7170a1b52004c00106a222f4004804100921842035c7e50bdd019e07580ef134d01262b689f912e22a8463d8a51105e026415d86bb0a9d01061a8847b00fe022430885790aee05dc2268227087206ac529866b135a11d2015c7cb0fae2c4a004c0090a822c0c03f808919a600ac34e869b086e266c66d402b86a222f4663804912ea2a8463d809900ce00242a0847b00fe0224015846914ba296c21f845508962a841dd82bb0cca19ac6758b6b0fca06743f181ab0dea2f52015cabf06a222f45508c7b12ea1504663848100021aa403683bb0e16094433f86790cfa16844dc804106a22a8400b801107ba25d42a08cc7117a000400a83bb04a216840158aa115ca330c3ea806b168500ae30b85cb01fa037406f802a81331c44036c71519462b5a035c0fb16d901a6389871707c1019e1a888bd011212041da89750aee23a448b838f00121504581807f000201a4508857108aa114c34e806680d32afc4d68cd30fbe2b5c334842b00d61a7434d843700d2336a035c9ad157e0aec5b58a5507123352033cad70cd20aea02bcae50e7e2642024c0090a82)))) (q (q (q (ReplayFast.packedGroup 6 0xc42680c8ad1a022bfc1258df900ee10041f6883117ae37dc6f9c1811be538062088bae9b2b02f46ca43278122026c1934dff94aa10fa32cc66f0cb137f6048809b165537ee34e843682fb119c58b817d086d37e657288ad0b8e25744b64df78b761f5446a88351115047e07680f50cca047c4f2417d82fa097a43dc05f10f536560c0825315551cbe1f6843e8d231cbc2ce8123024e1bd43484ba79b2a0d0a511ca27174e288a6fac52f0c5217c26f5c31d1bd537ce31c8aaa9be326c433d8a249bdf1f942f84ded9cce210a3afcccd0ebe07ca6f5c55b1a8937a641788849bcf2d0c581488f905e223a6f2c3ed1339378e1f68c4a83132bfc33e81110e021e040a4818884e703741398cb69b6736cc75c4de1893a121a1e1c3c30769356e2c8890883d307a42e74ccb960639143b18d5a958f0f1c39186f48ffb1d243ca479393322b1c3fe879285b30b6466541e9905220520c4ca2503d2062413544ab85a60ed21d9c4ab07652ee62088bb89bbf24b4088471d95fe1fc4399871c9bbb10041ff8ddc9ac71b946b182b49bbb297c3ed4ddb94fe223447647af925a1ebc3e64c73820204246394b9181ca2e426ecceb506f502fe05f8c2e8e0b1fd43824dd797a239426b2c15f0a191e266b28cb68e3b2bfc33887890e39278648b89e0932326443bd4dd582ee31da160c7f10d4a14fc1604a3d925a28f20abc07102ad2e4e5c9851e9153230c45482649ba72afc1ef84ee9ba3214c26e4dcf8ce21e026e6c88b118628926bcc5731af134065508d009b9719f4088870d0e3609aa6e4ca5308a61aea6e3c573122e23ba6e2cb8904d5370e11381aa865b39145818e3b065a393471787630b01370613288c30cc2279a59ec1770fb62cf46c04dbf961e359a6dec827175d1dae39980d30ed536ee32d86569b7320e449648ff91fe06726dbc4a11542121a1a3c2d301ae036431b83b4862b0d1c18a4db5906e06726d9cb4f1d4536c62b688e49b5f1e2c4cd89b91722265444549c99336361a38ec51f1726272238dc71b0e3a2c4a6d6c60f1b5712845ea4b7780a22ddc2774da996ee121a6d3c2c9185d369607c835a969f399c67843e387ba0f8a277c34d09dd05ae0b58b4e9ab3127c04681ae9a7f12c469f4d479c5e0cb222bc57908ad34064d68bb899fb35846b486db1ab11c3e7528eb88d231a4413b432d8dd6340c72286f083e735842628ccd19f60dda0f8c1f303e20cb22d9c0ed01c6173a05bc5b3016d162e3878f2682e305c42c542619a76098469e46678cce1a52384c53d0e11332e1aa8af8990b004c6424b0b816a02b45854bfb81c21d2c66546ef8022003c5fd436f8dde0dba174c2e906dd20f6377883c89cb0ba441e434789ca0d1a421ccfd108533fe67e8e9099e333f47474305860a3402060c0c11a010d0e6d783429987351c67f4c9d9172330a24dc49b160d2f264d985a295fb294c678406781ea019a22ac6a508a9015e2e38056887b26cc21e456f81da2f2205dc8af0add00f605d803c8f4f21543d3466d8d2e19b21f4c3e915f9302e3a289b10cf623c20a0c66b02810bd617a8c0a820b041464e4da395fe1d1c2c787f109a9367e29e861c8a4b14ec2924d9d810202e25edcaff0b222f6a6cdc49d090d366675c8e971d45364e153827e80f3021403c4093819e01f6049807c9317262c60d4b8d9372289c565868a86ef2e341bb4d33958a34ca57acd950dc90bd657a82f49b233a5c74f4d67878e222c6b3826a9b1f19ac0d54b9181d62e42186c0050bf10ad615a830c8937126c1c5848687e712741f984869b13089c10d4d878b222b24586861f163a222c4dc8a270cea20dc32846458c8a127c0224d838b6a16e41324d81844e086a6bec1e7035d188e32886230ca52a2e24e8a8a9af73c4c78185e30c0135e648b88ea9ae7166436d4d3781da34da47fc58911fe31e2382c53f0e09154e37485430aa535c62c6850c9acf20dc41687aa964f2bfc56485910ff619f45934d039cca340a57acd631b290b3e1678af48e0f194434485f4821b048c08687069acb09d406e4d638ebe35da376c6ed06ed303e60782149abf2c3c1354d5d89ae3c6a376c8990dd928d651a8b18823304642f743178c720c5a6adce4d0b010876126821c9ab3302c2cb8d949aaf09d41344d559b5a0d0a6a2cd4519fd162e09b81528adf15bc2c545819cc6340a2b1c5810ac51cde17b888a8b171cdc2c542c586520b12686c7471a192d1633a8a310cce1e2434a49dd835a2d140d749db8b3235aa44ec9dd13b6239244cc5990dc11db672c8e5b113a2264589451b8eda146a6a9ce3b1c9935463708ccc9a9f398c6818e8a866f396419b8e5a965f2cbc6814d0b9542342a500c111140133de4458a22981735ac6ba8c0b1afe33da6a6ce9f184930d66d4830c80fb01f43d140638a82018a55ec3f31511136626c837694032af461a460190ae2fa450086009a9720bc5508a7e90131c4433286d280b7016c05d88089a93161c20e403d807a00c21e2c23b078a07626a1c0bd04521e0a645c53b19151cb613282e58b1a0b92003c00705d61cb46a0c7631c5d0ece1d984de9a7f124c2454d398de21cb269bc0e3078e161c2a44d35960e0d3428e406f842601bc10a4d338fee1e4a697c5410f3d2c2e2678b0a9a5b04e40994d2b849a035410948358a5a18a43e042bf906a) (ReplayFast.packedGroup 6 0x2a744cd8952953b119c4b74a7b935e36f2124c8a112e220bc70185d9136209244284a3f84de163453d817c92a70b844b885d8929b062c36783c7138e205243dc7150da51b5e36b8ae5160d201e4178aa11bd22234295880718091b5e16e8add15c62e6c4ab894312a6286c4d983ed08021b5c4bb839b07ba2944136805f0f3e36f429a8de910f61f5408f87cd0a9e1a1236bca1b12a6250c5cd86d714a2254c50d89b307da253416e846705320f5a36bca5107da26cc3ea883511b2233a015c02b0dad026e48a809a93c3261c615498d95922d8a467c88b0e4a1a14499866507be23361e38d2304d523263ea85ad106a0e4429387c10c4e222c4658bc1119a232426648cb919e232c26649279562249a4c2caff183e2f6a4bfc59115fd1c9644589ed0e4a13da497c7d51a41249e5288cac805f17e40178268921f06fc0d848d394a2197c4db84748ff32c1c3a48c648fd3060422040598fd2016439647e980b22b9458344f5930a13d23a3c5c713361d1a04dc911078e14c404d4747834a309a396cb07114a2fba348c66513ca066436c459d830210da27acadb153a1e6a190c855064108d65888cc5046a06ba22cc8a113c10e4e65481da86c3266c2e3877285df09ec58942b392e222844cd85d88563294c21f41fb87221cb20fbc1fb03ee09a2150c3f71a7d0a6e79986e882df302c05b8264824714b43e0812316d9047e49485e90ae6308204dc59d0da102463bd877d17662bfa03aca3f1e450166680809b00b2024445885ad0faa20d408f807507da0b741ab817c823f23544ba849d07da20c4233899b19ce0b844c68555087e1a745298b6509160f7c299888303162c841354091893a0fb424340599a02026c177809105622bfc418897508b216b43ea883511aa0d8445880751336047c4d983f708fa294414f83c704d6359c2a48005112a164c14d804d054217e415980591c15047e22c84671bfe05f421b826f02de1a7408f84a109160f7c567829f0316149c461411f98f6047c2e742b1916234342d687d512ea20c44cd8591056226cc6fb8c0b1592152420f8bc104ca236c66442b1906225d422c896c81230bbc1b088b100ea026c2d687d5106a20c423382dd06ae25dc52882b108ce0bbc528835705ba0d84458807501220bbc4bb82dd0ae102461c989b30c6e0a6402f89a301210e4e16e817c85630ac44d983f708fa18dc02f82af13460242158c2dd02f90abe14f83c700be2bfc16e841d0b26161c026826b1ace07840f18005112a09a402a83930a050a7e3328a3113d502460488c91055e0a6c14f82b085df20c44ba82ef08b30b84165898085df026c2338d011bee16b43ea883511aa25d441888a113360bbc4d98bc112660f7c63c866513d629421ecc591078e20dc564890e864f06944c042ef906237fc1848e071b6e0f7c7028ba28547199432841f983f2169214ccac9181616443f9804b083e20ec2df8bc303db164458e8ac9156e0a620c1c531123e220a017c087005d026e418809b054626cc03b83f707da100406283d914a222844cd8d3703060c9c3f487f903da228469b899b07da29444b889b305ba171c233816d0a92245448882ef0cbe19940d283c704de14c431b888300be227c22c891e83db07b44458bc10d0a24cc3328d1a864f026c15183ed114234dc4cd8a5113660b742e38467064e2dd404d432795fe1644564804b10762f0c58e8299911624bc24a418385ba119c1a6839507ba0a6402f82a1064e0acc157879682db214c1f68a5113660b742c9858d0fda069448586370cbe060c02f816d13d61e7c4458535024f220c09386d287b30a8c1f683f70802026c03b80c513660b742e38831075e21ec31b83dd04de02043d18da7073e164c4d188a10a9234dc48a83d70fe6302c5648df90c3e2c7420f849511160994332867517821a1408089b9155a234c524896904ba2c621ebcb7515fd0bbe4938a4f124e2ab44f342a39436026a052c58d1205026e450869104a2171c418846705de0b2c27a89b300ee0fb469b899b12fe2b242c88e0f0a92012c41d8e091946026c19580a5022a0f5c58e83d911160a8c3a38bc092ff1a441258afe8e8f237414d44f585de1a4412885c713361d1c2c88e0f059613d23a3c69104962bfa177c97105de0b844cd85d885df1d1c23382ee8e8f25c44b682e11336176234fcbc5115e03dc0d283208d2322843a3424994a2380c437869f0cbe092434286cf0da6222c3e586908e8f383403b84011be50bbe4cd8d3707da26cc2e3883112e21dcc56e8ae310a209bc620858d05de18dc0c1843b0f6a38445e088db12fe1d1c57e8afe9c23294444587371bfb14c4312811711052bf64898a5110622f0457e89eb11ba0aa433285e103c2078c0018b1d1bfa09a23dac91115c62b743f487b50a3226d444bc8db178121464b885d910a61dcc5718a511c06242c32f8685049228ac44585311106049c44b802b0db101863b98add07da29444b889b30a82018402f863704de380c32f8685111614c4441889710a11cde5158a2d0e6d383e2a080610c312a460b78a909c1b171c4b682e112e2266c4b244f588ce10fc176859109ea20ec56489029c170abc27a4e0990760a4a703c37106c2121a702c66513c9380e4b881a512c90246048809b0c2930266b48c09186914862298520878b113c1e24df98fe6)) (q (ReplayFast.packedGroup 6 0x26c423e4c2b960625241708a1b10aa24be1018ad7125e294c5b2838916362dec3418001170e099433c870a925f080c56b872502de2c3c41a852d125e09443f285fb04361a745bd86d30002153a613c9570e59308e602839b1b6d00ce019868298370b845b24c0592ae036406b86370e592fbe3f1879a97b30fbc625416782ce344a5e2c7e50faa08625e1c2e70aad2ece335866103612d762288b5c97531f945a94ba38972301a32ec66516a91886328826b0b0e18822e1c53f0b86197248ecad70da5022e04581ac84ef247413b4b998faa1a645b54b698d3231fa3fccb0715ca22e43fc8bcf16d12e5e62c825e8173020c05c47fd960e2b043fe4b758cd22a8c4f643bf8cbe0efa5b2ca5308712d8e2508aa3090d2d2638c8d4496371a7421c4b178ef215c257ec229093e31f2575c49f0239053e05880ad015e053a54ec825175d292e2348aea947f24042158264943b25ec58d4739960e1ce4560841493cf2c0c23082ab0f2d262e18383790ea9201e4b88aa114a22cec6a5880692ef15e4046847692e73adc6114953851e0c2a4a6cb8915ad107e4cd841e86670ccc662493d8af2047247cc66b1b8508de11b8c7c91b722e45cc48d5935609aa467caa3119722e45cb47f78fce1fdc37a48c988d2118433c8a1c915f19e451e402f846e17e4017813b0b4913ee572848688df35a45bc8d8509f5075633f867d03a90bd618e837f1a6235146b5846f05ea0ad244fc69915cd225e2998a510db121461d580be8f6b1cf41a247a395fe1fcc525476b930e371a223c44708751da62628d6286ef35dc1bb402b8d3213a4015474785c228445814729915e23e237dc7a30af225d430746e5801a0e2c04287a28daf266c6ad4523960e2afc291461794be185a0d3c1a710350bbe37d82ee8dab08a45a446a19ac22bfc6bb8597060d1a7e6b08aff1aee165c6a8469192e6306a15ac31d06fe34c46a2835b0b3233f46b084c5056a33ec37245ed88a62c922cec3df0972158e57f8591030514865bd8d4280b314c45b6404d80b201342e388a112b9140e5288de889eb261c29985ec80b30164026872c88fb0694324441b8ada16da1ebc7f512790ece224823b07650f4609f8ba8879f2284682405980b20fb44b6439587a212dc2754095863e02543cb4203905a080a189c3cb073d0abe3288c2080b30164026872c85331514422417d949e262a02fc56d1841016645083130b760a643ea804d106a29944cd88d500b226cc20082af14a101660268a650faa017c02c84671bf637fc2908395169a01440be8b1707ba36dc184894d07be149c51f88c2855f05bc1e38acf083a0f7c2c3826b119e20b44bb82af07b90e560b783c7159e10741ef8abf0b0e0e5214cc96d13660c4c0268a651336302c23388c9053229421cac48b09421c9219cc65f1362279a0bec013002e05f20f8c329065e07c2189c313114201342e3899b12c625c2189c46714a2228450d89b313360a641eb4183963a12520bec40102f9017e0c1805f0faa261c528882f0a66220c2d689671712141c026898b067226cc392829f155224bc466889306250ce6233859c86272b1458c418380be261c3ea85330b5a294441787cd08ce228c465890b0d2224bc2858bc1136625ba0b6c5f90672331202fc05f009a0316450836080bf01344508a1b13660c4c6ca8a1b08020ffc06289b3114225c4528882f08ce266c14c816d12ee0e541ee847d00be1e7c15785030a6a227c441416d914201344b885c7133625a469b840107fe03144d98a51105e233c0b6818286272c1c55088d30ed21d443a341ed8cbe069208fc7d709e9013602686d715ca2c1c54e83ed059626cc20d405b8e520c4c135404d94a2119c2b18a9103da2e6c3ea804d0f8a048a026cae5160e2a741f681ed173626cc0b785631142016c57f811f08ce0f1c34f826b1ace22544cd841d18f2164c1ef8bd9009a06041e783d503ca077c62e469f92ea22842b98c21028a266c20e41ed80b62bfc5728b07153a10041ff81ec8ac71b5c450805b15fe2b945838a9d07da10041ff89b303da20bc5cd847713c215b42b9894710a1106e528882f053e25c44508b9b133634dc4288c410b1a1ed41e382a51bf909263e786690da905be3328a310d09047e23386d702de2a445728b07153a0fb44d9811e83db06040f6411f914234dc4cd8b9b15c62b744178a5104920a7c08f416f8dae2b945838a9d07da26cc450816e83db18e41258aaa82df2944417829f173634dc4cd8851023f31042c683c70f6a2c72030c0fb0d9d016e36b8ae5160e2a7460584011366228402d82e105961de44a98dbd14a209bc49c806104c9016e02d8a5080c320bc190405b95ba2b8c5cd8a9d13662b9458383ed1142119c0308a910836251c49f805b0c6e09bc08f8d9503d9047e5648c0b0faa047c342866519e614b409185ef0d42242c62181a3112d016e0f68ac9181609b402d816f016a068c0d487d518860a7c5b1811f18f22f0429688db0bdd07c60fb81f0883725d436b88a113361762159c5750ed505be136816e83db1fcc0f640618dae2b945838a9d159222841f68c0b13662e6c2338971105e0a7c15989470b3606946798563083614c4030883b1106227c14943378d3e376a196c8a11336380a079c581065a0cdc079815b19992b6e4508aa9122a2cea54ec6d71142) (ReplayFast.packedGroup 6 0x2bfc3cc895a8f1b25a44a785c904121f5452885330f1a16dc2bc849d027e06aa4b4cb0715ca22b42e48968972b327c386496992ea266c532803312d1253e108820f0412032c2aa846911422c0c02687f50d320bf444d89711a6e23345fc80c513360f1c3418acb161216f4414837b0942253a5c9c469037d2dde418829513dd054e09c815293cb29444f24a7987ee29e25b9c7cf16012d7634e843690a319a44284b5797561b3252ac8330f0306944b0468787822d720a4c78102921c0228fc2d30e5d0f7e28f83df0ef516860c085a0827f19ac09f848e8a172b2c55f8b7283330664441850b0d0d20361a6880c92fb337457f44f592fa1f7c2bb8b9509e9140e29585028e5f112c397439394aa0e4a5a8c5331601226e29e871507750e56127846507291c8e44d872304c52cbe3bc896c96132b2c2454aeb8ef210da20fc5911592107a566c59113361fcc2e3861e957722e447242338466137a10bc2510fe2085a53cc45314f12ad652985a2953b2b2c561837a953730042af4a7985962c7a0c4caff15920622538c08d15d529a620083dc94af25c46f4417f95fe133c561817e949b00dc34a465d8cba09aa4bfc251049625fc30c48e5957e08b45d8878e8ed30b743b448d1960e36a424448af841206ba447c9870a662944447485192161b3a425c227043d1f6656584728f37261c5568a4d0fb21e6a3c6c5ad12f90fee1fd84368ed30d34428472b8a6a17da34fc9750ada0aba2bfc5670afe0d12045c4af011505866cd8b06829705840a5877a8bff16bc4cd850c8403298c1004305860a34ec06082b71a2e2d5c69e44c195fe2b3426045fd8ed20ad22d9c0af115d07a64c381e886d30fdc5d142f586d20bd2079c0f3160502d605a8e008b331f545d4455f935e2a722a3c5ad07ad0a861508b0689df13bc583453996ee2c1a289ca5d1a6511f607785b287e7297c53243f1801e32121bdcb070a721212172c547160d02e61a980b885b32bfc5c98780823f295c08f417d8fc605f205bc8a7016d0a8e45382e4845b31a45834029805227720f5c88b04d620dc5d241bf886e2d4421f41a3894229d424340fb8cb6321a029c9ad15462342019c39b1282172c01980cb01b2035c6108053034606fc07d8b0310aa0fcc31b8a1b002e0004313894912a20b840f58957129225044a88831051623944758a7514d629c40ee86510cda26d423e41eb972e20ec55f89030b1a104410040fb837e035c06c81a30c6e014c4a080330b96032c610839b12a208b429985ef0fc607ac07d8610845b06fc06589410066172c61086290c4e222c06b80d90346014c00b839b05c22e5c41d822d135a2afc5d2422d81ae03640d1863700a6005c019839b12a2121c2508c8911c5080648189070b1a17fc2fe82a283d7121c4c984a111c506fe0d180530196250401985cb1842189c1cb82e101ae036431b8b0308c20b6415585711422026441883250d3a294c17685331106202430941a392ae1cb2097c44b087d03ee4d68831050e29442998883053e1944449851303a5014e02984a101ae00cc06c895101f60b8406c80d700a612845bd80cb128200cc2e58c210c4e18a44ab8951135a04bc31b8b65087210345a6412f957e1e3207dcb070c6e0144471406b8faa2da2029c0d716f60b840298c6f086e118458140538b96036406b80d50196324c4a0803316be297c621839b18be014c0df8a791a521c64609837f194e0a445a480c1001635bc40c84f10b3235ac6c2872b16f63ccc4ab894912a20e5c17080fb07e2331c2078477161214cc100806b043503ee06584cd01aa30843148627111626b438c8ca71a523d7417081a301f609440f58a69174a189c1bd85410c3204bc41b82a281f7324c5af84f10b3203ec26784dd1976368467e8d5506de08b2151c9f915ae0eea0f5c6290c4e222c4d6862d0f1a2f0455d8ab50a2613a452d8a4904f22d540f582a2899b293c54d8bee86f730ac5d2831b106e19cc328422d9aee3c0c7228b0319262d7c27885990b2e03ec26e8cbb1b42086c6c48d610d3e30d43f28d171c762cbc5e885ef000e157c7298cff1832217c746883f10063a944218ebb10960d7c1bd8d7a8347068c0d48bc114d22e9207dc0fb045a133410d4a798196250401985cb184218a431380d716f6309c06c839b18be29445a6426394b609e20dfc5cb073600cc06580d901ae297c62180531282308462f895712a22bfc5da89ad0f1a2a5454d86270c5219f45fa8a5b14ba2c62029cc5f16f6250461086270c520b8431b8a7514f22a0c246843716ca11a462589411842189c314894912a2308c58485331a5a17bc02981bf04c5312e57f867d17e9310e52f82710066255c4a48951136a11f2615cabf160d309e2d08b028d4326b463443df87be29e4242437b86f63adc74b86a0840308041058d0898472d544458abf0cca2f04602c1cf04d5207e564881e8d1b2a6c3464ae98cca0aea55ec6ab0d5a17ba549cb1d04d524be5bd8436871319ac09b848e806725444ab8c23180a032c06a80d701b225241cd85cb0ada15cc6138c2b184e032c2b9856d12a2255c6118c051606035406b80d907360b842e5892f093a2af422683df1436215442981a5082227e433c8a93099e159457f8ae9120e2b5c15d8389006524be2b9856d12920b844d68a1b125e2152615c3f31856))) (q (q (ReplayFast.packedGroup 6 0x26b441582f3199e19ac240421191161cdc6cf42098b26170a0b8c171045a082450d8b02841f0f1c6a4826a841308b40b88c1d12f6228463541718c3634a4182800b064635dc57f8241045a1e3410885c90412083c05e80d501a20334649831d06fe34c45a48d6f16f220641c48b070806186425c88bd091625d4250871f173205c458b8b02871315cc2de8b07063a34a41bf8d3116920c140058d6f103215cc1c48b030cd21f446698c668713127c64487d514a20e222dec6a306ce16f2351cb07093e32245818ab50faa0e222dec7d112f61a64334853308ee225c5c4856b15ae20ac19343898a6625dc1c481aa8ae73ccc45089750d4616f45cc8699078e1c7c30784a115622aa455685790ae62c240d5826b1ace31e433581d300d226fc15d46a392ea22843aa8e811d823d7c7818e2f130620bc41e8e45197a35e41a18cb71716210472885451cce33c442386471af6311475c8e971d451a2e2b681a48b7b334c581420f8b921fd45c8861b160e0c8c57f8241045a1a8c10786190972122c379868a841f172411682410c361fd45c886a30422083c1048837133625ec450874f00a20dec2de8acb10a60bc405289b100d91d3e41b8c7b078e1284584890c8d4709ac4cd89948c372b942e48bf9006622e44cd861a85e320dc0ee81d305e1109e4728b0687af263c09b890e812f025c57f43239606109c4ba80b71142090411682110fe2168c52986a3160608b410885a312ea02dc3c084a1177a25a41918699120a168c52981210e9e06944de89d31a490c8e2138ab1154208b4250848b160623f44ba87f104220f5c06688a10f02090410483c70c1e15e445781ab038e1a6433585a314a60c8c3bc87d5026e2e8a191c57112da10dc234832315fe19f426a8ac9022223fa351c71f120a26ac60e81a5105e14bc44186770d4628da482c453173123f645082410b921fcc2c8899b163a0f1c2a44427884e1e0440e488d88d2119c50f8837125a33a20aec5910fe60572213c4270b922b94628466f88c219ba3dbc2dd0ae11aee2c8899b086517764cd881e884f08b430c85dd06f62c1c54e824104222c0c41b8a2f01de19f45d28427143e327c4158ab512f60b8435d888d1186163c482466f85ba10da2eec2410cde08b43c082410422172410480bd01a22c0c1bd81c70fe2168c529867d153a25ec2ee86ff18220d9c0d280d319a6273a337c6511599034e13580d30b121e122eecb990faa14cc6e2415d959a266c0ae8a92884f28bc41b866f084d17562ee85d50c1d1e06581822d04221edc56487808f6f22843df87c3045a08442e4895d086e25b453d846919ba307a3c0c749160e0b8421b896d0ae211a45b8474f85c2069421b846908c237c237fcb071912127c09b81b08d9b19cc382466f88d21be2311c5330d99029645d80a48c332c1c25c837a87c70f8c58342838506364a1f9c66f1b750f5e5838ae50e5909063ea86650d321c4444b422d8f1a083c2e489b307e61d3c11683f707fe100452f8b9d0f022efc55c8ac507ae28c430c8a6519ce1eec56e8b3513762e3458c824102dd186611683f707ae28c44d983f30c321c0c1f946198dfe26e21ebc74f045a17244d983f307ee266c1eb89950c461862345c4a118f5188e5c887030dfe222c4dc43d78b921edc3dd83d68c330fcc11683f70f02083c5658ac5157217244d9874f173a266c4dd86190c461a2c47e8a2f1372288456e8a5b1631288611683ff0802297c1b048fb904209923c0c74f045a266c2e48a2507ee26cc3fa899513761864314858d11161e043e187c511f62f1c6dd8ba091f7194441b8ba48f0317244d9874f045a0fdc1ff840114be28943fa88fb0cf21e0247dc99b132a26ec314888b0c32288447d8360978f19bc5d0c7a7153709940d28a9a944b1fd41f986ff0b921d3c116899b132a26cc1fb8c37174226cc1f9822d07ee28c43818a2497432e441354b9d93362bfc3f98df90e06361a116cb0715ca08b24cbc82b04d523c63328896845b17243a789b3132e08b23a8c6510bfd1d3e4d980d501a2033431b8b0715ca22e43a785230ea22e72449cac9130913e61fc8c2c87e726cc1f987c309f219e447844f997422c1c20083ff185a17241f987bb1722266c4ca888b041e26cc4cb87c3103a2b8c56e84f9177e2ae45e38b1914b61e2c6d78b8d04d6186436f8a4904f2224a5e3cbbf137617fc29f858d11fa22a227ccba1160e10041ff8c2d0b920fcc3dd8b911336265444589b3132e1f143e18ba5107220dc5e3853f180214fc132858d09f12f1e56b83ba97432b941f9cba104e226cc3a783ff07e51d3e583874f0a452e864cb89b30b921e0406c80d701aa18dc116c7f517222c1c55f8523133622e42898995045a222c5d28839106e1374135853f0f1626ec52d868c8f0317244cd836111761e024cbc3f718de2c1c45c8ae506c118b631689970c3d25864f78ba113d5257e4b08bc712bd1e064bd8780976b1fd45c8478d8f1a2ed41f68b06976b2ed406b8bf8976b1e345da80d90ee12ed645c8ae506c11016202840903552ec609e8cee975719ac276478d8f1a2eac16e8b02969729443348b4a97571e341708ce68a5315e42944b1f88962c7a220c44b08ce11025d4c56b136923a648a88e8974714cc3674285850a364a4b4cacb1586122a4adc0ef01d603d456488cc929f) (ReplayFast.packedGroup 6 0x2cdc5ce4c098b2e302266eca5b0e19333e2cb8790999312d42588b10998f01a45314cc59996351a02cca5118fe2b5c02c826a9987226c46641738026003c0b98770997b0e6c7604abb9c722aea057c0b3015e230c0704cb595ae09ac2988b5688830fb422045538b5e2fca214c4290aa5227e3e7889e995b38ec37547f384a21fcc10944e1958213820acc0e302b20f22654c99b0b8e1fcc647407d819a01f2651c9871a1532467918a411e49037606e8b02990b3194421411382261e5a63ec7191b4a2262634c7191131319e5ce8c659c8a393262ec469087d31660bb8227043d22d645a8db0857f069415f82648fd30b7423387e898a71fd434c868298a31f943e78214989709443fa821280ab061c02a45c58b5e25ec2e24c4392f631aa097c3e508c20b2c0974b598e32276a557c669155e293c655415194a22e8a048c13502a2024218ec31d1a8a330c5ac835a986b0354129821298572b2c25c8a26958f28c444583c70aea239a3c7cac10f1d29866b9879114f6283e2cb8c18941735140cb80f8940f2944530497d94b6292413c48e79562239a428c1a512bd1c6e48a871b158d1c163528704809726bc4d8804b10660cb45078a0b0149012e02582dd16050c2652888508097012c2308b02809725f413789ad160e26cc21b804b06aa2dea025c04b12fa26b458389b30b1e2bfc25c830892fb230c4d98a0716ba25f2503c461160525f650389b308c625f44d68b07136612e4242835506ae24bc2308b02832b19940ca86d2924b05c410f433d87162e820b6c16d067a17e2199cd55144505b6199816c8097283c505899b00951dbe3b78ad684f709ec492892104d52e8625c8ba096a31f7c5a84c2786b62262428c52b10a1308e25f8694983335d444c473195fe1fc4380472794621c9c3984bd192221bd401b87270d29221e299897b110d03e607c8d4519862d646d24ba9982e241240bcd170e3237aa174c81705d12236230888c8523305c1484b9d9cd233c25c5ce6919fd210e7348842907f2f4441f4b4997a2394a584cb8b107d2aee5c58e528687365c1a14a7b9b2e30d2182c3051ad9002e182800a818303046b646e1818235ba36dc0c100150a0614086da8db30a04370455b850235aa18ec31d0ab50dfe18e837e81f303e42ad469f94a611a421f466394a21b622fec0ed0cc517065a48b0689bf137c6434441859611022d9c5c10d3d0bd617a85fc81c303842d949bd95ca314a3f3c6990fce1f2c3e440fb936203ea4cec2c9173919860b9899c8c37198430d46a18d422c1a4bfc01f1379066e2e0819a8a47148c58347d3955e1f4a426cabf16111a1e11d86868d27094c4bf43e795762c1a067c3e7109901e60678078816b02c405a42d78d262c1a012c0d105ae061c012461d8a820944089861c87e726c41f940a593360292451c8a314f5220629e89ba90ff2ea454d46cf910221fc367499798020d8236cc669111620bc55889f08abf214c45b855e8cc72b5c33186d88ffb26b43fe48518f9e214239cc9ad0e710ba640c82e8918f08bc4cb42e9918e0ba260bc0f906fd304e2c88ac901f918be2c9862f0bfd304669b88cc896f12dc6624c0f892607fc0d84377898a0dda4afc97b0b76257a1a7c8a5154220bc3b54079869e01e24a6c45312991b9600986e4975b2db408583ba8ebf023424f8bac86ef1d7c1bb4bef88d21cba5cbc831172d1dfe09a81510efd2f9e0108019045217e4043876690ef2c1c353c38b132515f643b843f0d4e11a408844c7914615f205ac0e1098e02d25e3c99b0bb12eee29b80470d9d28965128b068adf16444cd890280a72a8c4d6805304d62eec2b74b898a662e220c9c1931bb513b604684ec977b172c2dd821297672b945a94ba1893e0fdc24646f19a0639143784b9d875e02fa2e8caff0ff619dc2e84b8d93360c425abcb570da5137e32f8bc1104a099207dca3101f508e625682390752137a4cec401131d1dc63b8899c96f3023431d4b4995861e3e267878e966b0b745814b3394a205ba58fc7e50f9e0862562c0cd00f11e665658abf06f513ae1e980d5069a0e7a084c10902020eea25fc79903ce2bfa1eac24d08c20f5425f84ea95270d64452848694670b2c04c4a1f878e20524e9caff13a61f9450f4a2587ee1862511ce45160620fc4208d411715288651586f493431fd45718ac51341111e22d8446934329744d04a1f849a05dc0b8821e93a71f940bb881a866b0cd419945578a7a155a4e7c85508a9265e0bb8214929b05e421d49318ff624c2482cd290e322412463c46f1aa91b464a686d08aff089c607419b918e15fa0c7c19b031e265c4f749bd8032008402249ab89ba151a4c1cd110dc10d961b2836303551ee641c87b892ef149c5b6483f907e3914728496188ce2baa1adc31d06b525764158a2f12c1243e4508c16920b34c46a242d187a62c0a02fc9750b6a017a13fc2d104fd23fe4d983f7174923f62348b5c8a4726b4291445d962228cc22e48ed8af22f9a472c17701aa34646508afe8a2f194428b48af8486093c588479b88d22a9a3c6c8a111d91e061658b1e87bf1fec2c883de8e9f1fbc4008b128de719c465a43118ff60c42351c53d0c49186e3358b331765172631b8a1a8b8731bc33745bd9ac2165c26c457395ba1e6a1c4c2cb154d0c8e23382cb152109064458a22845b)) (q (ReplayFast.packedGroup 6 0x150418d40df92f6294429980590da216e4696401f9e26007c4b98f091aba037a0e0c6110d162782016cb0314a214cc01687fb093a0fb416e85a3193e26b433e840f094a070429e89d91116123c2c287e50faa06c410d879d037a130a0e0c2dd0aaa2b0469341338fca1f5440d402d96061274299897b137a09042d783ed0b46103c67683f5038e07040e281bd091a04cc109850703aa2b0401686270c522bac58b846917e90fd652885330a1106862b0832704ca06844544241937a25ec5fd8a510a66206c3f2848f1396278c33283210d722214441832707da34b417085b5086e13fc4b3846907ea090251ac651147228d269fc5ad0faa20d2125c24b1a7d33166168b04946b28d43284425884a1bd20fbc7d303ee30a2099c13902652fce0de8c4697ab35846498d17063a35a438c8a608ba30fb424343cd879a36322d0c5d115fd0d266b08d17063a35a41a4808a86f316bc2d08bf28117358438c8a60808b1f045ea8c208043331438c81f2803f0de43aa40198042007c00c84af011601143358c0c81e7391453d8ad101e516862d08467030215545e582e11885344e6b08d73141d332e0f98d388aaf18a438a85569617030436d45958af216541a249e790722e92495c7e5178a24ac083810313cd142657f87fb0b5e22e42c8866d171a17fc2178b0b0bae14220a9c153019e0cf41a98187162d141e29985071bde086a5d5cb7b0ef21552336c97b15fe22e42e881a518d51386270826484ab310c429899b0a6625ec2d785f5136a1944336806c84033a5c7228e4d11722afc6eb8b310402344c37685810cfa1fec36b8591099e1db412a878491931a6434e82128a8f22e42a342019c762d246428d131996351a0eec97b0a662c0c000828b055a2afc4cd80a50af6298c4fc841104ca077410088c915ae2fac2fa82b10da61f942bc8baa9b1b0e841cf4d8b80f22dec695454795ca24044cd86491ba2151a09fc4af027d36262c3850c827f15445e28b7b010a1b240dc813e9a27319440c8d130eaa28ea306c67d0ff6129429e895b18061a0c679860d11b1361616e835706aa24ba5eac7e517a935ee41a8d6f9a76226a270c83909c1106e2da841a9adb09342fd413f835a1d9c3f2813e952f0f643284a5987c229622e8c74b0ba123a654b88e899d303546744b9d969e2e7468587d302b61e42613cd29184d356e6498d5a9ad71f9441a4d339926329c6994b319bda32143b18b309a2b34541354d6386aa2dea68ccf131a31356e6538b5f1305283e5d38a0f0685309e68b8719184d2f961378b7a8c4309ac31085870b622f942684d518ada26d26a4c97704c935160c283fa9a7f061c06c821282a706140a941e9878e07a2045c1e3011534f61a8835316f534ee1288bc49a672d7c1754d119e1233bc2f184d71a21346e6128d5d0bc6346a680cf0719de34c468085e31e5534c62f18be89a5b2fec69644298fca123a06fc0df08510af611382bc9a5b099c1324d039d2e206474f88491a2521661bf8904865f31141be84d71aba217479588590629010e1978042991f204418a48b79336323a1ecc99b11420f6217bc2f704d50ec668183b1164d107e45b841e9a4b128462f43b98cee3002195c32b07720c2a68cccd50bc63462690cb6314750e1e65b8d4e852331a4612829087071e3c18a42c5858a0e0c1c38b109a33215c69042919aba34620cbc0f9032e0a42300c8451476191c3004d2198d234667958d190629346e42d8d109a0321746804d198dd21e3a648cf071921344e3238c4510ae3354688c85d1e56340618a88598dd220421b9ceb506e5135e26b885899df135c78e4be997d22162648cbe91e3921267528eba90333a8c42446db8db62062005c00b103121767ae885c90273d7440948119eba2042634cf5f10b91ee67af88128f1f3d7c40843458af20d123c0cae5160d1c9e4d98cee8e371ee4132415981da0562159c0e305650b3e00682ce899327d426445fd92221c6a1c9c78f160d0cd607a85fc8613112c1c940ad815a0c220b6c33502d9156e1f2878081c302cc070405585be01521f5c6650e4d0a062ad82808473114411c419b8e86066a0a9c3eb02a524de34e893696c72d8c581455b863a156a148c2911a89291e4458d0104d5254e2a28846856703bc15943298652254a520c971178d12a64cd8cd8878311242548233878208ca03ac07519220bdc52048d598d233322b3cadd0acd1bae4178ab119621bac52388d48e4f19d43934c6598ca2e2a686cd8d097e362a685c023004203724bcc0e301ca32da3fec0ef01ea32da3e9c019003603723dac7fd160d1bae21b8cb10aaa26cc4ae45839c5e351c3758b8a83f714fc0fd456792f21f4a08bc5830ace1ed2085c1170216220a520cf231e4a01d45218a410c6118066228f5f0c0134264b8878c978f22845e34d0587ba033a681c04d16050afe07b82be9a0320ac4f84cff8de23a2a505cd31141533f65588827178133ee1258171043d233e39f8ae5119d0f8e58383f707c533de208865898cf16045c54b639bae2e724f9ce3916c5276e4ed8d72899327cc23c4147828e13225b1cb4918cd150e4d98b628a37146c799854280a7039407680f500a533c60b88da096b32ea46948ca719262d7c2788b5899df0fdc67b4ce9869a0e9c6d346ed95fe35dc2cb86ec91b7208c46d4b9d969e) (ReplayFast.packedGroup 6 0x3a2c74f85e3184a135c63483150f1e1ba47958cef1e0e3c0c24e87d9081e01143148c78805b2d7c7608e2f19260dfc6b080c11a2e0c742378da11aaa03447228bdd16062c2c41e8b091d0215144f0801f02d200b4694859902b100b60e6875501a2261c29985af18e23b047178c9306fe35840608d17063a11bc6d08d551c8a2f745818b0b107a2c24740854513c2007c6b48a51005a34a438c815906b635cc039808b173a1a7471c8165101206d20e6cca705020d245ce8e3900423a2c3aa8164836b39341c3416996be3b047178c9306fe35840608d17063a11bc6d08d5501a239145ee8b03161620f45848e810a8a007c6b48d751afe2e740b48aff130e14cc2d78c7113c2294401681590ff601cc34e889b10120f641354169994e1b640798e8b0eaa059638781651d2e3a7a0b2cf331e26178c3aa8c45108e0df442b829082b32944299841b03da123a068cb03003e034402884ef07fe100452f8159025a12f45e28b7b039a1b220acc0d1003e014420083ff09de2b2c4d98539069a05640da816482b3034400f805109de2b2c4d98539027d034624f8e2f19260dfc6b08b0b0182345c18e846f107a36846aa8b091e66007c7608b5f0b5e05645128e97133603441a883531c8a2dec5ee812d0fca1664039897f043634a46538be117aa094438c82811c722cc44ca84c503e61e2407985831a7220647468e9f109231141be8d191e060fb423985a30376103c62340d1803e056451285e31d2e3c4c5af8ec1093e38bc649837f1ac22c2c0608d17063a11bc41e8da11aaa2c2479984870912147406889b31e06329c1a48e39169232140b485991a521c640f985830c021d520b4cacb144a04fa096c5af12f637d429984a3133629440cc848f01ea20ac32f8483025a0c9a0acc5af16be3b0424f8e2f19260dfc6b08b0b0182345c18e846f107a36846aa8b091e66007c6b48aff1aea35fc0ac87e503aa22f41a883531c8a2dec74b8bdd00e6086c4cd85911886329c12882e106921b6445b8b0d0ae238e45988a431e2605a456484950cea1dec25f81af188e0d7475586011e060fb420785a283ab056424f801f11a2121c24489b307fe10045658165036b1f94616881b178a2dec087808518c105a671780f318c9059657f867d0ff616bc5288533133616445c682f11392187c3bd86510dee06520accaff0b5e25ec5288533094617c46fa81d5117a266c2c881b5159205640c5816909fa1df40b2812b00d9075624f801f11a2121c24489b3159604fe4bd85af171237d44458a510a6632e40cc40d1893e121c56283ff080204fa00fca510a66007c3ea80d1114a20bc4c38aa11a96220c0fa869900b1056632884831a45054e27e865081a3007c068815306d2171c4d6897b157e1f5452885330d3205620a9c01f137a2bfa00fc01f024e03440668369135a16bc4bd81d514a214cc480899b157e0bc40cc81dd0d3a2024328815283bb12f401989e083ab0344528853301aa25ec2d780cd06d2347c126869d178a26b455f8158838b1184192831f10760aac2a088c516f61e9c59c404993f2012446440d19606034400f81270aa6266c5408a7d14ee171417081d507ee2e842308009038907564bd88b9029e0bc41df8255153615b20e2c353125d068667681af0cd610a209fcb7b027d066628b8665091d04fe6168a02824f234c0e040d18b5e2bfc3fd85530cda266c2c88a8104ce134c31486a2819b2bfc5fd890108da25ec0d0402d92f62944299818104a62c140398bbd01a203345c48637183a221c57d896704d61994247401f803e00b41f68a1b160500b61bc8b02803f04fc00f802d15fe2c0c24e83ed030e061468286fd159626b41788a510a661a744048651024e24042d7899b02a717fc6b8858702a62a6a0acc2f10da104fe00f8b03093a14cc4bd85af07da0b7445c85a30f6e15542078469135a21343c589070ca2011200fc02d15fe2944299897b003e1a742a9899b11722a045378a770b8a0b8409f83ed030a061c45c85af12020e2c19e81dd16f60efc1378a9a827f07040ac8198803f38bc38c8d611926345c18e8d691a520d6c6b9802d15fe165c6bb8c2715ea38e4581813f194e2d7c26c8d470a8e36846998e8d06fe03042378d131692160c72285af07da25ec7608b0b107a2c24642849d0bc614cc74b899b10323a7c79985a30b8a2124207844905c23114676855509fe0df40ef81e508ca3c4c42b8c29060e007a0cccc7b02a7197c48e412794a214cc34e880912f622e409388b9030a061c1f6869d12f61274528853302a60e2c56289ad109a2dec3bc828b055a2e9451689d913ae123c36987e3198e0662093c1c1105e2a840f4865f024d04fe4bd8a510a6616bc039848f17d62e244e589e313b21994152888504d60b842828be30aa901ce3f287d5103500b624e802d03aa2944299869d10122fec48081c108da0d343028acb048200b434e849d160607545fd81c1069a181456582dd07da2404236897b14a214cc40483d301aa13ac2b786bb074220ec28b807310c604fc0e242418d7616443a841d597f624040e083ed030e0614236838b091a2b2c2b78c4310760b840d2886317c901ce1f6880d05ba12741f48a11096212d45bd840f15c2021403941c592f62b0c5fd89ad0cfa157c17880df178a094421781a5064e2a6c4eb85b9150e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27ba120c2f104d508c658389ad0c222a846278565190d07de0028b071172063c621885312f6053c2678c4e83eb00145838553031f2c0c113817710360af41ce839701ae03642d8821b04a2001458387710b8626b445c80f71722266c55f888b05e22e94135883b0f1603443cb8a5b14ba32c42a0861d0d1a1344350818f11ea2b6462d413b9a161f4c61481f7094e311c4ee813b1879075603c81d4836b2c0c0da8b50811725ec3ef8533011609f4480841103e906d60028b070b5e06d4118824115b22b7c4d681f5957e2fc40fa84e3107228d45d24241960e26b41f3423988221382118c3e5134907d64bd87df0a66022c51f41ed8bc60cba0dac005160e26b4581800503ea2d440f685af000a2c1c55181b5143a266c1188b5102ee19bc63782bc8463014c2af8abf082a334465d853f0c4107d658388b912f62a8c621814f10a632ec55f841483db001457f81dd960e2a8c39c41d5988a34020e6cf031d1a01e474f8c451a02071e6128754836b2734695869d169500160da800516a106d66f38005124d065606c80d70b91034e564867d0fe2034a0bcc8db197504ce22d8443087d026658886350131038624884b3091102661d48231092d022e2b584ca80f3364442440299d2e206200fc1c71ae90016581807900521fd42d68005003e022c650809880f3001407084ef159601444d98cdf093e00a43fa85ad003e228404c899b02662adc03c8b91166623320b5c4bf154903860148aa1139e03820b4caff0e922072070c55f193901e616e83ff00f205e422384ef05ba0ffc2008239069a127c03c877713a618dc1e6805d0f3e12dc29a845713b9026657f867d139e0382002c005003e2c0c04c82e113c104ce2af85bb0cfa273c60f8c1303ce27742bc8bff04ca230c51e82270c35038657f855f1125015638886650d32225a01bc71111e1001600f8177044e00a42dd897b02e2212c128803702ca03dc4e78b9101c2007c0bb8029006e2c0c0b8884b04a216ec0b280f71722222c4e7813302d205dc4258227000a20dc322805510ca2b2c0dd88ff0dfd05a613581691336157c4bd87c50f860fcc600806d1aa105a61b088a081c3228453287c50f86354419688c307e603844d3871f0cd636aa01bc17702e2212c12885bb12f62bfc01b8aff02ee05c442582510b76127c0b58253195203dc4cd869315fe2b243818da30cfa273c6e64037816e00dc1298ca9159a2f1c532832d152e166c3e283f2806f20bc4bd88a11af22c0c57f80b70ae62b6c564855f0b7605ac33e892d0942342463d8911032a2bfc33e8ae30f8605a46e5803705b106564af83850b3623cc398403794b600da0b5caff0abe368c496816b032a2bfc564897b0f661f0c4a783f313ba14a454d419592be21442cd83f282d7157c6d1892d15fe19f45818ac90b7625ec0b4895f10a2166c4d8865702920bc447c826b0af214bc61985f482d3157c6d1892d15fe19f456481770b7625ec3d987c3029205a4445826b111a20ac178843d1b92230a0b4c52f186617c20b2c22702e21e0a099c02917f1049e5af8ca7192635a40cb8b5881ef266c4ca4029803e00a41fb817701ee19bc58140f79142310c17080398ae22c0a014c01f0fb616c42fd8251167a022c014803313c100a600f87db0bf609440bb8227093e04cc35986c70d8200a400f81330d821b1c359897b14a214cc3ed85b10bf609440bb8227135a2c0c5a180f701ca03b417f8b5514de29cc53a89630e6a196421d8039031a165424040f7935a2944179897b0ca230842a98a6f1956237a014c0f7146219cc34a84bf16060bfc01440f7960625ec00f87db0b622d0c528853302ee089c4f0882f05c232ac47085f50ca20bcc4d98993087206341b2408b92f6294429989e118e20b846f38b03024e05943f186b30d8e1f74360808b02de0bfc0b4408b905e294465584a112f614cc4418b0313c22154170816b136626c44b6848b01ee226c045416b905e32ac554897b0d0a0bcc445810b05ce267c3294169936606fa0b2c9e110aa25ec2998c71105e29446fa841b11160c9c461865f0d0900a60148c47026e06345c24133893e25ec5288533003e1f6c2d885fb04a205dc11385ef0af233ac4ee81ab0cd60634099853312f617bc2bc8b891bea2fac0bb822d16aa2c0c28b8a6f14e629ac53a89630e6a253c301843b02d611a4319413392f629442998b030b4626cc1798517097e168c4d9825101a210ec16f8865159606ec57f85910cea1dea068c4690f15022e56588cc808b26cc392401f803e1f540ac89e0803f007c0688045130e20bc4f08a510a6625444ac803312ae35e450b8159097a1a740c38185101235ec5c7826b0e3e222c2828933005a36da022c01f130e2944299882f1106278457f804501a22bfc564801f130e2944299882f1106278461c80d50cfa25440ac8d7902662f1434e8187030a094440483dd146e222c135871f0a0a23fc6db40458b2225644a48033123e2bfc2c88ac914a214cc33e87fb0bfe05643bd8a97097a1a740ca402d959623fa00fce2f19260dfc6b080c11a2e0c742378da11aaa03447228bdd160627841708b0b107a2c247408545130e3ccc00f8d6914a214cc76085af18e200b41fb84610e8e118c5ae8d2910121c641ad8e97196e29844cd8755114221145a78e3914763934622858106fa) (ReplayFast.packedGroup 6 0x2ba413542d9988a0df442b828b05b20c52173c29105360e0a164cf270591099e74b826685cb276c5074019983e006216fc0ed01de25d468a42d999aa0a443c742d581d603d41ec42cf9752305c50542c99e5a1b0a162cf2b10250a6e79587b885233cac14d428f9c762d22145cf3318d10a06799885c84fb3ccc40742699bda2062133c843103109566f688448483210c42242319086211a115c6f1171508063788e8c800f001c58141f7934a2c0a069c73301a507d63148a9683db169467641e98ba22c1a068c46101a101563ea805483ab2afc3ec40b1801e0b3a056c0b1015907360c28b7b185a1b920e2c7d516d62da438f401980320992093c3f7024d070655888ab05a906b63ef8975035906d641388e6806f2e643ea8699006e07a20d6c57705f234741e441a1851e0b120cbcbc516d5063e09b8bf282db14fc188413f8592114c15e8c6f164904ee14381f4825b1c4c38b876e8253065c42c4127859617b208ec52d0a2d03ce2d789a881bf331469440cd960e26b4626406d9926329c5af86d8803319dc2ac4005803200144e78b0715ca22e44cd864910a61374291405b960e2afc4d68aa1114a0b92014c8a5154207a2010ca151205006600c8005019a2c1a00cc005160e01b455f89ad00420bc408e801910aa09340028b07157e06d44d688b9024e05b44bd8a510a662fec33e8393099e34b41328ad915be255420a8ad708e204a41a284a1152a06840f387850fd604b434e880901be0aec13585d713be042c5e140199aee2c0c6d08e2f19260dfc0da8d611616139406081271a2e0c742378d55161239145ee85971ad235fc3c88b311c723a5c08e885502da00840368005160e2afc4d682f100b63b04799813b0e32178c7898a510aa604fc56c8adf0fca16643ee80731a52309c34e835b01e633341008c651e0600a42578019176203743aa8d3914763a346a681ec825b049c0b6897b14a214cc0028073031e06b4441411d824e05b4010806d000a2c1c55f89ad05e2016c45c897b18d5016e126897b14a214cc69580d50d3a2f1410c86d1181a16e42da854e80430014583806d157e26b4093816d133604fc48080211aee2fec2c882650a0211c2010ce2f036a049c6d08d1719262f846538bd51c720dfc6b080c1063a11bc6aa8e4517ba2d7c0028b0700da2afc4d6813f0b3234a40108c650e322c0c58584e516122cc479985971e2622e4528853300b62784019823080b73b04621805b039a0b8440480d10d3a1552036c005024e05b408e812d15fe2c1c5fd8a5115862c0c036846112f614cc0e082e110aa06942678d2d04de11c409481c50d3a2dec40482ab1656184c441882b15ae0aec4e389df082907165818461038a094426a41c1800a2c1c45c897b18d504b60938b0308c201b4126811d03820b846a2892b025907166a2821309f210da0e0c005160e22e44bd8c6a831f25ec528853300e62ef42478b8912ce13da0b6ca51104a1ae2036ce97023a3b040028b07117225ec0da812714a214cc6d08ca716be16bc621899b029e0b84429806d024e0014583811d14a214cc28481270b3204b2036cd290a12165c0b68d7715862fec2c884cf0d7601b42ff81990bae2ffa0b6cb031c5e324c1bf8d61161613940608d17063a11bc6aa8b091c8a2f741a48b311c72008463280290e323ccc528853305d63a3403c8e9f188a0df40c784ff0d3a20240ea411d96060b742308005160e22e40da812714a2351409d81c102da2bfc561811d10aa255c4298240838300145838127027607dc0198230823b001458381b5024e29440b68aff17f62c0c1e980d505ba25ec2998887130231d457d883103ea06b43f28073178a061c34e81c516f6095c123838d0682326c0498085185e09a41d4811d094e0cfa0d6ca510a662c1c24780df138e277c4fc874d082905b658183d301aa0b74230824d07aa362c10c88c905560d2c1fe822b181a0c94617836d06d619ac0b681ac827722e44bd8a510a6607046a5813b0cbe1a5c489891c848317042678bcf0f0d08c6093899b0b5e001458388b912f62944299812d178a1544128869d17222654404826b1056220c55f8b2083ef266c2d78b0308c20b740028127160e29446a288b912f614cc4c08afb0c9220c40cc81f50fca297c49182190d3a09444048b911a1d07d61a583fc83ab2c1c7178c93130e1d544528aa1105e371c6128cb7131634420e6cc93063a35a46bf879106fe03042378d551c5e38e45a48b0b09ca2c246428c65005239145838ca71a662d7c7468079188a0df40e68d1b0ea907367178c9310060d3c65b418f9d3e3c0c0ea8755184904ee550876480b73c0c58389ad0bc638bc6498d03114a2a84417876b04062ccc7468cb700b6332a093cb03031e05dc1138005160e22e40fa89230bf6206c2d88251172203dc62182e1024e13fc2aa89ad01a22afc1204127831e001458388b902ee089c0fa89230b62206c62182e10bf6094407b8b91135a2afc44582551e06063c7608da11c5e324c1bf81b51ac22c2c27280c1044e05dc0028b0703ea206c0938ce51aaa2c2445c89230b6239145ee81f715fe165c6bb8d7f0f222cc471c8bb31ab603cc632897b029e310c42982e1199a17ec12880f71722222c11880290c8e093c1118f33167e114409d8d391d2e073212ac2f104d60344550882f1962)) (q (ReplayFast.packedGroup 6 0x2b40ed8209160e0fb44d9899b07620d8434c87f51136014c33487cf06ce171c31b826d0dde2944600854105f21324340860b13d6163447d826a83b72c1c05683ed1366046c1b080bb06ce05c40ed83b106c21a6418d899b13421fd444d80530cd20d9c2e3826d0dde30042a083bb13761a043058ad50e2e1634445826b04ca20dc483882111ee2abc427823f0f55076e31b8208815b014c583836101762c0c16583670236020c2e387f50d321f3c0568c5d0d3e27fc12486e70bbe26ea056c3b106c21a643fa831b0236014c58380bb16060d9c04185c70cd20ee456e80ac810705c41de822f008e334c041899b04da1bbc2a086810381020e31b808309220b0a0e0c58d1535046e05d8b2700a62c0c0e080b881e32c1c16380bd077a0fdc16584610d320c0c2b8892f1bfe0dec22784450f9e19a41038083177612d4258811b01e102b61b387cf0d3229445b980ad00821b3c24b811710de21f443c8c0103b6222c2ec88370f56248403440b9960e02e431b8521002e322208bc0ad022d07ee41589e48383017437741b59a2e31f205dc3b1160e0d8433480bb07320d9c45082a31a6e0704673826515ae1fd408440bb9606014c05d846907120d8416588a10cd21a645588c5d0d3e0c24124882d1a6e2b5a0d6c6990fea226c1b3888b15ae33f40fd83ba81770d8458180530d322ac458380bb024e29440d640bb86c21fd41d882b313661e2c583866907320d841b388a10d3206d458382b3076226cc3c5866907320d8445087cf0d3202ec1028d3703b506d62e3899b08561a0c1e385750c1606d40fd42b391420d843fa8d3707620d8434c82fd1562014c58188a119a61f3c63d81db84d62b5c5d6419b853236cc0cd40bb960e0d8457f83b100a6104c1b387cf156219a415986990fe202ec44d826b111607041cc882d03b6099416084a397be317224acaff0fe219f45648b030596334c3cd89b3033a36e40c444918c5e03c2240c8a11a6d10ae38a8708882316243bd43f1901209aa0d6c8a103590f6e2f1829086c32c1c581836107fe100431c88c716a10d860298cd316a10cd628c87228393249c450855f0e522ac43348a51167607244fc8497078d0a366d2838680a70cd4029855f06ce17341b0899b132e14fc45d8a5510aa1a945c1828c8773157c1b385cd0ace02b434c87cf14a2300439d811704920ee43b9894500b201a436e83da877302b412487cf0e761b8c3e4435398ce0dac208403985c200e219ac05316a2231c2e5899b11421dca192cb07045212044c94263960e0fdc30c420d8abe37045818a9b156a09c41b383ff062d08264cd826f0586082454d41f786ce273c43f419b9e26178c16c41738f8615a20aec99b15fe05740b683b880a7066c1a98053033607dc1a98aa317961c4407680e514a219a44d68673157e157c4458695066a1c4433480ed01ca222c33986950f422a8c52889ad13e20c942af842b15be2b645e58ae515020fc44cd8b03147e20cc0b9858d136a35c42a48761041a2c041318b12866b1e542148cbb0ea627e4295833484c721c4131435386a6249a1f8c20509210d4e0fb819b039303b40728a510ce6129c58383ed07621c4428e837b06a20d4c5bd8b031bca168c44f840f17ee09440e483f109362eac3bc863908d2125425184a4894f1ca44b8882f0cc60c8446144a38a6e34ba0fbc19b0e222d1457f419b83ee128c2af819b147d128e0fb8ae515be2b6425184a6895f118457544a79546294433489ad0abe2d545ba85310e2a125405e85cb133628fc39b8d70894707dc5518ae514a219a44d6855f148e14c438a8495160602f42e581730da6266c51f869d0b1a2fdc1288b1c822f300408b8a9a83ef249c58383ed03ee2d4224bc53110f5125652886690ad22c04369869d18a10ee657f8bdb07721aea22ccab112e220bc22c4491913e02f41268a03163e1a745734179885622844b8814f02f210ac4508971029e2c5446d8a3e82f31d0c0bc448381761fec4cd88a115922b3c20f89f9113505ce1178177134a05cc10a83ef0c71120669e8214858b311432382c488e322b446981a5100d11b63aa870e88c7172c5a34457960e2a8c06644518ce628c4388866688931a245c8416582ee05941fa4443844e05dc49285fa887b20e41a24429960e1d0c4608794882728c4379441184ce0b62204c3ed189106560ca804d0a990b9e26b82e687fb27644e886d287eb089c0bb881a871f2dec10a41ed8bf207b2003c7191a522d7c7228c93000e13d46b042c599aa2fa416242af86360aba0ebcaa10ada22d444e838f13c6075a0adc15b11a90fce0ad8ccc87d32b944d542c585220b1464743e5800a005c5ec43d98bc60a421eacb63070e358449341238faa14b409187cd12150f364d989ad13250f2664f8b650e0a230c3924045808a00121d4cd2f077501161658a51008a25b21d0ccd505210e762d78a1c80170c1400543978cca2f421c9cccd051d0e1e4ed837887071afc3424379999e306453d436d83e6354a0adcd0b0fa6056a1b5ca3b0ea90d96296855686bb1994503434f9332144a1a5c5650e0d0d165318c048683189c6c4433d995a33fa157c5af055d0cbe7228d52864f1024209848684631d5411843258f4a28e434a431b8d522e1c17e419784a2065a188c3c70e4217f2183c7fb0b5e22dc07b82eb95ae) (ReplayFast.packedGroup 6 0x7ac0678202835300cc002806903522c0c6748177030e1a740c2834d079a127c1d38dd305c20e7c4cd894112b225441a082ef05f2164c2c886e515fe097c1b4886b0506241c41d831915ae2e946ff8a3108f20aec001852d0cd607b217cc34108661434314865105d60344529843e85df0d041fb8637120e1b942c985490a1a18ac314865105d61e2c5248a4f14ba1bd20d4cb03000a0bbc1ff840114be25444a4895907ee0d341e68dd305c233a41a08c4b1722241c445826b11fe1e2c06881a90f3632c417589f90dee3362177c949000a2c0c674805112b200cc1778a8d01ee2c3c581834d079a374c17c417b9116289c0bd8a9e85f30b8464f82e105ee15c43c542f78ae207aa177c95701410b9e072811c85cb00044a8894912b2255c55f8d37047e03d442a82090d32137408f8c530fce296c37a8c4119ee0692038c071013e028c58842d792022a6a164c5cb0b8e0862163c46107f50b1602d818518ee2c1c5508271045208542e580cd05870cb4095861085832c1c55088b318a90ace528889b16990a8e63184ae851b03e469487190519064e0bb844d16ca25c441781928477358460b80c1175211bc6948d170e323694172420d811a08ec25681ae834f222c5d28839125a1f540d3403f800a0b4c106803e839f22844ba829103d6073c38f409395fe1fc433e8ac91b462c0c00282d30522222c1518453012626cc4d78935172606fc386871111190a8e148888b114225d457f8ac91b461f5434c8c0b034e26cc4618db712ee1c4438f4291914225d413ec0ed01de3452049c88b000a0b4c0f58ba504ea1e2c068883b17262cac1ff83810126253213dc7551d0239142f1811708da081c74b8e9e83ef2bfc5648da3103a16b40ee899b04f605b444588c313ce307a0e7cacb126506261f68160807f00144b5803e82cb013458140d395fe222c135830d01a501a60348b0281a726e46158cbe80d3001403480d302ca2d443ed85b1068e266c450877282cb05943df81f682cb16ec3e880d316a205c40bb82270c121cf40e740d396a206240698177167a1f6c6c085b104a203da069cb510312038c07780ed01a62bfc5cd816504f71fd407b426984a222dc57f41dd8b5a2ed20c4cb5103ba2cf40ee8b51000a01a41918a3305961f0c3e287bb076a1e6c0b289b3031107765a8800500d228cc16585af03ba1f0c0fb41dd96860ed43cd8443136637743c58251172209ac4508005188621b44ae41cf939e09a208ec0eb0239069e0f58ba50e2220e46a44099830e10c40c286a6811700141f684091a7a0262034cb07135a0f9c045827d0116077457f829108ae2c1c55f89ad154610a41fa824d0eb61d5c3ac875d15b22b7c45c89ad157e1144034869d13f22bdc0d38bbd000220e46168c99174a17a42fb85f30a5a24e423c406988a21d0456c8adf117226b455f86af05461abc22888b9154626b455f85e913d227b413d8a4900d2057c31f863d05dd01a613581cf104201a46a442a3854617dc2f98527127e24e438d843d19750a8e6c18955129620e41a28bae81172c1c45c82a3160e2b7c2d78005025e022a151c9ad084d0a6e128824d16c10a46583873f08ad09f658388b9157e115c4d6875d0eb21d5c3ad82d715be2b642288aa30b5e266c1a08abf073a2ff44458a4919c609ec58c41db85223a7c2c581da84d30d9c54d42639aa6098a133ce4516c5081e1af820684c7319c6a0822a8483095459b8240849328ec6228cd505221e3c18a829b10ae191c1338b3704d106d669481b4835b0a6c55982c9035907264f98ad11476353c6228e9f039108966ec8e971d3d072661281c8840f215c6ec8206841b1004325420995c60d3a0e4c37d1aba135c0e4420799aa072614581c883b709f428d831483930a440d6c78f0629045e6a9833d1a82353a041c99b010503861128a98810716bc48740538106104c02940999bc22c1a041c3b100a6120a02bcd5d03b5014e1d8820915fe015c5818b430106081c029817705ba111c04c882f05462ac41b3855f0b8e22844b88459041a069449686eb0a4a11a4366854a8133014c16e822f019605dc10f824f04860d3459188cf0796038404c4083840e0ec402b820916062d0c1b3805315fe08bc0658177043e094410284ab1366020c4178ab10d322f0444d88a1158d015e57f8057022e07240298b0305ba0ec41038699041206b452583ed189222840c3818507ba142c0fd41ad84122c0c02b81ad040d07ee3fa889b063630420d6c05305ba0ec40d6899b03f506b63e7869901da06b20fdc2a30d321fd444d8ab10cd20b741e381fb11620d5c1aa8acf083a2dec2c3826b0732080c50483c883f7228469b8acf04d62b2c1cc8484822f014c58182dd00ae0ec410386990412032c1d58d35069a13ac59183670cd2268c3fa889b1342171c44f856714a2045c135821105e6150c0fd41ad81ea2da418d81ad13661a7a02bc057040d08fe34c87f5198508265838057040d03860708b06840f014c06588c716a1076e2f182e682f326cc1da415d8c620bda078cbdd15a203c208dc0751b12290a078ce9718ce0dac13382c48177292438b86d280a7014c0bc40ad80120a2413f405386c21fd42e380bb160e014c056826307ee2bfc3998b0301e21c742c8837b153a05741db40ad960e0d8402980bb16060d9c0b8811b0106))) (q (q (ReplayFast.packedGroup 6 0x11bc5818d29008a3c4c74b835706aa1d5474086db0bc6001456481d5157e35dc78189f7174e0dbc51182990152345c613835b15ea2d8c51d835f10ae001c0d4803300da00141ac8d3f0d320b7c18d8d6710c1001e6d08d1f0dda329c08b80071d3e08943ff8cd506e606b2054c0b10afe150434c84a5077627ec50486c50705029e03e806d01b2312c57f8591159219f43bd803306b206a44ad881d04da011417084bd015201b403e84bd15fe19f45648c4b008a00cc1ac81a905c226cc1f680a708d232c40b785af106a0b7c46640a99836327c5b884a50fc2029c3ed85411362059c3cf86890a6a054c39540a7894a26e429e82df111501b6019835900fa06a405389b307da29a406c84bd16060134528824b02de2bfc4ad806d0b5e20d2053ca1b160501b64ba8d14808b01f41708571160500ce03e8005008a00cc03683f708be1be2036c0450066043403e82e1000a1024581839508ca2bfc37c8cb11592164433e89b3186e05bc32885fe808b2c0c002844500fa0b8422d843a806701f400282e1008a2c0c019806d014e088461f83ad0625029e10f8243075a0c4c053406d81522bfc564810d00da20740198b03008a01f400282e113660fdc05583ad00de16b40ee8da30e8a1eb45b880c90f36069a055c39f03ee0f2c61f8214815301b457f867d159200cc581804500fa00141708c9f18e602ac03e82e11606327c57f8ac9103a00141d680a916e201ba055c39f083e0f2c4c28c3f00de029a054c2e10ae1029e588864d03b101b6022807d000a01b403e83ff0802297c05382e107fe100452f8045000a088461f83ad073e0f2c58140a7842a0134581406d96060b8402687e9048a19341d683cb00660e7a022c07d05c2043c6ba80a7015201a46b08c9306fe03040868ca716be04a423786db0d9627dc5d3836f03521d5474085e3044e345c0368af5107e02ac0d488a5154205e41f6897508fa011458140ab83120a847818e971e260a645818e45009a2d8c6d08a3b199a045c74f8206815305f44b68b02814f01a46b08c9306fe03040868ca716be04a423786db0d96043c6ba89f7174e0dbc57f8493015602a4053807d03521d5474082e11a522c0c6ad867d0ff62bd47228a2316c6254c0b282271a2e1c6426c811708da05a42d0842f020206a40878aff00d21b2c6b08c93021a329c5af81291aea27dc6ad8af50eaa0dfc060846f174e1b6c1b78a231d0239145b1895302ca089c38c8d291a2e1364581811708da05a455087fb0b222b2433e877b03fe01f41f683ff080211fc52f8975024d040664f848d094a3324080823882fb0ffc2008a5f042a013458140458fca0b9c022417985c225b458141699c8a2c0c0d48e81022e1d542f1818905423c0c74b8f131d3e081a0b2c10d092601f40b282a1090e0ffc2008a5f03ee08520b2c07d02d200cc10a410f80d2124c086807d0352001417084b303ca043c550848d135a22941f683ff0802297c4ba847d1606049c10a81b103ba19ac6528417019d049e62588a508fa31ec3f28227024e2afc24980ab0152029c5c88b6b0b5227e42638827123211745eb412794a21972086c07d021a059461a410f892612cc244410d85c206a406a897500fa2c0c4ab895901c6049c2b8810f17320424039817d0a5a347c109869b023217c457f82510ada2b2433e88c313f2043441c8a5d12522e92093c1a91606038c4a880d505c230bc4ba807d000a049c01882fb1792033a093c07d00e6035409386990fb60562093c1a91606038c445895112ae0b844ba807d000a049c1e980d512ea2a844658c7b0e3e2a34472826705d5049e0c4802d01ea29440b7817905d5043e1708b0300fa15c406a80050fb632843cd8aff1b462b245b88494821301cc5b540cf911615c421d80d10e3e00b453581ea81272c0c06a80050fb6049c650809280fb05dc0d48185030e0f740c08b03019e255c0be895112b225d41e980d50d3a001417088d903da222c03e8aa118f626b455f871f05d6329413a831b01a21a7c47f81090c6d01f603e895904a2181c5e28bea80fb00b407a831b00fa0bac52e8a5b178a1f7434f810f0dea1bec31b407d84ea0c6c388807d18fd038e071829084cf1c4413a807d05f900b638f8d15094236dc41b802d091101f617f83bb0d3e150431b831f00fa0e020f6cd6f05cd042641d807d176d033e0c081770d3a06a44ba81ed114a2a8423e8c7b15ae033c33e87fb17f600d444d810914ba296c38f82eb151e0fac52786f4819f0b840d481770d3a06140c383dd03022c0c01981ed12ea2a84452847d0b5e31ec56b89ad04ce2bfc4ab84cd05061c7c17580cf194a0c6c524863711fe297413d85ff0b2623d437d4283972234ec173427b914a18ac58c86f511d217542eb8b6c83db25d45af8ca702ee060438c8d291a2e1a740348d611926255c4ac817d11b209ec57f8d770b2e13640d48185030e0f740c48f0303d909ee2c8867d0ff60b542ff8c330c5a2b5c341830703ea222c52e8a5b173e2932133c0691ac205dc0c087191926345c6948ca716be06140c383dd03522b242858abf15fe35dc781859709b207b63aa80691ac205dc0c087191926216468b8d2906b6276c1bf80c108de283c36d836f194e2d7c17a883f1d02099c4a98187030a0f8c789827b1605033e06780f501a237fc17540cf84d6) (ReplayFast.packedGroup 6 0x104018805d178a2e04128824d15fe19f4015871518661b4c03583ba805700c40208033167a01745c08809114200ac0718975005901ae02f865f1a0d0176018804100662cf4450802b01c625d468e8c7f005b222c016403180820064019800501aa2c0c6d383a30056038c1698975000e228c34e8697119227e403784bd081234ac6c1825704de15b457f81190bde2af4636888b0a6a1a140188ce118be124c3264041803225d400388a300821a5c4fc86b50d62360c2cf4041803200cc61c80d512ea07b4450802b01c625d4445802d003200ac071888b000a0b4c581803314a628445278a49173e30e41e988a101aa25d438886730d2a01044d9869f06350106067878b030e099c2518a5d033e18dc37a86fb0b261522016c02d15421c7a019cb030032228401580e3000a0b4c4ba804d00662e6434c888b00822924527805d138226cc4df88150d3e1c7c3fb82fc80bb2c0c02680330032228401580e31732222c0208a530faa1a641e9800505a625d402e81871422073c3fa826680bb2e64071800505a615c406781cf14a62da2020c699173200ac4ba81c500d62a8401640338056006400388a3000a0b4c06a8ca118b2024c3cd8aff1b4609446ef402b803200146748b02803301044f0805d008200ac528882f01aa25c400c84a119ae3654655866500660f1a022c14b15fe22842c48990806700f40308251084631643d48d1c803300644a4804112a200ac4178a5101aa25c40198d95007a121c24489b307fe2b2c599804515fe32cc67980618e2a042c1dd405d8ed22c0a019c041006600ac5508b030ed211c430889570256232a019c04114a200ca022cd9d0a41010600c899d160500f634e869918ed00ae00c8053005612740438c3103fa2f9c1f68aff0cfa0f7a015c01916060b741f68161114a0f4c06a802b18ee1a7401e8aff1586365465980410e2219c403f883b0add010600c8b0305ba02fc4c4805307da05843b488a501aa00ac2118c77030e061401e8aff158632cc1148041122e16245b3883b008a068c5428258808b245c60a877f0ece23ac0408b968083006401e8aff00a6365406a8cb3005631dc34e8423048e095c581899d0ed20b7405f8041074a26241f68161114a0f4c54483b304520a6c26d81330b26323403887ed181e1d9c5bd813d0af20a145e989a680830b741f681611586068c3a68a830e9606940208cd10cfa09ac5008a3711123172020c98905ba0fb423082b1105e0cda015c01907da36dc00c805307da058401e8aff0e922b0c06a8cb3093a08a402e8699005601043b48b02808300f457f801900a60fb40b08ac30e92305402e869901aa32cc24e8229114a047c58182dd15ca010407280eb0a62011403085310e2a2bfc3a488a50d32235c5b687b117fe322c5dc4061883206ac3358cb5086a0c3c34f87cb0f261bd2022c0eb01ca2dbc2bc81ab0cd632d4529857c808325c460a8aff008a1e34414816b1b9e09aa015cd590ece2cb41548579010204e4452811f16de0b8c48b89151222244c56b80410f9600ac3d183c680571a642988497061e00ac34f83e10a29017600c805307da05841148a8b105e229420c404592262bfc0b58dcf078d00f600c8d9d0daa12740f485211b2a171c1728ae512e20f3a00cc35506ae2dec00c40378f12037448b8a7f11d6128449e40338a66295a00cc0190f6e2c0a00cc01905ba2c0a00ccd4315fe0354555825318ee19f400c8251006631dc07680f508021a6456b8b948067003c5348aff159219f41a68359193e1a640ce8111106e0f1c679826b12760244307401986ae0d541ee801905c62c0c02e803d17da14dc52889711bd1006606a8aab04a6350c57f825118ee0d641708019093a15541f6896908d21a64601803309fe2c0a019caff16e219f40888149129231e200cc2e107ba09b46a18aff18ee0d5c1ac835505a219f46d188c315922c0c02e803d17da11ac34c8a5102de14dc41789710032220c41c898d0c25001e170800500660d5c00383dd0c6e192c054807d05c200cc1ab80070c6e327c60d804506b206a403687d517321a641e38061109a128401b406192ea1c7c68a860f01de15b40bd88c313860182036c1a90eaa00cc74b8e4500d235840368719192621646948d1706b6276c1bf80c108de283c7408da106f22d8c51d86db06de288c14c8b03008a3c4c03e85e3000a0b842048f0306be215c05580d5197a329c6228b5f06ee335408b81da815701f425e81588153391403e82e100d201b40198357000e18dc64f8c1b1ac2324c1bf80c110b211bc0028d29008a3c4c74b81a90eaa3a042f180e501da03d4533878b135a070c20484ab1e06345c175806b06b627e46d089db141e15b417483d51446254c51d82d9197a256425e85b6814f25d400283c71a2a183c07788370ada359c461833103a60c7c564846915fe0934069400780da0b840d4807d0066036425e8c4b000a01141ac800708d2292c52e8c9f14b632c44d9816f0b5e20d416f81eb0e4a222c55c8aad0d0a2c643e085350d5a1af41d44007835200cc03680d906b2001c0538699063602a2053c7db000a06a4019835900fa036425e8007014d02a669f82df047d029e434886710c221bc4368d790aae123c33288cc800f01a405385971c8a01b40d4807d00661c6406c8c4b1ac2324c1bf80c110b2)) (q (ReplayFast.packedGroup 6 0x193c0188abf0056228c0028b0305a6222c01981eb01a219cc3c58665082e10ec62e8937030e18dc1378caf1502020a01ac197113500ce0188b03000a29440978b4c806300ac581800505a600640188e811ba6337c29c805113360ffc2008a5f12ea16bc4508d37120e00cc2d78282806709ac068878b154e05bc5298cb1126e061c177403180561d546498019194e2d7c0128d2909e201a45818d61182e04a4370846f0bc600141698035006600d40158755000a01a40128b030ec634a46b08019194e305c5af8c9302521b8423782d301b2035c6788347006218dc1748d550692345c41f871906ee0a3c5a7895308da00fc0688dff02dd00fe06b80311e06001406c86370b6200ac3aa8b030bc60b4c00c803f030a2dec1ee8db7040619440208403142211841558af915fe0bb42c887fb0c2a187a020cf13040e3a5c74f403f81ae00c478180050eaa2c0c2f182d30ae23c4c1038e971d3d00ce0198dd319be14e44ba8f031d2e16bc4508d371d3e241c13089db141e00fc6b08c1702521b8423786db06de3c4c0688aa71c8a288c68b8299056a010201fc28303d500ce01f8185006500fe0158b03000a00fc068851f166500fe019802b004a061c34e83dd031225d402284a1040600fa022c975000e0094327802b114612244688c5f159609bc1328679186e22840f68d1480833484103403f914207b42e740358056001c451800500d2009458187631a52358400c8b5f1926329c6a7803502ee06140c3869d1a2e0f7438c864f056a0624599803f0032127c6e985391336317c17880d70dca19442c985af0a1900fe01682650cbe05443ea8da106ee0cba01ac02b160600141698019081200d46e9805107fe100452f850f0b5e228469b8b9105ee0344658816e806b00d41ff840114be00ca01ac00505a61024015800711462c0c25586f916ca0344327882f130e00b44fc82650cbe0bcc15c849715263452019c019000a0b4c5818571081200ac00388a3130e00cc55387db0f3603440ee8455005a099433c89b9145e228468a40339146193c25e8a510a662ccc247854f005b16a42b688a7105e261c03389a90bc100ae00388a3000a01a40128b031a52358400c8b5f1926329c4d989ad136201442558e811a2e1c6432782b504ca15b4722802d005628345028007114626c401280051366193c132826f072226b40288b0305a606140c3869d16f60f7418d8035055a36dc38a8831143d00b6016811706ee33c429984f2805b01a40128005136612ac38c8c9300322d7c6948ca71a2e0ad411d89ad00a23a040038e4516c611b40158a05106e1d546b08c1702521b8423786db06de20fc4a988a31362193c132856d00963c4c2f182d312ea0abc34e8e97081200b2018c00505a606246b18408805b3a7c781820680571d540348019194e009400289b3095608ec6b08c1716be324c09486e108de1b6c1b787191a52345c15a883f135a014474080071c8a2d8c4a989b10c9e0e44451826500963c4c58185e305a600ac564867d033a11a447e869f1b0a36dc63d830680570ad40288e8115fe35dc2de8e97022e28ec74f82071e06075405240259606009401583570312035c00a80130302001416980190b5e266c026861704262bfc128859114a2187c01981f48057060400282d30b5e00ac1a6839b16061104528804d006600b2015cb03005626cc50d402b806200940c488a112ea266c0c0849f1ba60f3462f80d9097a0b9c528802a8063038c0128189030216bc00c804d14a205bc01680d90c6e36dc39288350fca00c2019c16f136625b2018c59904d2086a016c8a112ea12f42a6883515fe0b5468a402b82de2b3a012c0071146001c327802501ae00ac57f8a170302246c4ea802d0f760282016c26f142e242c3f283008057009406b826f157e06042c887f3005a00ac581402d899e099433d87011816285a015c019004a035c0c087f3005603fc233800505a62a440c0802501ae12f42938a51003216ac3f98591157e062c45c899b030500ae4cd8af2804b16bc581899b005600b441c80250056060450d80190b220ffc200863714be09b445c87f302fd00b645c881e804b2c0c012402b95fe2c0c012c18103290066581801900560d541ab8b7b01aa00c425e802d06b20d340038975007e084c464827d0092017406a801900560d541ab8b7b005a00c401f82131192009425e8359069a001c4518ac90cfa302c05b826505be0102012c97507a612f41ac834d000a0b4c0198acb177e025c0228a690e4e09b4347802508d202546ab80a680bb0fdc3374049914619e43398b7f078e183c2b68265150e1b7c4bb4045909a294425081c4808309b40198a690cdd00fe00c800512ea01a46b08c9306fe03040188d17063a11bc015835506ae2dec06a84bd005a3a5c1a68e8106b21d5400388a30db6178c169825104a609346948aff1aea1c641ad8ac90cfa309c4fb804506860dbc20485711e063c4c7228a23053200cc34c89f9009236842b6837907aa183c51d8913040e0a5c74f8ccd022d00ce00282d3006626cc5288c9f1b6a0baa019c1eb14a231fa018c02b003200fc581402d803200ac1aa835716f6001c45180d5097a25d40168019160600ac01f8b98805b2cf41098d2b0212094457f89f90ada163c08c813109a900ae00c8007114603540198c39167a) (ReplayFast.packedGroup 6 0x324c18e86e108de3554174871908ce34a41ad8387107e0a64002876308c201b45a78a3b1d8231141be8f13002a25d4450801700a2015c7818c251bc63a7c34e806f00d2358468b8c930e3234a41ad860d0dd901be7228116801326b445080091076289c5158a2d14b1002600489ad1542004400a863712ea0014056827f10622f04510878c80db39146eb4055809200ac0038ec100d235840058d17056e324c18e86e108de36846aa82e90022005431b80050ec6075455f8ac91e062bfc6bb859713ee3a5c3c8883f00da1184233805480db21342508dff01c6228463d8ad715922bfc55f806903aa3584002876312ea324c722806d009628644fe816f0e4a1a1408e853d0d561664385406d9e063b0468b82b7063a1b842378d5505d235dc4fb8aff0b2e1e4441f8dd700a101560288c270725012601580071d8201a46b0800b1a2e0adc649831d0dc211bc6d08d5505d2004400a8637000a1d8c234872f12de3c0c694871906b6391451183871bae012455f8a131d2e0142024c0691ac2002c68b82b719260c74370846f005636846aa8011002a18dc234896f1c8a1c64694835b070e375c1748a2314b600143978f0311fa1a7c12e80071d821d8c4ba80e31142000401f8b6b0e2a1f943f187dd05761bd4335865f0c1e360c2bc856d03560994250853b0f1a2a1c41889471d2e243450a82ad08f6014201fc2eb01ea31ec01f806d1b6d00ae00880150c6e25d407180051142002c0008ae517361f5434c812300aa25d45cd87d5009a00040918011002a18dc34c80e3114211a423087bb05fa1c7c250884d005631e44a3804880ab37fc63f81c5007e128402a84fb00db01ec30a8c7880ab2b2c245402b88d2067441b846915ae1c32005c011002a01545838637002e05dc43b822700da014c03783b5037e2d9421c897116062584221800b0f8a094423488a1105e063403082fd078e36b4684400b80a635840088015160e18dc00b817716062584694830500160a8c7178f0310ee089c0038ec11b42174c2728ca7175211bc6aa8b09114239145ee8e971a6e01440c689790ffa1e2465b888b010e199401581b280db005c00a83c300090156572808315ca01bc0bb8bcb15be2b64117806d00ee320c6a18055008a25c403e83ff1a9620bc550899b019a0b0c55f82110ca901f6036897102ee01dc6a1822f008a01540378aa117962b7c56c8017002a0f0c5b2882f1a9626b40c9807d13dd020e0028aa708d226b45a0878b07ea2afc4d685af13360d040f58b9104a2110a03fcae5044e2afc4d681770bf6015440d825113361e2c668807080fb251c10840779542000457f8ac300ee26cc1ff8415099e240203bcaff00ee01bc0368aa102ee2f2c56f8ad9002e00541e18b6512e220bc6a589ad032627bc4a3895511161cdc29e8b2880ef2b9459e407181ee357a036c06d15ca014c117817700e2360424f8d5906a22a0403e848c80e301b40df8177087201c4760806f1e0601dc581407d8376207203bcae5002e00541e18e2f0d0e014c6b0822f02ee36845e58011054625842328f131a52178c4d6800b060a266c55f80d109ca01dc6538ba908de3554584807d00aa0114722856300a602346b0822f1b42165c31d8223185203c43c889f71aee1dd40c1407d80a60334250818d192d01de0bb80bd043a05cc40e406d95ca0fd4000806f00e226cc1ff8077002200546318b0300da2bfc5618177045e2a8420a84cf00aa14fc5c6406d95ca05dc22385e31e263b043438053011a35841178f031b42165c6a18b5300da329c694833b17520c145508abf08de0ba420a8d551c8a288c03f8855099e35dc4fb879100fa38bc078407f9336171203ec453008e0caa038cae502ee320a037c3ef089901b631d88af0bf501ae00a8c8080bb172c2e3821480ab172c3e3821480a33a043aa819a808b09443fa8bf68083060467d8b52807f359c1988b028067353c0ad8116803305bc52840078066001c0658019007a2e442d68c7706ea1a7444d4033800e032c019803d84a21fd421140338032001c01f8dd50b5a032c0bb84bd006600f407b89a10082015456d88970ae609ac6b3889109d100fe01f80330b5e010400c8b351116001c01e80cb133601144898ad705d6294c5248a4f00a212f43ee81810dea2974341405196da25dc2ef850d1ae223dc47a8b03118628445d24045914225d44cd8c410c1e17942f385db16da123c4dd8a530a7e1b9c2888b031422230c6d740418066001c02982290cd6199413583c7105a25d44508dad0f1900fe00c86270b0e17fa01ac1e702d62bfa019c00700a62bf4335834d079a08a46ac80191ba6266c2d780f7111600ac07a883711fe2e9460388a10b3900c6445802b95ae09ac3398c22804b189c2c385fe800f001c06b85b102e200c44528aa10056001400c8025172220d4019825110021fbc3f287e31062086c5bd8287051220545108bc08067001c06c80d70c6e16c40b88031114a2afc0158b03000a0b4c00c8b91106a094440087ef0fca1f8c10d818516f60f7457c82ad174a28842bd4025804a001c06c80d70c6e00c455f802b16060014019803501ea07aa01ac2d3111609ac06886650a3e37fc34240258032189c2c385fe800f006400386270b0e17fa003c0071146009400c803f03ba1f6c01a869d0d2e143c224403f800e)))) (q (q (q (ReplayFast.packedGroup 6 0x19ac11e8b6c81731c440178007114225c42ec8861105e0824188841d0e2e1c543898d67026a05144778aa90b4d026e74b8f0302dd013600388a112e200bc2ec886110da2c0c191845305961fd41dd853d1ace222c33982ff0e1a2534397818304de1a1432d8e028077026c003802f16060b2c4b888a1009a1a644cd85d910c21fd444d803b03f612046b340a9800e11dc2dd856d0faa225c32f8e0281371a64528802f000e25c4450809b1736266c4b2886f101221845718add15b602a438b87150e2610942d38d67029a183a054c00712e2228404d8b9b1336259434c802f10de1f545b6409b800e031204bc7d70d2100ee0ea8b03009a00bc16581ee805f001c1008b9b000a38bc0b887c30172329c04b8177109600bc10087c3103a00140c6866b015608a46ac80970ebe05c40bb8201109602e44cd87bb0f8606e40dd86e5023a2c0c3bc826d00761e7c2af80af0a8202a2017c8a112e229040a78b031c8a0b846f38039040e07e440e802f1aee072c6548acd171a0b546098661097615040578a9b04de291412f402f800e02ac6b08ca7182e030436d846f107a00bc42085971e063b044fb8ba717ba3a5c028409784021f140028a51013606343358096813708043d987c514a231fc002822915c62b7405588a112e2026c59d860f094215e40d5866b012d02e610087c50f6600141148ae315ba02ac0ee82051a86061c52880b918fe22844b8809b1676183c2508579035619ac04b41dd9b462bfc0ee4201800e03120dfc08d0676201468587d3037d071e10081c682b3357442d83d902b108360bb8c80840f0b6c00541ff9b4202ac6b08d29060a062a070c4a116b632aa017ce5b1cb202ac0bb884b005e0384127849309320cfa0fecd61070e2b440c983f3039107ee599831b13662e4a0fcc04d175107de6488d3107b605620f7cbef11421a640fd412d87da04b200fc01f1aed056e6b08c6702b608aa0f6c0a3021507a61b88e8083cf03d4332803083cb226c10741dd92e220bc5288c0b06422a6a08acac90dad044e08a811283b71d546cc41d993e6254a0e2ce970389075e01a877a8087023414a804319b5008e61d889b063605f200dc023003607e43bd402f9a161f4c01741d38eaa254a0e7cf03188a0d7c0d8cf131e06178c0d841c79d3e071a0e4cc6706d5071612a875483872bfc6bb8c08833708a40cd41bf8bf2083411a41b190ae0e840ac406b802601aa0bfc22900a629c20acc17f02b20a020d6c65d160d06a605b82d880331fec00c41a7816e0c920d1c2411605026605b8098833f032c23141839366060a0cdc05319e905260038148832f014c618419580a630c20c9c2631605045e08b8b02831b014c57e418b88de0ba419941899a2e0a320bfc17f0629060e234843e80d32dec63b405380a601a20c0c0691ac2324c1bf80c082ff204405b878e80df01bc583417d95da2c1a053c0a7160d014605b805082f326b4583417395862c1a045c0b7011505be05b824882d702dc0e44169816e0d4a0b3c9ad160d02e605b80b882cb0fa45834161816e0c9a0acc0b7051500a60148b0682ab34b4583415399462c1a0a8c8b5160d02d605a8b06829723b4583414991ca2c1a09ec22d160d04e61df8b0682672a84583413191a62c1a096c0b70935049e6a58b06824b02dc2394123816e322208fc8bf160d047605b886482332d54583411195a62c1a087c4db160d04362678b06821702dc245410994da2c1a080c74b160d03fe3a68b0681d726b458340d9936e2c1a06bcadf160d035656c8b0681a73a5c3aa8d4c819f2bfc3fd899b0b22107c419816d02fd032654d8b3b191629442958809078d02fe6b289088163266c2d783410162001205bc00714ca2a046a883bf05ad02c63cd81770f16266c2d781eb00e209446b5821a815b266c335813903de27b45188a2b145a08440ae80a48157014c03440a98b7e336413240a794a211d2052c99b1b11028610c8bf7030a18e204bc7d51745025648986b6812708a41c74091922604b466e86f481070204692841880fb128424f88e302aa2cea03bc923160d01be5508c7a80af26cc1da4055952a2c1a01fc8b9160d00ce57e840102810026450867d1592002407a80eb01de30dc6b38c790556118444a86148013002c00482290022005431b8ac90ff600cc0248017165e2b24450899b0dae15bc69b8683113600fc34f8acf04b631fa024c69d0d32085201fc67d0d06226c12e8a5b13ea0e5c56740338cfa014c45080bd0b9622dc4cd86bb1a6e222c5678c950cca37fc21f86850062103c596402b9ac200ca00cc99b0a7a164431240099142002c0008015000a038c4ba8009160e2afc55089ad18f62b5c00c83e507de112c34e843f03ae034438f852d07fa325433c8d8304ca322a00cc00b114200245838aa118f6038c4d6801900b200ac2d787dd01c6002458389ad11422a8463d8ad915be006456b8975000200fc2b68b0719160994469403f8c1e308437a85e9024a25f2015c0e300122c1c5a68a50803300044fc80190b65002674b8011002a18dc005802b1b42001c0248055001237fc5ae80e31142000401f8715057618a432f805f1b060994645403f9bfe00fc002400992ea038c000846100ae2b6456f89ad150203440f583bf0a5a360c00486430fba17c202bc7551d0201a46b08d17056e) (ReplayFast.packedGroup 6 0x21840718dbe801b001c4cd802f004a089c6d080ab1ac23b04006800f002205d458182cd062e360440d805d1926178c0c08251194e00ec5878b5f0252015c3cd8a7908de0ba46c38f130f16355457f8d77038607ac01385970082260c41f8e4503aa33346eb81930135009601780250066061c008800f190100ce012800f001a2c0c1668187006626c42048034806700f400380ab1ac2345c15b80c1005e3684649881705d211bc6aa8719004a003c0088033070e20fc0c385330bc600345818763059a29447608e971c8a375c0278665091e15c44b6840900e63c4c6948f03194e05a45af836c809f00bc6d080070156358468b82b70182324c40b846f1aaa1c64012800f002200cc1c3826d0abe360c7228dd7007a3a5c132800d16060b340c38c9f05d220fc299897b0bc61d8c760802d0f3201440258bcd1e2625b42048d291e0605a46a986ed00b219f40274051804a00bc0c3897b001e003458182cd00a21f94039821b007609444cd8b0f05ed01465c48beb0c520bda01ec025030e26cc1f68035000e00bc012800f1606157c1368c010156358468b82b70182368464988170316391413283ed13661c640088033070e11bc6aa81870ec629446218867053e3a5c1fb8f1307da3c0c2f18c930e32001c0558d611d82375c0b48d5300be106c0398be103ea1bb201ac53314a200bc32f855d091e01e42e584bc80670d6c06f8be0804b00cc0338051030a01b4017805116060b2c0c2869d00ce00f452880ab0cf2197c606849700f603bc071849f023a048c56583ff0c6e02140d78035004a06140e68c2d0b26096410c407b84d6222c41b82f314960754514406d85ae09bc016863702450146033803d005e14cc52880510d2e197c24b848f181a01cc25e821b0b960944581807901ee0b2c525855b03aa05ea028c0510c6e09bc16b4051806600bc64988170156358468b82b7018236845818e4503163a5c01982cb0ec6019c01e802f1b42001c0558d611a2e0adc0608c93102e11bc6aa853312f6178c38c8ec10ae225b42048f131a523c0c1ad89db06f201b4028879902d20bc402c8d5280f314cc24782f30fca01cc10d8251133601c2033c03d0abe14cc52888090d3a27e41378b030c6e034437c403d805e368400380ab1ac2345c15b80c10066324c40b846f1aaa14cc4bd85e314a21c6476089b300963c4c5818e4503161d8c165896d1a520d6c4ed837900da00f4045811d0f32048c78181851d2e327c0b48d530dda19f40ce883700b234343888665199a188c44c87e51aea074410d40599926345c38c8da1015619040f98ca700e6145a01ec02f1b42001c0558d611a2e0adc0608c93102e11bc6aa804b0e3226cc450897b16060b2c4b68d2906b6276c1bc806d0ec6062c2998a511d82038c74b80511e06112c4e289cb1636025424b83f0806700cc417800712e222843aa8adb1d0200bc1148d17056e29446d080ab1ac23b0402c85790102023c03c80670c1e18dc58184a1155a245c48887630596042c74b8ad700f61b5402084b9194e24140ff823b051a0a640368b4f03b631141be80a9007a20043f7874f033e146452d886104f101ee48b8ad7005e020458182cb12e220bc450808f0942157c5288aff00fa14c4041867d16060b2c05583c51b2a174c05e869d16f6108c659870d0da601ec0f6846901460aa2041c81d0ff614f445b896d020a0eea03ec91715ae2c0c1658087078e09d41c08aff005e228458182290ff6177441d80e7013a012457882ff053901e605b808280b300cc417822914a2025c03e85cb017a030c31b80891a2e00bc05e8ca7000e25c4450819f183a34a46d280f903fe3a04055823b1b4235841468e4516c6074c2e5899b0ee621bc4308b0305962944114882f012e178c02c80070e3202ac6b08ec1041606f401c8c490dda3c4c781811700f206a202ccbf70d3a202402c8d371ace12846c7849680b3266c417897111422b6c5288095167629fc488805904d6079412d88010fde0cd43a7408995fe19f45648b8d0ff6164416a853d03ad01f60178a51045200cc417809712e222840558d611a2e0adc0608da1013a108c024890503fe09442378d5500fa165c0f186d5037a06ec0f080dd194e35dc0e1889b036a3334147809f167629fc0f383c680fb2bfc564802f0156108c128822900920274019897111422b6c5288089105e25c44508a510942127403e80951956199444d826a811306ac3358497006203d407780951ace33cc5568879011102a60d8844b14962c6c34140a383e22caa04fc007024a3c0c76084a102160fdc74b8050812f02ac0d7876701c100c657f8ac90cfa294424b8031006a1042019c02f045202ac0bf8d59009a2bfc08e809f006604741fb84210246061437c4033812e108c0d380a307da00cc0a384c0812f2b240c6866b015608a46ac85cb017a2e344cd85910a7a228421980bf0061013605582291ab204740dd8bf7014206141ff81228077266c1a0402f9336001c4b888a1005e1764436803b15ba025a01dc007114225c42ec8853005e21bc05c803b0b760e143d780a88077001c4b88b03007622842ec849f011a03142dd80af12c61ef41038d37009902be01d80070156023445089710bb22154017886d093e20bc1e882370cd602bc6558a9b11ba3102062c02f10de21b40558b570d32)) (q (ReplayFast.packedGroup 6 0xf60028057001a012a003c027000a003402980570046266c4b8803d160608a45a98019105e019c01b840508d2269458d8a510636001c0438251092e0a9409082c90cbe35c40d2403d800a019c01e4037806e0012025c00b041900fe002800d0b9620cc00080928057001401382430452014c5bc864d115e12b4015403780ce00141148053080a00f421f4033800a009c114805316f2093c12181bf095a30a2013c02715fe20740198037011100c674081e906c62be2015c2330009009e015806b004e218403b4027804e00ac002802905a60ebc05e803704522bfc03e82d1009600fc036839f006600c40a4804f00d216bc34e838d019101ae0358aff006600c40d2888e80d700dc57f807d009500f6002822900a6103c20681aa805700ac42a8aff10a600e401b807d009500ae57f89710abe01442818038804f061c57f826d0056009c0028aff0b1e02f411482170079009e57f826d004e00ae019803100720694411806a804f00dc57f807d0052020c015802680ef00dc6214069800a004c00b8068801b266c01b8901001a192442980768047001400686d4800f001c011408b800e101a044c007019e2c1a043c00702f9021600382c48107001c1604081800e0acc583407f800e05e203ec00702e501ee00380f080f3001c0b34077800e059203ac007035901ce0038471160d01be00380cc80db001c3da406b800e02d2033c00702950186003813c80bf001c09c405b800e04ca02cc0070261015e003872c80ab001c0934051800e313a027c00700ed013600381188097001c5774041800e1844583403f800e17aa01ec007021d00e6003810c806f001c01f4035800e0422019c007020100c600380fe805f001c02a402d800e03aa015c00701b100a60038c56804f001c3ca4025800e035a00fc00701a900660038bcb160d00360038780800b16bc4ba88d9001a339c0038c5701d6001443083651ace222c1ae400d800e25d439680eb080e255c32788a3001a334400c800701d6007c203800d19a214cc00385af12ea236456b872d12ae228c3278c4f00b6001452881990fca2df434e82eb0da615940794019800e313c07585330262029c599834a801b001c0068aff00b6006458185af12ea236400282cb18ae03ac230813b025e35146c5820314be0a0c0d68a50803f001c0028b0305961cb43cd8b4100fe2c1a00cc007001a2bfc0758407000a016c61d8b0300de0b2c00c8b411ada02c200cc007003225d40718ce7187601bc62b8005105e2944430855f02a20d944fc82ea8033001c0068019187601bc0718ad7003e03941b28007189e30ec0758005105e054c0168a5110c22ebc4fc82bb0c9e159200fc007187601bc62b80eb111609ac3328a068033001c57f805b000a2c0c16580eb057a04fc4e6879b0886036c3c58251172200a2006c005001a0b2c581400d800e266c01f8111001a009441b8839003e0064013400d800e03ac203867d1606003464a899b0b5e00ac41d801f022605b2015c007133600fc0884025800e1fe44cd803f0432044400380eb080e19f4581800d192a266c2d7883b003e00940b640278fca089c56b869b12ed009608181070f2d007e0038839021a313a00cc99b0b5e24c429f8018801b001c2d7800d1336222c498853f0b22101c08f8019800e0552008cbdd1d2e07f4007ce9706d5003631480188013046c03a8880800f2c0c017800d000a08a40078007009208641288215030a061c004882f12e222843aa8e811b4238bc0558d611a2e0adc06086db09ca0274482846f1aaa2c246948a510bc6007c36a8ca70312369455d81d900220034717802f1b4202ac6b0800f1a2e0adc0608005000e0274482846f1aaa007c36a8ca703122aec114821904a201245288215030a061c0048971105e018445086db09ca2c2400d81e103760f1c139809f1675004604b80870102023c01b84a1013e12e47228010803f00bc006800504520864128809d0092294410a8185030e00244b8882f00c2228457f801f0cfa00345288971105e018445080050af2023c3078aad078e300c1f58a5d0121007e04b801b078e045200dc0ed03cd00260078a51005e00340028229015606346ac804d02460e2c3358161006226cc1794007805e36840068e2f000e02ac6b0800f1a2e0adc06086db09ca001405e8ca701f211bc6aa8b091336172c06380c30c6e22843b9875512e220bc0cf8e450bc60b8460e8bdd1a5206246d280090abe24044cd8a51001a128424f849d012a0ce465582650cca35c415285e08013042c74b81a3002212e421085710096284457f892f01320022008c6371d2e042c5688bdd105e001c4b88755114208a40558ec11e26004400f815b147631141be81590362034c0158e81011a33d409640118452001c0558ec11ab206547408087006e05aa007c02f001a00141148007015617ec58183f502ee1f6c03585cb018e266c31b88a114a21dcc103825f04e21d7c4c78137032225c4417819f029e157c0e08b4305c200e421b8465001e12840478cf9036606dc40e400f8156263c33f813704a208a4426810b07ae169400d8156801b2c0c16588a1004a003c006899b005e009411380570f3617ec1fa817714f20474128805d0f162b2c1788070801f2d040038971133600bc012822700ae1e6c2fd83f502ee1e2c128805d12ca) (ReplayFast.packedGroup 5 0x77c02182a7034100262af802d00ae266c0038b03059600641288017001200dc0688086801300142af8251002e2944033822900c2007c00a800514a2019c009803f004203b400d866500110086013800500ae008c114890100260704528806700c2022c4cd8019017e09aa00fc027000a157c008800b14a2003402b822916a6240400f8025003218e402580490a6609bc44d880904ca09ac32f85870da602ec2a4871309cd005e002802700ae0034011822916a614f444d869d13f201742544013800a08a40058a5100ce0184016805713362404003801f004a02cc34b865f00be00d40b180fb00ea137c405887d10e628ac51686d309d2057413b4011804e001402980570046266c52882291202019c00f802504e2004c0cd8185007e011403f806103822c74008802700ae008c4cd801b00e100466238197094202b2005c005004e2c0c02b8007059600340298023045205dc2fd800b08a6011c223820d026e016c02e807f049e021401583bd06560ca45288cc116ee000c01d888a800f015c581800705ba0b8400c8c42801301342508196800f001c02c8027000a0034029805700463a5c00380671e0636846b0822916a634a41828ca7059e11bc6aa8e451c5e2f740c5801f004a1c64004803d1a2e06245288da515a200cc10c80cb1d82005c3f787fb1aee1bb444c815b002208c41af8c4503ee013c0e38d3900c225e43b6802f00e9005e0028057001a00cc5fb869d045208640038e2f1e06002401e8a510032013c00b8e5b196e202442f8875033d005e0138005000e0034114805700a6008c019899b16a6013c10c80cb1d822fdc34e8e2f1c8a329c6b08da11e06002401e818915a229444808e9700ce34a418282cf08de35545ee818b003207140e481cf002e022c03086830382008202cc04100e604ac028404f804e001402b82290066008c1648019014a161c0af85488067009c00280071c5e3c0c004803d14a2015c011899b045209440198ec1019616bc4ab89430a6601244048afb00e100ce0028027001a36840298d610452015c5a98d29060a008c65382cf08de35547228e2f17ba062c01981c5000e3c0c74b8009007a062456881c904a22944480899b00ce2c0c00c81cf08c2022c2af8061002e07044198265120602fc1378a1500961a0c1fc8b5c802f001c02c4009804e0014006805300ae008c4cd8d6104522d4c6948305194e0b3c6d0818b1c8a2c0c2378d55003e00941388013002e01a40c282c7009e00fc0508ec1008a3c4c019800900f5013e0028027001a08a402b80170142014c0118ca716a634a41678d611b42070c0c781888097001400686390125))) (q (q (ReplayFast.packedGroup 3 0x1d8c165818b0e32002410c8bf70142032c06382871d82004c7818003000a009c2af808b00a608a448080670b2200e403780fd094235f2001c01503c2078c1c080030dda007415381931aa61d541188647002e10c421682931d2e003c03181cf188a01940fb8143184a050474f81ab0062353a00bc0051606001c16580e90615000e0138005001a08a400482190142004c00a8a5100ce01845fb869d0592000c2fc4015800a00b45288067000e015c00c8229032e2d6c250880b1956219c0cf4003804e002c52880570046000c01d82ea8027009c002805300ce2c0c00382cb045200dc27683c10ece112c232845b0816) (ReplayFast.packedGroup 2 0x29444808cf900a100260138005005a015c00c800312e20154014800d010a2944029822916a6240403380a1009618e4128826f0092020444d8767003609ac523865f057d000e00280270022001c1de800d00a6019c7228da11ac208a402b8b531a520c140118ca7059e11bc6aa800b0312375c68b8da51606)) (q (ReplayFast.packedGroup 1 0x15c00382cb00a608a400c806712022944001804113360024000800d006e112c097840508d201e458d878b010e01442b28496801b000c00480010052) (ReplayFast.packedGroup 0 0x2800b1606))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a008a060000000a000a000000004000800004000000824000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a008a060000000a000a000000004000800004000000824000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a008a060000000a000a000000004000800004000000824000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 59, 86, 107, 122, 157, 159, 173, 175, 205, 206, 213, 215, 219, 229, 231, 234] 0x4a008a060000000a000a000000004000800004000000824000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
