import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1616bb296)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1aa1d42a815) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee35c63857)) (.fork (leaf 0x1ea1d432855) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b6334658c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x18bf102ae)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf617c2d81b) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ce394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1b43282d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15a2944682d) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x172ede2a0)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21a432829) (leaf 0x122814))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1722a453889) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ee39c63867)) (.fork (leaf 0x16626c49883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1aa34c62855)) (.fork (leaf 0xf61dc39853) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 50 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 55 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1686c9590)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xee1642b817) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1dc2b837) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19a32c4684d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1161ed)) (.fork (leaf 0x1111a5) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc21742a81d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ca38c52865)) (.fork (leaf 0x15e2444788b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17e2c45782f) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e6f52a6)) (leaf 0x1f22e45b839)) (.fork (leaf 0xc21642a849) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021fc3783f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x124818))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3b47586b)) (.fork (leaf 0x13225c4a889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d439865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x85)) (.fork (leaf 0x1622bc48831) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 52 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1646c1298)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xbe1642b853) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc39867) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b633c6588b)) (.fork (leaf 0xde1a433847) (leaf 0xc4581300))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2bd)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d639c718a3)) (.fork (leaf 0x13623445883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc3382f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1776e75cc)) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21642b849) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x10817b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be3446788f)) (.fork (leaf 0xf61b43584b) (leaf 0x123816))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1be17c2781f) (leaf 0x11a804))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61ec39833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 51 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(start h 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x16c6d129c)) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1ae15c29817) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e43a859) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3346288d)) (.fork (leaf 0xd219c32829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12223c46889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021c434831) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1857032aa)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xf61742d84b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023846f8dd)) (.fork (leaf 0x2022043c841) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21b43582d) (leaf 0x12589a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1da2b45582d) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1a432845) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee35c69857)) (.fork (leaf 0x1ea1d439865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x6a054)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 53 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1626bd296)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21dc39837) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d63346588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2b5)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b616c2981b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e6394718c3)) (.fork (leaf 0x15226444809) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e234467851)) (.fork (leaf 0xe21bc35867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1da2f45682d) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1518f2)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xb215c2a849) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d21a432829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c4768b1)) (.fork (leaf 0x1762bc568ab) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19a31461845)) (.fork (leaf 0xbe15c2781f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61dc39853) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023f4768dd)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 50 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1696cb594)) (leaf 0x17a2d44a835)) (.fork (leaf 0x1ae17c2b853) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2dc5789f)) (.fork (leaf 0xfa1742a81d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x19e27c4788b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635469853)) (.fork (leaf 0x108a0f) (leaf 0x128820))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x181efc2a8)) (leaf 0x17e2f45d89b)) (.fork (leaf 0xf21642a819) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2022043e879) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1e634c59873)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b22644a889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1d439855) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x5602c)) (.fork (leaf 0x1622b454831) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x165ec4298)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xbe1642b847) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc33837) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d636c6588b)) (.fork (leaf 0xd219c23827) (leaf 0xc658523e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822fc5b8af)) (.fork (leaf 0xba16c2a81d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1de1bc35867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17aeee2a4)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b21642b849) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021f43a83d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de33c6584f)) (.fork (leaf 0xf61bc3584b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1d62b45588b) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e324638c3)) (.fork (leaf 0x1021842e851) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e27c4b893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023f478881)) (.fork (leaf 0x1622bc54831) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x16fed829e)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021e42c839) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3344684d)) (.fork (leaf 0xf21a433849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c631c61883)) (.fork (leaf 0xc217c2b81f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de39c71867)) (.fork (leaf 0x1a22c448889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x112a23)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1887092ac)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xbe16c2984b) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14622c41803) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17a2c45682d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca1b432825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x103145) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfa1d432855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2402803004003004)) (.fork (leaf 0x1762d4598a3) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 54 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x161ebc296)) (leaf 0x1762dc598a3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf21dc39867) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d636c668cb)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11e80c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c629c51883) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x18ff1862e)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b616c2984b) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1a233c64851)) (.fork (leaf 0x1da1b43284d) (leaf 0x12689c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1da2f45688d) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x173ee02a0)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21a432829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722c454889) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2644a893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10ea1b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 50 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 55 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x168eca592)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x1ae1642b817) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ee1dc33857) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da344668c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x120810))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xba1542681d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1de2c45782f) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1548f8)) (leaf 0x1722d454839)) (.fork (leaf 0xf21642a849) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043f879) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e638c69873)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1a432845) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1b22644b889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d439835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x87)) (.fork (leaf 0x1822c4568a9) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 52 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1656c3298)) (leaf 0x16a2cc52895)) (.fork (leaf 0xb215c29817) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc39837) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11f80e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca29451825) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x63e)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xba16c2a84d) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e639c718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e234466891)) (.fork (leaf 0xde1ac3384f) (leaf 0x12789e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1528f4)) (leaf 0x1822e45b899)) (.fork (leaf 0x1b21842c857) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1021f43d85d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1021842f851) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16e27c4c897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023fc78881)) (.fork (leaf 0x1822c4578a9) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 51 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(finish h)⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14f8ee)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xee15c23817) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e434859) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1da3746684d)) (.fork (leaf 0xe21a433849) (leaf 0x121892))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19631461883)) (.fork (leaf 0xc217c2d857) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a224447889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b635c69853)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15687c)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023846f8d1)) (.fork (leaf 0x20220430841) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda1ac3284d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2c45688d) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b232462889)) (.fork (leaf 0xda19422825) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21d432835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2d459893) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14c868)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x15222414809))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21dc33837) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2b9)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1922a444809) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x176ee65ca)) (leaf 0x1722dc5a899)) (.fork (leaf 0xb215c2a819) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x10317b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de344678c7)) (.fork (leaf 0xde1b43582b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1d62bc568ab) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca31461845)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61cc29833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c4578ad) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14e8ec)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ae15c29847) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021e43b839) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3446688d)) (.fork (leaf 0xf21a433865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023045e8b1)) (.fork (leaf 0xfa1742681d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da39452865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e635469893)) (.fork (leaf 0x1021c436851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1558fa)) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1b617c2e85b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043c871) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21b435865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea1a432825) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d638c5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ae34c63897)) (.fork (leaf 0xea1cc32855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x5d03a)) (.fork (leaf 0x1e22c456891) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14d86a)) (leaf 0x17a2e45a895)) (.fork (leaf 0xb215c23817) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc33857) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da374668cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc758723e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ca2b452825) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfa1742d81d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea39471865)) (.fork (leaf 0x19a2b44888d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2c45788f) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1538f6)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1b21e42c857) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3d85f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023c460881)) (.fork (leaf 0x1822c457831) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x150870)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d21a433829) (leaf 0xced96242))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1de39c678af)) (.fork (leaf 0x15229c52889) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13625c49883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61ec3a873) (leaf 0x129822))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15787e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xf617c2d84b) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e639c728e3)) (.fork (leaf 0x14624c41803) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c66891)) (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17a2b45288d) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ca1d432845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be35c4b857)) (.fork (leaf 0xfa1d42a835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1616bb574)) (leaf 0x1e62d459893)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1ea1d432835) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d6334658c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x18c7112ae)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13224444809) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e2344678c9)) (.fork (leaf 0xda1942682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1da2b45282d) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1736df2a0)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21a432849) (leaf 0x122894))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023c4778ed)) (.fork (leaf 0x1622a452889) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca324628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ee39c53867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf61dc39833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 50 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 55 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x168eca29a)) (leaf 0x17a2d452895)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1b23544c859)) (.fork (leaf 0xee19c2b837) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba344668c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xc21742681d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3a472865)) (.fork (leaf 0x19e27c4888f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622bc4782f) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x154878)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21642a819) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61ac2582b) (leaf 0x124898))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1e638c698b3)) (.fork (leaf 0x1762bc5582b) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ce33c648c7)) (.fork (leaf 0xea1b434865) (leaf 0xb8569236))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1722644b889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b235c63857)) (.fork (leaf 0xf21d439855) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba15429845) (leaf 0x7)) (.fork (leaf 0x1e22c457831) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 52 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x164ec2298)) (leaf 0x1e62ec59893)) (.fork (leaf 0xb215c29847) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39857) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xde1a433827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2bf)) (leaf 0x1121bd)) (.fork (leaf 0xc21742d81d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e639c718c3)) (.fork (leaf 0x13623c45883) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc35867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x152874)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc21642b819) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021f43d875) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1be3446784f)) (.fork (leaf 0xf61b43582b) (leaf 0x123896))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1762b45588b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842f859) (leaf 0xb4561234))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1d239c64869)) (.fork (leaf 0x16e2644b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622bc56831) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 51 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(start h 7 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x16ced229c)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1ae17c2b847) (leaf 0xda19416825))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e43a839) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3746688d)) (.fork (leaf 0x1d21a433865) (leaf 0x121812))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x18e31461883)) (.fork (leaf 0x10615d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c718a7)) (.fork (leaf 0x16224447889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c428831) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x185703604)) (leaf 0x1762cc5589b)) (.fork (leaf 0x1b61742d84b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023846f8d9)) (.fork (leaf 0x20220438841) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b435865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1a432825) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ae34c4b857)) (.fork (leaf 0xea1cc2a835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x79072)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 53 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1626bd578)) (leaf 0x1762dc59833)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc33857) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b633c658c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2b7)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e6394718a3)) (.fork (leaf 0x19226444809) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c48851)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1da2b44682d) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x176ee62a2)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf21642b855) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be344678c7)) (.fork (leaf 0xf61bc3686b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15e2b45588b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa25449815) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61dc39833) (leaf 0x12a824))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023f4768bd)) (.fork (leaf 0x1622bc568a9) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 50 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14e86c)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xae14c23817) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x106a0b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21a433865) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da39462865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c437869) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15587a)) (leaf 0x17a2ec5989b)) (.fork (leaf 0xf617c2e85b) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2022043e841) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x19e31c61847)) (.fork (leaf 0xea1a432845) (leaf 0xba56d236))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1d439835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xea15429815) (leaf 0x5b036)) (.fork (leaf 0x1822c456891) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x165ec4586)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1ae17c2c857) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23646a8c9)) (.fork (leaf 0xee1cc2b837) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xba16c2681d) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da39471865)) (.fork (leaf 0x19a2344580d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622bc5388f) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x153876)) (leaf 0x1722dc54839)) (.fork (leaf 0xf21642b819) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de37c678c7)) (.fork (leaf 0xf61bc3582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1762bc558a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae324638c3)) (.fork (leaf 0x1021842c851) (leaf 0xb6565234))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12b826))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023e478881)) (.fork (leaf 0x1822c457891) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 51 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1706d929e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21a433829) (leaf 0xce595242))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x10d1a7) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c632c61883)) (.fork (leaf 0xc217c2781f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ce38c53867)) (.fork (leaf 0x12e25449883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61d439853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x188f0a2ac)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b617c2d853) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d639c728e3)) (.fork (leaf 0x18622c41803) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da2c45688d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b633c668cb)) (.fork (leaf 0xea19422825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x105145) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1d432835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x640a813024043084)) (.fork (leaf 0x1762d459893) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 54 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x161ebc576)) (leaf 0x1762dc59893)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21dc39857) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b63346588b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11e88c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c62cc51883) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2b3)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c234467851)) (.fork (leaf 0xfa1b42682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17a2b44682d) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x151872)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21642b855) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d21a432849) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023c4768d1)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba35462895)) (.fork (leaf 0xee1cc29833) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023f47a8ed)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 50 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1696cb29a)) (leaf 0x17a2d452835)) (.fork (leaf 0xbe15c29847) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1ee1dc33837) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da374688cd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x120890))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x15e27c4788b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b635469893)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1816fb2a8)) (leaf 0x1722d44c839)) (.fork (leaf 0x1b21642a849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1be36c6789f)) (.fork (leaf 0x2022043f841) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e638c59873)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1a432825) (leaf 0xb956b236))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1722644a889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1d439865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x4e01c)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1656c3584)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x1ae1642b853) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33857) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d636c658c3)) (.fork (leaf 0xee1a433847) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfa1742d855) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1a233448851)) (.fork (leaf 0xde1ac3382f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3545a875)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a6ed2a4)) (leaf 0x1822e45b839)) (.fork (leaf 0xf21642b849) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1151dd)) (.fork (leaf 0x1021f43d83d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61b43582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1762b45582b) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1151c5)) (.fork (leaf 0x1021842e859) (leaf 0xb5563234))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 51 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x16f6d729e)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1ae15c23817) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021e434839) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21a433829) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e2bc53827) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a224446889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1d439833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1568fc)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b61742d81b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023846e8d1)) (.fork (leaf 0x12622c41803) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c668c9)) (.fork (leaf 0xda1ac3282d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1b432845) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be35c63897)) (.fork (leaf 0xf21d42a835) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 54 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14c8e8)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc2b837) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d636c678cb)) (.fork (leaf 0xee1bc34867) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2bb)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d639c718c3)) (.fork (leaf 0x11e23445883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc3384f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1776e72a2)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b21642b855) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba36c6685d)) (.fork (leaf 0x104a07) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1762b4558a3) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2644a815) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61ec39853) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622bc56891) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(start h 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x16bed029c)) (leaf 0x16e2cc53837)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021e43a869) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3446684d)) (.fork (leaf 0xd219c32849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ba1742681d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea39462865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c434851) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x184f022aa)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1b61742d853) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x116a2b)) (.fork (leaf 0x2022043c861) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21b43584d) (leaf 0x12581a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd219422825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b627c4d893) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ae34c63857)) (.fork (leaf 0xea1cc32835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x6604c)) (.fork (leaf 0x1622b448831) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 53 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1686c929a)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ae1642b847) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc33837) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3346584d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10e1ed)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ba1742d81d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ca38c62865)) (.fork (leaf 0x19a2b44680d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae35469893)) (.fork (leaf 0xde1ac2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1de2fc588af) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17def42a6)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21642b819) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021fc3d83f) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1762bc5588b) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19231c61847)) (.fork (leaf 0x10218428821) (leaf 0x11b806))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb215429845) (leaf 0x5)) (.fork (leaf 0x1e22c457891) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 52 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [100, 97, 35] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1508f0)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21a432849) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1622a453889) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19a324628c3)) (.fork (leaf 0xfe17c2d857) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1de39c63867)) (.fork (leaf 0x1a625c49883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61d439853) (leaf 0x1298a2))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1578fe)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ce394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c66851)) (.fork (leaf 0xe21b43282d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca19422825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1be27c4b81f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee35c63897)) (.fork (leaf 0xea1942a835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d459833) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11ae0bf851c88cf2fcc232cb8516d9118e39887bc88c30ac438787510e11115e2268449051911460048b39174a2f4a21bcb7117e510d65498a95051510964be8977051d106e505841a884729245218bfe88430f6c1ee8284883f07f44ec841b941e0a3a1e3c3b5078e105619a828487fb2fac30c80af04d10fbe3688be702060fb6095812d05190fa65cb8b850bb50f9630d85d487c717541f0c3d707aa0a12139cbeb04e630f413741fd97e227540fe89d8878f2f9c1da84a5050a0b841b343c3878e0f0c14243b597ce129404980fa874f0f2c1e4828485fb266417e43a587260e6414643a3a10a425216dc2db1dc10e7e16d8ede871b0b6c76e438b85b63b6a08cc1191be90e1e08c8df286f704646f84377823237ba1bac1191bd90b261648de686b70b246f243598592378a1a9c2c91bc10d461648dde85970b2c6e4434f8596371a1a2c2cb1b890c9e1658dc2864b0b2c6e0432385ea35aa190c2f51ad10c7e17a8d66863b0bd46b2431b8376352216ec2dd1a710c6616e8d3685cf0b9c69542f785ce34a2168cd1b05ee0b44686431785ee342218aca39196228f2187c0b50603132408e42ff93620bf652f8a3685f71f1c63d87c485f30f4414242f1853a1b244d386c285b73b540008ed680570474015812285af024c04442d3952e2a6414542cf86ce00d41b742cd8776112417f8440859736f41588dbe8593376c6ee81818e6e06045f541bd9b9630d46e641199bd20afc6f5410982123652005c00b1b4a36540de800b05aa0bd46d281191ab635ac6be800b1b4e36146c741bd9ade30b46b841199b2a35446128d5280170be408c82f51ada0b546af82f11a9e0b7469f81bd05960b3416782d30592002c8499091199d002e0058cdc85930b2467542d385ae33d2167c2d31a050b361678d1285970b2c69141bd85b634c208cc2f505aa06ec16e82e71b02360c6b78d711ad6356c6ae8d511a9634e4695811905a20b346858d0d1a0e33ec0de8cf88233346c08c8d1485f336146c942f785ee33dc14d8cf885ef0b3467d42f59ac20ae46b142d583760bc46a641bb85ea0bdc16a82d1059a347468f8d171a1634346838cfb037633e217bc2e71a590bd616e8d3a85e30bc417382db1a5d0bc616e8d3c85cf34940018d2685bb34cc14e8d3485b70b2c16a8d2085970b3c1658d10859f0b4c1678d0085a70b5c1698cf285af0b5c16d9091211e333216dc00b19b50b5e1648ce885ab0b2c1688d0e85970b3c1658cfe859f0b4c1678cf085a70b4c16a908f211a332a16ac00b19b10b4e1648ce685a30b2c1668cfc85970b3c1658cee859f0b3c168908d21163322168c00b19ad0b3e1648ce4859b0b2c67682cd059e42248438cc4859f002c66942cd85923382165c2cb059a422c8448cc6859b002c66a42cb99c60b265f18cde80172f7c6684009801231d400542c7801231cc00542c5801231c400542c3801231bc00542c1801231b40054007801231340054005800a303c00342bf800a303400342b9800a302c0034003800a302400340018002301c00142b180023014001429d8002300c001429b80023004001428f97ca2f845fd428d97c62f7c5fc428b97c22f945fb428597be2f8c5fa428197a2002a133cbcf0015098e5e5800a84c32f24005423d9782002a11acbbf001508c65a4800a84432d1c0054217968a002a100ca77001507fe538800a83fb23d400341ef91e2001a0f6c8b7000507ae456800a83d31d1400341e78e7e001a0f2c7050005078e375800683c31ba400341df8dce001a0eec6e3000d076e35f800283b31aec00141d78d72001a0eac6b5000d0746359800683831a4c00141bd8d22000a0ddc68f000506e6003868d000906de003868b000906ce0038689000906c60038687000906be0038685000906b600386830009066600186810001065e001867f00010656001867d0001064e001867b0001064600186790001063e00186770001063600486750015062e004867300150626004866b0015061e0048667001506163308008830718e400441538c6a00220a8c5b30011053e2d78008829b16ac004414b89b600220a3c4d70011051626a80088283134c004413f864e001209dc325000904e61918004826f0c84002411b863e001208bc31d0009045618d8004821f0c64002410d862e001207ac315000903be16b800081cf0b4c00040e3859e000206dc2cb0011032e164800881930b1c00440c7858a0022062c1990009030e0cb80048183065400240bf8326001205ec191000902ee0c780048173063400240a783160012052c189000902560c38004811f054c000408782a20002042c14f0001020e0a580008103032c002407f8192001203dc0c7000901e6062800480ef030c002407581820012039c0bf000901c605e800480df02ec002406d81720012035c087000101a6042800080cf020c000406581020002029c07f0001013e03d8004809b01e4002404980ee001201ac075000900ce0398004806301c4002402f80de0012016c06d000900ae0358004805301a40024027805e0002012c02d0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2faa3cac2c717991e4e5b88bf28f2300245e9478f96d62fca3c6c87d17d91e2e5b98bf28f0f2dbc5f9478196da2fca2ebc5d717e5198e14e86c28a7321e45f6453590ea2fb21a2c0090cc50c7e29a853917f90b9e1a282e71b6636ac6d4813317cd0b9e18f8be71b0a36241738d6f01aa35c23becbed10ee325443d477b86820d1c142477997e62eb434247778c4605fc1654775946e32b451e47739c561f4c71644d9809e00bc26c4695853623fc35586948edf0134146476d96622bd46578aee8dab1b5468c44f589ea41623b2c4f520ad0c7e18f8d9e8d7f1afc6a246b58d6a35523acc1a5034e0be23abc045009e0da23a8c27b04f20a34175856f06dd1d1e5f580b5056e09a23a2c5a10b1e2ff23a1cf4907363d2a3a0ce7d10a239fa39fcf9b14223e7239ece7d10ae39fa380c6e1099a1c0408f473b86ce045c1b447398fc20834147800505191cde75d86e11d711cae7458e8d1cfa39fc7388c4b1cd11c967a4897f1e951c8650c8bfe8e3f20ec5f5471d97ce03ec61480f88e37228443a47198dea21d238ac3110a4d1c460bf85248e170dbc609836a8d372c1434d470782fa226c5f5470596fe2dec5ff46f385de17fc28146eb941a28245ff46e985d614bc28346d18da21b9e5f38103182603fa372cb6f133a2fc2371c59f034215aa370c8a517d914fe29f8bf2841f15c410781c68db31cd43de432182d618ea18dc7110e2a0a8c01d81c485eb1da43b5828a85ab15d428142cb8b4a19fa164c29b0d2906f63b2875d051506ee5f5872d109620fa08cc9a713460a2a084c1211846049a083c44b088e2ff206fca3b196a28da005c1bd0db2046416482dd1bb20b2c190831b001606ec16a82f51b7236a46dd8d6f1b0a041c6b78da91a82037c5f341079a9235740848d6f1b52041c6a841099ad635646b48d7f1b1e04246d0431b863635e46c28d8c864336141908d8f1b46002c6dd46d98d7a380a0dece171c2a1b640de8e068db30b746ea835b070e0d3e35e8e0085bb0d3c36c831f1b460b741908d908db336dc18f8d9d1b2a36d46d58c2f1b510c7e16e8d851b190b9e1688d7485bb0b4418d8d7a85a30c7c36c86e105ba0b9c36a82d08dc31afc6a346d98d6a355a36acd150d5e345a369cec7000e3b22367cf03000a3c12363cf1112363c4a362cfcd099a3f2a2f8d02b0b0a40b227ac4f520aa17c482944f589ea2fca360d075058e41da191d07d001241fa190c31b1afe0c8c35a82d51ab50c6e19086c10d7e0c6a360c6b51ab11afe6a08be7013e350a35ecdf717da1db46fc46bb9dee0c4c77a426984d22faa35cc4b10516242c51b46b797d61cd444d88428d6b354405b8d528d673d0c7ab8f591e923d2c79e8c5f1e6912ce5f58735113612ca358c28f05720a32353cbf317062dc234fc30906820b6234ec00106660b8c16c469b95ea32cc57846938a661482348c46305151a3e3e081e703ae0a3a346cbf10d1a32dc4ed468d93a62fc20f3c7bd03ce1f02345c3b7075a0a3232acbeb02ee1952344cf9b1f3a113c5108bf08d0f08340e1468597e62dac65b8b7085f30f3417c468395e2325c57b468197e62eac5468b6a821f10e4087843e8cff0c4428e467d950a2a1c145467b8eae2fb22b7c27704f209f414683a90ade2ff233cc21104260a1233ac36f059e142c281813b0ce919de1f6804301f919d605f828c8ce722245f3804701f919c613c816304a519be1f6828d00860412336c17d04d115be2b783ab06dd19ae10980888cd315dc28146678a5e14c414646658ae215ec5fe466197e2234452389a51702196232fcbf113b232944ed465d874a0da232cc9d517e1195e2f685de8cab09e4138465384d209bc053865184f60a32327c09d01f5193659e87bc8c97106c21d8645943a288c147463b849a306c128463982ca136a31bc53102ca141a31ac53102ca1422319c3070a5e18c62938c3b0a4114f61de853c8c5f296c5328bfe8c5b0c1c22c843a89e3186c278462b937a1bdc51b4629814a0a32258c9bd096100e601c8be68c1b240414544f5a0a6415427a8b8717e117e682d862520b917de5f6889d10f5172e5488a8f051517267188e468b8f39f413f8e7e8b8727745f845c191de2cf426b45b98e221c222d9d03d058640fa227cf9b089e3e722d8c28f119e27722d7c3bd0bb116b661081208b573db47c142c19fae0b047ec45a9966e2be22a8d05f0aa1169e2f785d88b4721145f5459d91c60a3a2c6c8fb147513b627690688aa313b483345018a022fc22a6cac9158e2ffa2a4cba517322ffa2a3c5ed0bb914fe2ee8c470ba914f62f685d88a2f2fcc30c84d28a031024629840a89fb2cdc57944f98f9a1f445ff44f7a01a14cc80744f5a0a6180482a44f392e631ec4b844f1842a177a276d063058a4192275c43516d513a6473828a89cf23ec25f44e58e9a2be2271cbeb108913864bc897b17fd137e5cd8ba717fd1376473896889b7141c629850889a72fcc10a84d289b305fc2cb81f089af25ac655896889ab2fb43aa887c883f107c5f844d38bde176a268c52318b2149225fc9b114be28fa25dc76f0eee0bea25ac8a110f112ce5f58bad107512c64dd828a89572c2c3a684a1966e23f4579449f920a2bca247c2c50c7511f62ec8bf288e70cc41958284814302843688bf088e3140c28580bf0a5e0a3220ac33b0829) (ReplayFast.packedGroup 6 0xb8c48e81c48ebf1d7c3ad828a923b069414249158982034c24841ef92d225b40f7868e8ea71d4c3a7828a922700ec32743d197ce035c45c40b387a2035c05949098ec223fe59b8aee91ef0da4628836c91eb2fc43648b9517e2234443648f394fe2a0414548f1918e1ec2472c8850eaa21fa46aca7f11a9238e1548bfc91bf2b2c566828e808b07dc02285da8c0318043c048d98eaa2c1457c48d7866e036444648d591961b2a327cbe70546193a469c2e10f41232618687a08a8f151c5f948bf913a2faa45ecbf30c361f9c45dc21f043a0a1245ccbe70546024407d48b7807e1ff245ac2e50f4122ce3708534916307cc0fb84568347068c29a42af855e1eba457c1790f3922b62c181691153070c61f81c4914f07cc0fb828c914b027420247fd85de160c1b340b3816602443fe469b8eaa1a6a449c2a302ba0712448cbf317022a0c3c0488d807a06ac3cc487d8dda198a43dc34906960a1243cc09d17e121de5448a8b051521ce544887191ce1ec2253ca4b094e2fc2437ca4b148e2f9c2be804706d121b65f88a470cb121ae5f68749110a1e32434cbed0ebe1be429a47718f121dc43c6486785320922432c52d0c16149a42ecbe70206307407e48598c4605f428e4857813203fa42acf771f15214e7a78f6490a33c9479c43599e4a3cfa18ec31d06b121167418e988e733a0c74f47098cee39b2367ce571cd91b1e72b8e728be317c47234325864a388a360ce0b1c451afe1928e1c8d7b382c70e46bb8d621b3c74246b18cee1b1c73746778cee1b0472c46778be21afc72445f186ea1af47194375864a0dd470f42d7853a004c1d382d6864b0d441928e0c876f007400d8be701a619da01bc00f001a0a6c02f8473006d0eb61db898513160eb435845b38fb2081439c43178eb62a0415887310e261c22168c2d11b320c5c35d8db086a30b441a885f11b3513d62d984f48da71b4c27a4843a0164062420d009203120fe7f58ffa907b3fac7fc483b9f760e7a41ccf991f5920de7cb8fac90673e647d548319f2e3eaa417cf6d1f09209e7b78f8290433d147ad48199e8e3d6a40bcf451eb920567a38f5c90270e2c79842db9d4a0b6a408ce7b1d1d203e73c8e8e901b39ec74847659c9e398a1c3ce511cc9002e0058e3e86b7002c71e42d186b60b446bb435b9ae6362a191d06d06450d3e836907085bb0b74713431985ba3892005c2dd001638a2173c3191c1d0b763b2834f070e0d6c17382dd1bad1d9618c8e128e6f0c647084323a0de0c8a276d06109d913d682784f48dab412c3b245b3a05216ca369d0270b651ad681286b48d8b408c35a439f9f920e7a1c6cfc707190b067e282c10d8a3f42160c2c11fb90e2e778838a86f73bbc1bd43779dda0dda1accee906b10b6e75b82da86a73ad41a943279d660c9a18eceaf06391b3e73586c79caa1b0672286bf9c5e1af670d8375864a38221a8cdaf062d0c9635d86bd06ea0d446e78dad06491af635e8dfa8d77365c2f8cd731b0d0bde68382f68747341417b432387460c8c360907a86470c8c84143a3874617c436090788be30c8c84045b38b6640ec2f890328b6716cc82246b58d6a40e42f890308d6b16cc821439f873e1b147ea439f85823f821c6c38d0d8a3f4a1c6c2c11fbd0e2e1c5838d0d763c021c6c6cf1e1d0e2e3638f1c86f70dec1c586bb1dfd0e2e3678f0c86f71b1c78d437786ee0dec35d8efc86f71b3c78543778d8e3c621acc35906ee1aec77d43778d9e3c221acc6c71e2d0b6e16d83590e6e3b121acc6d31da50d4e1cf83530e6e3b0a1a9c6d31da10c9e1c683270e6e3b02193c6d31d9d0c761c5831d0e6e3afa18ec6d31d990c6618c837b05ce374c1ac43198d7a37fa18bc31706ee0d4c1938dd0862f1af46fe42f7863a1ad435f831905ee0c5c36a480b80962f9a404ca8b0e261e5a403cfc11f7e201c7df84a71f81201e5258bf08adf09ec2b746e58bde180c2ff86e48ca7194c5f543e397e6185c1f1480597e6186c1f1466b853a02bc3354155856206a40bc81548e433e6c7ce86890e411b2e000890b11d222f2257c4a517e212bc4cc89d88d870a7436586c281130a74048808890072fb445087188e2b185c38a469f80021a7a400c2b102be05523ffc29d019e02bc044464d80ba1abc32645dd97e617b42ee453d8a7a2fca343c0450d0d16e615885b88ffb0a7433546398a6218e216cc00105c60b62004c00917a51fee0048bd2867b0cdc19e82fe87b32fcc1ec83e48ff32fcc5c18a8916d91fde21f8c5908810bc637b82f08feb01e4036843c8fe701bc03f843c8fe3110c611843c8fdb28e46418a3e8bb7071c61881c88bb32fcc2ed8c690bb116b62d68124819b0ae406647eb8bb62fca3f3c5d517e51f962ee8bf28fa3210c5f547c7907e2faa3ddc84117d5001e00388b0880b10145f847b1800222f232dc2c316950b1e163865a81ff03fc5f347af90f62fb23d3c87717d91e964ed8bf08f47275c5f8445194ca11423d0c00105b11e7e4ec8bf08f3b0ac40aa440388062fc2203c40717e110262048bf0881b10345f8440b88162fc23cdc29d011103e607c8be68207040c5f340fb81f62f9a07ec0fd17cd04060808be68f330a6c01b4329800a0ca20cdc2bf033516d616185b480fb000c03e479785621c22136c26d17d509be1378bea84d709ac5f5427184e2))) (q (q (ReplayFast.packedGroup 6 0x21a25e9cbaf17a52f6e53e8bd997562dd25ebc12d17cd2f5644d886a97a72d8c5f54bd197ce222402080fc979f221444481c6979b2fb4041870710d607225e5c171034a1e725e4c9430f392f1e37c84b0978b2efc015810f05192f0e79a8f531eaa1c94790885092872fb438387610f191bbe377894297832eb43c74bbf825602ac091458b81f601d407e456d8ada162a106ce2b1c5a0814106828c977b13245ddc0b508712ee6177857506cd02ee0e280bb038d2ec612580bd049d2e860c087350a412e5e097813117f9234e1dd830d11a52e264508936970f243c5b54b7f8aea1bca561cffd10821b4c2769005202a1b1436a8551158513ae5f98bad09d52dde11c82370a050d46550835096e717bc50f4b7186ca31741b64b6f97e22dbc2014b1d97e2027458e85ff16df31842024b6b94ce1bd451b4ac9894e13342368a3e896b1bd425a483b857e0a3a403cb2b12f626fa39bc80710750b0640382c08d772b2439b431d932e0c721bbc99706ed0bde56482f70d763a7a1bdc99706f5204e4cb881286332b2418c42e795920b9a192c2f715920c9216ecac905b91c2656482f70e111ac656482f70d611afe17b8ac90d7d2b1e17b8ac90d763a622f8cac905ee17c21bacac905ee0dd21a8cac905ee0d42168cac905ee0b4233bcac905ee19dc739476580161d921c3c00b070d1b4e56386d289eb2b1c27a46b5958e1ad2362cac70d8920fe7f1883e907b3f8c41e438d900e0e321cfc8071f7a0e7a5b4cfe31fcd2d9e7f18fe88c3f187c2c984c50576191c1a24b6597ce04b4020810296c705f43ce4b618dde26f451b4b5b850a0be45acc30d087100ce0e2803303951c6e38d8bec96ab171c7454b0195f62c045ff4b538992048c09080b100be0a125a7c8a10ec221fa5a5c101182203fa4e5c8e913952d263d18ca30f3d2d1e4d589ad05152d1606981229687114c08d828c915b011c15188ac967f3d241d68f4a96732bb43d34b3397ce126c01e80fa965b00f447b4b218dc2226c5f5821504e5116e73e82991cfd114e229845b17f92c7e199833905092c765f8809d0bfe100a58dcbf3175e1e3a58acbeb175a1cd43e84b1397e21264280487597d6188c0bf826a8bef2fb42fb889d192221d2587c2a301f52c361ca839717f92b9652f8a4095c7027404f865895bf241c56eca4714712b6e5f380fd18360402129c09704f6094a565c16915952b5e5f38047094a193a4eac5ff13a92b2e0238583039d0d6e04e8be680172b241ad800b1c3207ea005c31900152b266e5816b1b992b1e59b903485ef0bdc5f34ac3a0e60c8a037c06f00da03fa0c2c51d0a4206144ab443797e62eb45468436957f16542b54ab98ee6381a55bc311156b165428e4ab3807615dc557c16903892aae39487d90f8925f65f986170a8d25364be894c926327c4498828c955325bc0f384248fe71fd43f98102954b0c1c22487f0954336ac0998da894f312642484a778516172c3998460929325245f54a7580be29ba539ca8316e929c659b896894df00ec3cc4a6997e62ebc3c34a5d8b2e15aa52bcb0b09c92956576878e94a723bc5624991966e1ab44b44723851606f4391899094a30c2c3d04a4f807e1e6251ac66709a128be061828c8f971f2c39482fa943f18642ef4a1b8ada2ff2004cba70011285e3e5828e8f9b1f343e048c191821ec24eac09d13a928560ba853109a1284e73e885b1cfd0e8e7c78fa285a3361416842f78746012c17b4a0b85721092501cf291e791fa671587e91c592806576878093e703fc01880fa93e32fc404c844d0a0107ee71581fb1c5927b67cd845f1f3927ae14688a7008224d24c8c2d31321189e31386190f0d277e2908c570a4927767f8900093b7025c33348498db21cd442449d99ca6396a0f4cbeb0e521f140f485a293af2fac39487d103d21f124eac1690495274e2f785de93a313044e7c125021e0fb242fce7d10be39fa322cf9b0c8a3e720f1c9250cb1077e0f181df0f3d27360b4850880132ccc00441e18b86078432c49cb918a1ec24e4c60b0a5a14824e1c26b0a4a14b4333852b05062ff24e0c0a9019926fe4b68ca712dd26e671587d91c5926d60008284932f3b8c1798ee492af14b44ab499587da03f2427c73516621b64424c1d10f891cb6424884e82932fac425872c8143028407d41439b5636a40a181490519264e3cb828a93230a2c3868796931f1b3421248e1851e106c4708a06909f213c5ff498d9f263e9a347c1b1035a07543474989829a2ff24c3c425051e25fe470897292e32bfc5848bfe92bf2cc436c495991de2cbc4b949578a562ff24aac84d051d254e0c0851c92a3396c738494f9296329c4a6c6a5166e25ba4a5c6a5166e25b22c8c52b0b2214924a4c84d0dae1eea34bc697059116c65f5872910961f4220fcbf1083e106c36685b0928f17cc2eb49458aee1b8a4a1c6db0cc5162e2c5856a92832fac311817f0e8d035e06b80d90509233646686ca927f15f40238366927b09b461c826e9277185c312878e8e5b1cb43e8421796661e42100c201042e2ffa49cc313140210e210bc21704422bca49bc8850e9221fa300c5ed0c0124d60e38c33039924c65f882ed08921032495c73b114e071a494c7630a69248e29a8c910f5d21ee10d821910f5248659e86d8923f15f40b4891f034e071248fc57d02d2) (ReplayFast.packedGroup 6 0x1ae211ac09d013e21b206dc11d1852047a063c161018e17142e88be917da2f9443440c7834a031c2e882d317da1bdc3ce8bed0e0e10743d782a702a5031e06382b117da16f42e285cf01b62f1c37c86f7051608d4133456f975e2dd22a9c3130fe1099e48587b111ce23ac3f842358df20ac437b828b17ce0bcc35c88cb02c2051a06dc0db17cd050621f8c550879036e0b0814101b615bc61582b1184612c406385c50ba2173c2a982b109622fb431e86430b7a174420e85630cf62fec31d8b7512461e9c133889b112e30545fa8beb05e6027404f8ae30f4608d43a84553834a1e745ba8bd3088603d43be82a70aee072c0198628828330ac1588649184612c4063863d0c8616f42e285d10b9e05844c48bfb0c761b0c0a0841d010e158c2a984a706291b0e15884b10d72291c18a46b997e2103460e84068adf0ac43248c23096213343ba8a37147a246c25380db127d154e3ce85530ab60dbc167856f051a2fac08685130a3905065f685bd0b8a17443df8b75028222140ac87a70cf61e7206dc5d1186219241588c2309621dd451e84a7146e246c61c86490562308c2588c2b16ea1dd451e84a7146e246c2de85d10aea0bac177828d17e2010c1b483b3075e013435c8161187619245f68a3d1246129c51b891b0c7a190c61f8bed1246036c07c86c3106a09dc5f54c3f97fa0b141408bed1136225c3a88bea98772fec31d4c39834a011c2be873b051a1d5c0af81c8986305645e54141828205645f5863b175a029c06285250ab61e72615c6491846031c31e86430b7a17442e78c3918562e145c081610c7630c45f68c2b056212c45c281610c762de4491889b1146225c5f58c3b0ac6107261dc751062930c60d2857705461e742848033014e30c261cc5d10b7a173c0638c2b170205842818576986304dc146475184ee09f42538a4708460b0c2ba8bfd0ea20ebc4804c2b97e230c460e840718122e0c1768bfb185530c65f8809d081130ae0d2857702be136c3ce80b9051a00cc153877c984717446114c1597ce2fc41ad8c14984706940ae879d17d32fb4383886897bb129c51c4bcd816a10fa5e4c0590b59031e0638bed0ba206940ae879d0e0e1d8429a409f813e2f9a0a9c57d02a526260d28be7008e15f4449494397ba2fb2480c8f700861d423dfc083014e2fa431d46fb80b20a3232ecb8516e9144e5d68b7489c7000c22c828c883b1e745f687071245054e02381c481930cbc32e40c797922fc44d282b117da16f437c86f70516031c21a80c8829b0fb4084414785e60b520a0c15904f218ea064c8d50d960bcc0b082d4818f031c5e4863d0c8616f42e285d10b9e15d45f686f905621bdc1458be70df62fc44d280c910ee232c5c087bf02e205045f688cb134a020c04381710e0e21ac480813f051a00cc44489428283240409f828d07da144c04f8c0881932fb45f386fb0192027c20e81410106021c0b887070a1204fc0a986670a5621ac1f6803316960a840a3414182be1e740d240c997da1bd45f386fb17e226940b085090a0604fc0a986670a560bcc0a0853107da021c28e8513170a18ec06484e30d1905060a9813f17ce1e745b181710a320fb45f68beb0e0e060400186f905621bdc1458be70df62fc44d282d3122e1ec44a1814d0c76144c5a881408f7f2fc446589a50f7e1472480c5270f7f0c4c2a5c90b0f61051e0a38bfc883b2f9c0b08509049604fc0a986670a6214ac14f83ed17fa051c56d8042852305ec28e40c99422115420e841917fa03245e241418e3e1f4405b81dd10b60a441478bfd11b6050421c451397ce1964271c4a70307010c56d414d8df62fc44d28b8517a2129c32c40c78c922fb45f38bc90c7a190c2de85c50ba2173c2ad85590a96053404f81830df20ac437b828b0dea2f9c37d8bf1134a198443b88cb170230b432c87a3094e28a43d8831308ba11543658be71856162414683ed17fa010c07e8369018e30c20c1c1610a2505360a68bf1134a2fb437c82b10dee0a2c4808a47147e23142cc8be70df6165c2c484bf030613345f6831312ba10e405b80b517d6226c0b0879d03021efc271871f16a2302402381df0b662f320c1c7b116ae170c22e8455172e2ff437382a0829b2f9c4c48bed17ce30b437d828d07da010c3738101028e129c0a6845d0b120a7c5fe414d97da2f9c37c82b10dee0a2c5f889a5049a060c5c285c305e6142c0a9814d18462ff261ac057051930c60178108985f058412545138f3a144c2844c2b82e21e7405f85209313006c0b8879d1855060e14f8182849b2fc44658b810b85060e0b0824d0a12060c4c44c2d823604e43854c2b82ae011c146811b02720daa612c8ed0f61308e5f68be70df60a7c5b24c2185fe297c5efc9110d712f262bb8bdf0b7a17445e44c15910a05845fa45c194be1702607c6fb17ae3002606cbeb04e230841364c0b8df62f5c5a54c0982ba301e151824a980b129449f4c0382c2140a600cbe7008612940804bfb97da22143be4bf79662295e4828a5697932fec5f38bf7010e020c5e44bfb834a05843ce4bf996162be25fbc08701062fb45fa8885111200cc0e580a508ad2fd6155824a97cb1b8444d8be517d52fbe5f686e112452f565ea8bec97d32fb40b78bd517d52f9605a826897c71bec5eb810297c31bec5eb8bd097bf02745f34bdd9136)) (q (ReplayFast.packedGroup 6 0x1cbc4044c71966e31c21e0c3c113522fc26aec9b10add356e0bf85289ab3110c03984389aaf185c312879288cb2fcc4d284649aab2a1c65c4d5384360f5c05880889aa3059c29885089a9f1cfc7c349d99d161cac3a089d89a9b2a1c34d4d4b80c604226a4c9ed0c8a000c3334d478bfe092a6a2c6031706092a54dc5851536140a6a1c4a70936129451c89a517e132de3528cb69a832fac44d828b0e5e168a3f7ce2b0fde38b24c5cf4913163d2a69fc5c71d0d34f62f582c69a77244435589689a73291c47d8a3e9a6f14547fe4d359106222c5ff47cf8d4a1f3c3e04d33894e291c49f4c218322063c37c8c20994700141474c9d993a328a698c09702092ad655a85951a5f02e42934d2d961a1c2a695c2d50aea34a605f850a9a4f025c64c45b9951616e2692c17f0d85348e13e827717f934860548c189a3f0aac3c64d1d97d609e40bb8c0c9a37220444b878c9a332bf45938af8929f1a3c4a74d17899e2c3268acbe70256328a58bc4ad162d344e39987969a2324145094d0f921e12fa17ec90f05f934362d2846a9a1702d42608438907f3aac1558ea885bb20fc16e8c431c410b7616e8e38988738ac7168c431c3134267b08f5f078226a45f84d078c062e042044d0584222d8a681c09d0546092c680cc45049133fe24c8bdc99fb124424e849317f933ee5f6889b0ec614d267cc09901f201fc2054cf78aea0b8c1b3446b8c3211aa67ac90514f62cc45818af894eb069c53a46f197ce1294023871c85af2f4c16b46ed8dda1bc41454cf383f207d45fe4c9f8c3205f4290424f993a327c12780cc99272bdc6498aee99e313040154cef9c6a1dcc676ce070d8238d471b81fb1c321af2675cbf114961e7a674c0d5096228da673cb3709c9339604e824a98f30f044d28bf0989739f414a8e7e983f2fc42058c1f08192d9e59884e490232fcc2f78c78901b20444068e7d1cfe39d47348c4b1ccd270e52389a51481265e06a87a6907b14bc298866707da328a1cfc9c317d50e2e1cf838a86ef0e7c41e4327864e0dda18cc3191c7120fe16e8e3a87172d9c41f437b86f6265c1c58f3299c70dec7974ce186f63cb21c6cfb907191f6e2278bf10c8a1f7c3ed872085570aac5f34cc78cfa331a64bc197192d270601089c08ddf266436486ee9967269432e48ed832e23b25e5c99d196522965f885ff1149051e46581469597055c5e54a7f85462b2a53ac0d114e9272e47c89ca936f1d845f649398c4a24e2466ca7f119921ce4db887299bf1b2443e4b6d97e62e0453e8b6c911b0cec4464cdd861a22d2388c6190e210b5e00682d694ef066453b4ca780ba329a469c33511a51a664c2868b131620ea34ac6990d29336e1dd82e50d3d2d265a48bf0801329ac004469d879a0c3434e492392462fb266cc10d0276147a387c70f0e9e1e5a46ac9a311a91b0635d86c099af0eec222485790ae2f9a66ac0a90245334e48c8917051533465c28786999f2ebc3c34ccd97022fca665cfb70719119e5f98a9908cd332635687bc8b0f161c1634cc7851606f43978cb882032f9c01e8100998b0b4c3c74a6997e626745c28a68996b267465a4cb98e261e5a476c193133623b464b4cb78f9e1f0a3cacb930f2932d61698cb3970a15ba657ca77051532b636486dc9957130c2484a77832a064453b40d581aa2f9a60bc123182e0492654c67d0d051cde39b883c9917322c0b44ca781a2067c5374ca58076040a1bac3750be217240fd8e189833048c60c8126849f01b4038824e99472f9c04b86e6994329ec59788d896d33e8c160cb691f660b0249ec93d17d5327e03c8081049d327603a807b049d285e3e78a16993713340914c998042007c00c8651138131ee6428315148e31ea153c2a70f4d325e33e8c9191961ec262fcf4918be3d2a214c4291f0d323e2648063024932365f6874911361e32645c5bb0b9a322c03b824b05462f9a645c63b17cd32164d48c84990f037c642c3bd17e1320e48b82f498f70ef45f8460d920e183263ccbf30bae319c3f54c778df21bdc2e5497f94be25fa63ac76915222bba3ddc7bb19121f1a639c53102ee277a5a5cb4b17cd31c60de8aee98df04e41464c6d849601dc1284c6b97d6399c3a08e711d0d31662cb852318b219ea632c5ff013a09521a8cbe71b0a0d42631c04103ee073a62bc2eb114d315616989170f6127061f689c08ca309e43284c5397ce011c15180f8989b0f14623c5f30bbd045628e81150a49244e5f3849917ce036448945d997e6186410a85d890c326bc4d9828a8dbb26cc36e86628e7b39f473f873d10c22ffa528c2e10656294261fc03d06cd30ee5f6828b0dee14d250dc5ff05da11c218fc12f02620c7c1f640f78ae6286a079c0f301ee1cec1f6472b9d1a1cac7338e7095bb0ef430d86569427269456e474b9426217c14746958e961a5261ccbeb0c4619b2618c15d039d30ae15584b5896a2fb25efcbdf146d308e1b58c4f06d12f6621a8bd8891f11742474c1d97ce291c43c4c158aea0322480c9010ae900d601a804d01f1082e103820b17f92fa6058879a97a7033c0688284962f128c5fe47578e761d5c146498996ce3fd2475c3110fe122264428889106b06940a947bf910e2c5c3ca47af813a19823a8cc4f08111b0e2cb851c8cf7165c29240c797ce031a314c6f90dee0a2a20ecbf105da) (ReplayFast.packedGroup 6 0x389653d88d89c2f386470b4e23821e194a347c68f12951d763ae872f1aa9385e35f8e1690e3232c4384e1f93da0a3470ecf9b08b23e7270dcb0311fa2be270bc5c915720dd2271cf9b1f3a27b427186449b7f05bc6df4e1591961962709c7d90fc20a3a708c15d1a09383e46588729c1b39f414a8e7e9c1705743ce4e09879e14fa4a3cbf3078a251a6f9c2b9051d2b460bb819a959f2bac3c041fd82d233ba0efc1fd03be0a3a52cc0391be527de5678ad117fd1f1e52c89f70e5a1f1a4c1c985051d1fae426884b0e5a260c14746d587c21a7a2a8c6d50aa118265f985e10c121faa702c5e10bce2ff26dac603172a140a684c8e709e533be3018b810a050dd67218cef06e9214e684885285ef33bc72182f6905f342441745ab9a1216aa192ccef06491c266778e430e111ac66778e430d611afe67786be958f33bc7218ac68be333bc72185f085a333bc16845c99c86172233bce4319de19da3b2ce430ec9002e721800b1c9e3992276cdb509d915466da85509c0734247b44e019c8639326ffce431c9537f66848f6a9bf7180c2f787809bf31d845818a8311fa16a26fbc2f515f137d60b485ef0a1937ce028879898932fcc3f28c490bad0e061c085ac92ab212c4aa4df182be1e726b5c03f1ad537be0b485ef0a0504d6159813519a929b653689909bdb05bc3ce4deb893624fa6f4c5c71ccd379e06082509bcb180c6ed8b6e9bc71c1c5f24de197e614fc10c83e09bbf3a2472986ce9a8b376c6a24ddd960a1d545784ddb970202745f84dd98c4634926ebcb410b2e2bba39cc739064d37560c087bc9ba7011c6e64dd197e62e0c3c04dcf98b60d926e6c15f1a8f160c0e2440b82c2351a1e0c3c1134a102a6e5c30d0879372609f80c50519371e44e88e49b8b01fc0268c6e9b870e9447b44c7898e0d120e6c0c3017e07326e0c8d116ed05c60b88dbf82ae1e726dec58306c9199633280ba9b772fcc4d28cd09b7305a46a34db798be3cd26dad05b0c4a4172395ce770e550a662f68bf30c0618046618786852b0a6414a828c915f057c4574b5597d639a473a8b54986f142c61b85069b6701241464da38c362eea569c9892009244648589110515237e5f985ef08fa14240b083e0836306dc0d888df15a615d46d14db197e6186c29e44238846170a61fc4a5187d36be3b0876c9b4b12946d2491d834e24726d6c8450639369e1468043182936960218370984f110461384429b4717b4177850a9b43115c1de840e850f39f41438e7e9b3f17bc1284d8f97ce02642528b4a84a705a41294d898bde2732129c2a304a520e625288389b0f0a2c43087b09ae305840aa4d6f968e2fc21a8c35119df35bc06a8d7099d339747388d3e98e333847a049cd8aee2732629c1691a0530e630d83bd0be611f25ddc649079e274a5bbcbf1148e170a561c09f013a1e8a148c311052125b63b48796884306a40d584209267069c0d28420925b00bc014836a90772f9c496812d10760fb2496cadb0086199c413828c9077199c413483997e20bbc58e482785d61ba461b850a8f0b02ac6c7470188b2287441d46b3851a0bb423845f997ce04b46b0458d8c462eea1c3c04d1ac1023e18886231779012e6c88a831b1231c459b838718f226944de84b1037a2bcc5f3858501aa1aac164829b17e22cdc0698c2912861df429a8beb0556188c05a8639009624cc496858d099a1c046c3843900b21aca025cbeb016a188c02580cf17e203541778d43011e33e41b2836717a611cc34585f91b391ace189896e8bf313344b64387966e36241c381bd15e6161406a8c7105161aac164829b08ee2f9c069804b146e0c54266893312862fac31180b5011e36745e9408f97d6188c5f6804b002e05840be808f0f0a14e433c8be4811f2fac0be862317da1df429a82ab17ca023c0e2438797ce36246388d9101aa0a740c78b3717da1d84579877d1876226c401901d15062a3423b8e431b2a0e1c5f58623016a16140698ce9099a31841868bd302c21bca1c3c0d51ae20b4435d82dd1c9a0e1c5f6889b17d602d43118e690556225c45186e10b0a1d847498f8717e23dc45f38d8501a603446148aa11f5e33a46888701064a133479086af19de392c730880d1cea0b6c5aa88131d420d4c67085f917f6011c6ce8bd302c207140478c388bf32fac05a86231cd2098c2c284f71fda17e46848e530b8e396c7388e871d3a0c9c7948f430d6620547b588271efe3e4c41c873716ee311410a826b10ea411c0c08ac30f8626241188ccb0e423e9a5bbcbeb016a30e4139828505c62ddc6294d9d85c60c341b380ef0871366e7a4868b1e95366605a8c609b2f0c9c7438e9c9b273d2434c8f4a9b2324245f6447781aa129c23b83149b1f117c3fb4d8d87760a126c0c3bd1b01362e05d8bc498c3318421c4d89952e24245f64d878c723602630cc610875360e5f38adb0206129c5714d8188ae2a9421f80ab051935fe0af85029afb101403c840c907f05f44004327907e0c9a18ec83f06390d4e41f835285b720fc16d4d7b8bfe05a42814d79862213ca4cacbe7017626526bbcbf1170a19626bac28502be35d241dc83b051935d633384da98e3065454c8c709ae715d42b54d6d862625ca6b5c0dd00ba1e626b4c3110e2a02e428e4d6794ce07ba6b2c5e9058d358e1f0847c9ac32f9c020885c9abf)))) (q (q (q (ReplayFast.packedGroup 6 0x1f1e4fa8a610f8d0b5e5f38cf917e1004e009801505ad1c360c9819718a90dee548870c85b70b6c1bd44ed85b6204a1a7c4ed069d20be6fe882e9c0337f47bf43198632380216ec2dd1c010d4e75183529bff38dc6ff46ed8dda2fb2674cce917d9398e75e8bf0986730cc5f847198e322fb22d7c5af17e5377e5978e6290e3266c4384c3998722fca6d1c2151b452e2637a8b889b93113431183b9097a02b41888444992f064c64b4c0b98162f9a4e0c01f1381286e010801d143518fe0d0857714b9160631f858095032a04735403781a200da6a9c0cf1aa533761dd8cdc87530ea46ef4845810237220fbc041025a07dc02b807c863b211418e4ee7910213822a1c5430a8a0fb2572ca4715c91c9e5cb872717f93b963b08ce89dc72e5c5a24bc9825a2f22350c5f31a051a5e35086969dc302443ff4edf8d5e04cc2d649f793ee403a76ec3ed02413b6e15587a69ad70ce46b540a3833a224a046c0a30119067e0cf819d05092b1e563831c91db23b417a4d6b833e35aa76cc09b01993aee4878aee90ff226c43f4e3984d201c41384bb3976638e2674c89b0a690ea675d8ce8864f0ea432842f785ee0c9a4acca5f12b1337e5318cde9daf2e5c42e47c78f8e2faa76ac5c90d8d211638485c710893b4e5238905147d30465df8bc502120a3405880510509249e2fc845683c7249c0f141c9839630440e44ced99da37fa701cf551c053b4618682849d9f19cc3c64ecd8dc21e32765c3ed182d3b265f982d31c7936a64ab8da89d8b04c47624ec78dee334a762ce0508e13aee75d8e869b570c1c1464da99c0a142a09ecdab027a36a2747c4c91d1d3b0e48c8917198d30ce4678a1d16ed142e2858c330a093b065218a5b147d3afe105828c9d7b1b345118b488bcf180c2f686588b0316042f3849d055a0b1a75dc7411cd122be0ce88ae9d7302d415b80da9a7f34fc5f5406580ca03ea75bc90f197939b64878cbc98bf208c412879e8e33227438c41f583ea39b24c1cf491e96262c4c14bc39c06317c5e14eb580762f9a759c6291a213ac66ef85c71d0d3abe06a85349d5b291c4828a389d57115422e8bfc9d5302944ef4d47808e351a704cbf30c2e3822750cbe70a620c7c1144df59d420d4a0e2cdf517e6160c5f68b4117ce0a8c023890f1d5205a40e2876715de2a6454b8637186e1ba431483ed1a86012c1144ea98ec232f2348c45f0d213a9e4648284960328645108b009beb2d042c18def17da1d844878cbc9b3f199c6fa4c6f82d2367a5acc617050a0f845ac404f809e31ba71ace351bfd0dce1b98366997b2bcc65e8aee9d1f0f5c7474ea58156117c21d45af8be616ba2d9c5b31c593a7e2c18df49d3b3d4c7014e9b81aa34421b9c37306c9169e10a861b0b4d3a66523862906292f767208bdd06cd00d601a828c87530ea46914e978432086c1424e9580e202040a04e91899a120c51f432987260ca2747c0b108713a36622826a8e8f05e43a34e858b92397254dca9b15e53a0e4508cc89bab17243674d939f363e744f6869090a721446c988528e033cac79e469194461c020dec1bd0d2109b66ea826c9d033e3c73dcf531c063dea12dc25b04ba10e273cce2b1c5a083415c8e129bbf39746ef4e55864e397474e8ddf9cce31ac7388dde9b233a741934c1b8b923974738408d811a1e6a609c3090871095632882548b4f2a342d349db921e3642496c5fb17f91e8618487a091c717bc0b485830a0520f62c18dee8ceb2fac05a8beb1a460acc13542cf91361f2a114cadb17ce01044ed8b4a82970b3c2a7855f0b2616242b0855d121e052c4718c1b04510b3e5f38561054605a40a9422997ce38bc30b8c371a7a300c2f785110a6214b416785030cea128c609847717fa0a7c41e8e3f125a08a43cc8e548ceb0d9c33a803d07c2356260dcbe717da1574487855f11c638bc30b854f168239e446c8a85150e18a451c84a706ce00f46f0881091c72d045f68be7121e2fcc73c854f0abe1c2c2b08c37127e0a8c53f8477009e20f2167c52d17ce1c2c2668ac9028a28dc16780d5107a0a7c471450f8552114a0a5cb410aba157c5f38bed1836153c61b850f029639ec2f78e4f05fa140c25380d5059e0d9c41e803d0446395264cc6e111362f945f58c45016a09aa60dc90f1cf223645f98a85150e38bc41dc62905f9052e5a08bed17e6243c73c8a5f17ce153c2af870b0b2630dc2988e7b184218ac72782ff05a6129c06a8b1b059e20f441d8beb18360a7c1548c990296255a73dcbe71bd539e654188d89ce71a943e04e6f845208b42814e6d8542071a735c733197139960558c16911b0174068888c9cc72a344b6c75517f11c9e15a81208e1b1c34393896c915f087445746d58daa0a1272cc0010c5100de01e80369caf02d406d4e5598060f844e94e518c5228e2727ca5f121e28fa69ec2a9095a34f2726c7310e1d300e2f78c0299bf291c4828a4097272e4c5c68bfe8ddb1bb438d46db8db6337a725c49d058d39265468bab0cb9391e3178a3e9c8b23146124e43941e2d22720c49b06cd38fe5f3870b0dce04ec1f64e3d97e62e143c04e3b920a2be2230c73108c138e645187909c672fb43aa87a68f172e643c54e3182c21e7246ec8dd118138be1e7849b12292fe647e8bf89c531cbc3cb43e5879e0f925cfcb9f17fd389e5f687550f4d) (ReplayFast.packedGroup 6 0x2a543cb4ecd80c63b340904f658eaa074c7b48f6b0c8618f45f38803111a29ec7b24f6b8b3e3dac0e981ab03523be45f34f6b8ad615d27b4cbe71ed2200c446863d0c86074c6508f649ed317bc0e9859f1ed226947b5856b0ae93dae5c08b750c4a06ac0d48f6b07c2177a7b5c21b0da93da62cf8f69035606a440881d304361b527b4c56b0ae93d9e068879890cf025c4334f6580c6167c26487151ad20a4436a831f1dd9371e37a8dc6867f0f3419f4f0b934a3c2a418c5ab106115e631e85789ec70684453c8a703e1370653a82848c2b26645c58a0d1b81133e30a84cf06893d765c2841e9c4b0c1414641d383a60cba310ccd31c49131e31084c683a7074c7ae8f5117cd3d865f98f5f970a33527aec7551005093e328824f05193d163118f449eb72eac3424d71842235c27a2c3111ab53cc614286791ae1018605980610509390e5f98a8d0ef1074e3aa81d2991f2fcc5c08e4283a7074c5f98beb1e8a323c5468778991f167c26480631e620c445f38a1507da016c055889b1d5e323a7a2cbeb0e313c9615b8bea999f2fcc667467b82fe19ea28fc13701ea147a668cbf319a13a061608e811f453b7605f82489d2b18a406f4d738dc2347a149c293049132b657f8af8917f3a54146405b851a0e9402d839086bf1bdc656435794c61bd43ba41d3917e2f9c0e980d51ea22fac44d892283a735cc0e98f450aca20420e9c8bf17ce354c26480630b3e3cc4171888d17ea3a5c1428e3102da3b741f681d3191e0a5c1ab80ab1b4e0a341af807c97eb06ac7924363910a2fd21abc35506ae2b6a14bc36106c62b6a149c29705260a327abca47120a28fa7aacbeb056e3cea6b4c6171ad13d4e37c86f70c52046466987b09ea3018c15b8f26912b22543c6417582ea19ea7a6c0970205093e04b824e9943243c65048bf9e9a19246b986f5117d184e3098bfc9e9f185c55b4f4d970e35cc4d489a3134e1d4c2f78f4717d61c6245fc8bf10213d1e10a861b08f93d1610c821b0ef53cfe15580fa9e772fac30c817f04d134f644287a6917f085445f89228dc715f437145798af234f26b1c61b1ac535ce3aa8d729e47291c3068e909dbb3cc476e4d739e462f9c1978d729e73059c31d80c50a113cde0d4821902f638c2148c61705213cc607a8117072134860958d209ae722342cf8d531ae53c8e7918f3101aa2f9c44682e31aa60a14063812b0156323a799c1750a62277a46bc27911ad3cc67918f31113614d2798cbef17d62f9c0318f2680a72f9c5e982850112014c5d88f2f87da1b9a796cbd317913c9e2648e569e473c8c4d28b869e473c8c5f34d7385c635cc792c1a905093c8e1e7849b068619244c948d782ce18ea030c06111ad37de5818a7b1bed3c7e54989ca99ab1e1c6618780990304ac66a498b81a60adc05a898589822f1240bc7a719021e323a5cf351042205c7a48f4b13163d044c28ce10e963a1e7438352848b0914115847c9e3b011c24d80fc9e373d5c4174d239b5a1d046914f1797e6185c23e47099a461c2478b4f198e4a3c8278bc7411b593c564688dee95372a6c5774f138546054a788ca330a690cfe19f87a09e1f3b0c65e498190be116c2d947eb93021faa786c89b05561e32725c3371c5d32ae0d686448fbf106c3ef86ea976b1a9465586ea8f2329845da88ab0f212abe1518aae9c8721dc3c045fb910e1e321a7c5fb1c950c8e1a783229297241457941d792961a940eb4cdf8dea337a6b2c0ab024930ce30d83e10bbd144e21a85128297052c2bb8dee8bd730cc731828e884b10942f5483f843a20fa624c603170a31222d8cbeb113616c2626c2151899110e18989e3088532ae3ef87c088b31b34721438188b20e021c6cfa30719264e0698caa930f338c7a047ff843e1ffa425c2ab16c917ae352896e8bcb0ab46b245b197d61ca442585b08b3310944c386a5137d0ebe3af899282970ebc0a58bed0bca166222ac5eb08a931fe63f85a28bcb37e470445998bca052c47d8bed0b322c0c3b08ead15f21be437b867c9e172e047794f098e6a21243e287d5051d38460d28e1089e317cc1de84f083af075c3e14bcd8c362f320a5c14b0bc91d1e5f5861b043a1d1a36cc75f0db20a2a438ca5f184218ac43b887105151b66355889b0db13bb60678eec9e0f02ec14648f38df21bdc31488f3119630926f5c3371bd53c1606a8d14905b25544164f039702144a635cbed1abe33a21f1c6171bc20f8a2d8c5a318fe16c23ebcc6b1b211f563ea87d717fd3c0635787c29dff2a14438422f854608bc38e4efd85a21af277dcf571c013afe0c088089d6f011c24d80fa8bcb2d045f687611d6d11562f28b968703117c22a8ebe86fb0df41c043af8aba0eba77ccd530da93bde3af871a9deb04fc181843a9d8b0c5c7624d5f8dee18a43af8d5e9de729f42894ef1854224d2777ca5f1a713bb6058812484972b8c1254eeb80b201f2758ce531cb61b1c7584ee9854609140a94ec591aa18a275ecf951f4d29b64508a6d0d5a239c3de81e50dd93a8e02b86669cd7130471bc0b5182d17662f785d89bfb1bdc5724d239ca61ac46d68de9158d0ff610f83fc842f2ed410b4cf9825604bc0968ec498ab291c5bb8c7d0f490ebe5f68761168239b441e43279a460ebc19343fd97d60adc1fe45b38b6638aa4facbaf14e5204e7158e131c59)) (q (ReplayFast.packedGroup 6 0xc5406a8f7f0b9e1744126828501620222126cbed0c922fc44d283150dee173c15880c7122218a425f8e910f0a093211dc0b10f35064e5f686f90dee21dc4d285cf0b8a0ac406386290102232c133414f97da19245f889a517ce34cc18a86f701aa1be4023857d0b8a17440d3823b0afa19245f381930e16069c5f889a51a660c5406a8a5914de173c2de85c50c7a190c48584bf1d22053c4858bed0dee035437c8be717e234cc5c289a5008e21dc4658b750f6235dc49c809f016a042c5f581030ec23c320a7c50b1a56053c09d828d01561d4421f8e3f0542114a11dc75f107a0ebc6af8ec50302303411d83f317ce0aac4428103029602ec08a83ec87e72f943c641938c922fc44d28be71a660c5406a81a717da29645c280470b9e16f42e288fb1dde3a440c988c50b861e146fc857083272fb447d8bf114261bdc06a8eef17ce2dac3af8df90ae204ac3a88bbf1ae6040a05cc64917da3e8c5f38f7f0b9e16f42e285d1017206640cb8f9f0326065c0cc88fb17ce069c0688a6f14b21ae477788c51e463dbc2b8887711e2099c76b83f907e6042c5a546b9834e2f9c0688a590d7237e47d34f9f9f3e004c7d582850d72031c7918f6e8173192447d8bed1f462f9c7bf85cf0b7a17142e88013123a02e435c8d331dde284c74c8e9101aa0ac43ad843f179a0a145f5803b14de3c34085885c9f3f173c2de86491ed612942028d7d1f3d3eae2e88013089a3e627d3c50b0aee140c05f84569daf0c4c4738c608ae315dc23840b99efe17445f38013123a2fb42de85c50c7a190c226844b018e2f4c142829b0076296422b80b90dee1df47c282ab0ae23b5a05ccbe717da1d7c05c4fa397ce2fb47bf85cf0b7a17142e8863d0c8626944dd89bd17e21ae43af844d0896031c0098bd3123a0a1414d803b14b2115c05cc0b917ca21ac3c682ab10ba02ec2b88b968173060405c83af0a153e865f68ce90a6a2fac3708be5016a029c13740138162004a7cfc0931f33031c1424b6194ce2d847c64bdb97062f6a5ecc70516e92706145843517b220947c0428393820a0c1448bfc875f0a2c43b8713075d2f6e4d88bda9f2f227c2284f8d9f1a2fb27c8c7310c193e363af88029f172f9c15180410e393dfe7bf82e2961f03545878be69f13225c45186ea88471bac2114f858efa2fec15580ba9f072fb429a8edb0dc2226c5f580ad0e3a01dc1374f818e620eba7bfc5cf002e005420a88c89efb05a43344f7991f6270a090c12117e53db64d28f6d17e53dde15586f09cef186c5de4cc199822bc272dcbe7094a162a3a8c07900da10fa203cbf10ea2101a4ecce5b16aa39dc4ec4f7583021cd41344f6f803e00640558457087d3d1652f890f11de25a277cc2ab0f4d033622680ab02560332766c2ef081d3ac6311844495a3199c146865115a139962c28b0b0395390e25e8de98622356233bceb700ea3c721d4cbe7008e162c49542938bea0a4a17bc3510d76388471a8e5d0cee0ea417b4dd9861a37626f3c623016638445ad4d4b861a163268bc5f51399323e5f989a50f01264e24c8992980f027c0498b4897df04ac7324ac79cd22b1a4fbc9f720192f0604881a89773365455086be934f199c4e648f5990a269430b87e48dfb2fc44d388f4823b02dc37e811c95cb031405c826a95672fcc5e04495892a2ee249ac935017636ca340cbf313621a02459c4570d71224621f882d899a25a23bcc0a5018209aa39cc2a315651c9e4bd8b2b12dd17de5f3809d05461bc22e4c315147e15ce48586288aaf058c6f381ce873b08545f58c8c85ef0d4435d8e211c6a1af42e48eb11ca61ac417b8de90e710aa648e857d0ad5074e5f989a51ec1016e02d832e8243186423e40618cce0c14293405b97ce0184090805b17de018c79340619df22fcc5f58061151a1de2030c2a90aea3be45f9812100b62fbc0318061134a074c2cf8315094e2f9c1b7839306fe036c50a80ab1b4d0aa6030805b1df22fcc47d8a12853f059c298850480b715d43aa8be70df21bdc06a81211df22fcc4d281d3191e30dc297852d0a620fb414f806117ce048477c86f917e6269437b857503a6323c61b85310a5e0fb42cf875501aa34e4266831100b50a7e38583a51a2a20b414f82a91a2d0cfe5f98b811edd04863aa8be7067e074c2ba870b07320e4c2cf8ef90dea04841ce8beb0ca22fac7a28667015a21d4459439d97e62a343bc433f80c21bd477c8bf3134a3ab2090c6f50eee17dc5f5406197ce3be45f9812100c22fbc2618f51069e034c5df8beb1a960cfc5468778867f04b4031859f0622199c50a88650a4e0e441f6861d073a2e5a0d5c8fb15c901865f381ab1df2074c7218beb1ae20cfc03043a191ae093a0d5c77703550d3e2b9864105520d3a0d5c1210bee2faa0d4c169180d016e416805a82431bd45f387551df2130c03180d503a6167c7ba8891024215d42b58c370c82191c295852f0a6214b418f87271d9a305c24982ab00de0a341d0831107210486261806301aa06ac0d485670aae30dc295852f0a6214b41f68121056a0af417c8cfc9eeb3be44d28bf29edf21dc3c04f5b97e610d47ad4f6d935226947a34f6582c218ea77ccbe71df134a669485029df33d940e98575111a300c77c408d811a0a127b5c9991ddd20b668a82ab1d99023674b8bd301191c5e38b882c9ed3) (ReplayFast.packedGroup 6 0x35405c82f30b7a18f4321812b025e0fb40638267050a041c349820310d605940e4414f813a2d2a089c381020628a45128a27094e2fb45f386f701aa1be435c80b905e63dfc2e785bd0ba22e141ff80470a322fb41c08be70206291c0238a29144a289c25386f701aa1be435c80b905e6173c2de85c50ba2053c0d3833b0e7621bc7b38355025621c41f681130216064c1338939144611721aacbe7008e2b6a0a7c103094e2fb41c08be70df208ec7bf85cf0b7a17142e8814f0a961fd4045891d050a0574158879d07f20d522a5cf7f17ce031c6a982848a331e8c04f86cd17d22d2c0a7891d025621c419d819310de3d9c34c8113021624e4279445d8d3213ca1aac5190a11053e5f380d51efe173c2e88be916960a1409580c682072fb41c086f701aa08ec05c82f31efe173c2e8814f134a2e141ff8d770b86027c5f486dd1efe173c1c080d50ba22fb40a789a501720bcc1ff8d77013e2fa448e8b850b862f9c37b86f90b7a171431e864300761d4422e87b10c6a3b1443b8103172e162429b85250a4e0604189854b075d040e5f3810316960a847558589040614dc2da83548f63117c08d828d14b20cea3a8c38117ce00ec7bf823b0b9e03542e8814f134a02e417983ff1aee027c5f4891d0b7a17143f880f504ce0a8c1f746dd850a0ac406389111d221e12133cbed17ce1bdc37c863510ee099c1d78d5f030230345f280bd018221ac0e443ff934a2fb41c086f517ce1bdc06a86f9047602e41798f7f0b9e17142e88013154a0ffc1fd83f7169604ac1f680c70c720a1443b803b0d26099c07d875f1a3d053e5f6838117ce1bdc11d8f7f0b9e17445f88013029e3dfc2e88bed07022f9c37a823b17e2004c48e85cf0b8a2a9406a803b0d2621ac32a82ab0ec21e320a7c14f050a3eac15887f7178e2444748465597ce02ec32a4693954a2f9c370889b17ca2fac0bb83ed021201441468d8e8703192436e87b1094e2f9c5f6877d1efe17142e88a47008e1d445c289a50d2602e41798bed0efa0aac5f380470e3a027c3d18bfb04763dfc2e785c50ba218f43218f85179e0e043f880f5132a2f4c06387611f051ec65f886928dbb0c544d286dd17e11d4648e85630ec6033c39d8fa107da19ca389c6af12d11b7605c82ee8ab31be437b85588d272f9c02380b905d215f47bf85d1002624743be8f8505563ddc04c87508cab0fb442e4559886a0a2c25886ca867b02645a5423b8c9226c452f8bed04761724349865510d602e42de833d0c9226c452f8bed047617242538be7008e19544358f7f0b8a174406a8c2917a60abc5ef80f9018e20d404f807701061b74606433d894e2f9c023857d067a129c5f380470afa0bcc3148a2910e621c456d433d855e0cf4494873b132908ee349857d0caa19245f38bed184226c405c82f31efe173c2de85c50ba218f4321819503321d6c29a8eaf0f1a0aac4e08559094e313c5f88d770da221c443b89b105e6129c6278d77013e2fc41a682b1008e2f2c11d8997123a0a140888f668ab31d6c757819917ce011c2be8ecf10e215646af8d1c8d27195432486b917da308452f89b101720bcc2de85c51dde139c47d8775149a29145f884a70c56035440381990eb61e34155888113821ec45c1819310ee0ebc3898ba71736137c0c084e1162213cc55883130d25201e06a88fb17ce0bcc31488730aee0bb431a83ed013a2d2a3d8cbe70b7a15dc176863507da215c3a846558c922f9c35c8bed14be26c405c82f31efe16f43708c9511361ec45e986551dde139c47d8775149a29145f884a71ac223ec4518897192a2f9c4d88807101215dc176863507da02745a54d618c5221cc2bb82ed0c6a0fb404e8b4a8cab19243708bed192a226c3d88be701723dfc2e785bd0b8a17446b08d65132e19526b2cbe7008e2f4c4d88adb094e393a6b0c64917ce011c7bf8bed0dc2325444d87b117a6297c4d885c9094e2b6c3248bed11361b844d88a5f0b92129c32a8be6900f1eb40f2880717b3137c5ec4997808e15f45f580f1069a1ffc48e82851ece042c4388ebf04d11956023857d017216f42e285d10c7a190c438865517b615661f6831f01ea1cec2ac852690e318d417583ec8f632fac5f3864914be26c45f685c50ba20ac406385c9025602a4253826f04d201dc0418b4b1112265a35cc6b917e22f9c7bf85cf0b8a17442648013097e003c0a78fab062211123a8c3ed1efe031c1468bd31ac11ae635c8751136239223a8c0b90b2a1c5409b8d6906222e1435c89b117ce0bcc2e785c50ba218f432184c9063e1d440558445142201e42268bed0b86129c0238761169603547c1475189923dfc5f68649018e0a3425f8059053a3bb47c68a670dea242c51b46b997ce3dfc2e785c509920c447478d590d710e0622e83808d73031c25fc77b1b8109362bb8d7e83272e0c43b8b74829f02ac0588f988173192405c891b17da053c5f88be70b9e16f42e285d1008e1ae415880c707e602ac12684a7097e1b8444d8c9504de064c7c146b997ce354c20a45718256359225fcbed10e22f9c095886907f2037c15784cd0ea203e21fccbe70256269406a86f70c522d2c43b88cb00f2099a1f9c15f05a9053e05c8be70b9e16f42e884a5029e0264226840e829f031c009841481732f9c0a780b91809053e41e814f0c922fc44d28be71a66))) (q (q (ReplayFast.packedGroup 6 0x1d5438c4d6f8fd237cc1064663813e02746b786629537243c3a68b3715351dbe2c5876f11ed150e2a18b969f4f0a2c4738d869f4b19f446c479395061e4a6c7cbe70256363a7d1ca5f1f4326647694f9f8bda2fca7cccb371c353e1630b83bd15493e0e1de87809f032fcc4ce833e9eff0d2c52c479397061e4a70dc67d1c353de624c833c9ed318e42854f478b2e2854319817507da3c8e02b81089e3f0cdc1544f1d8696329a78acdf105093c360f98165039d19a617286689e072fcc4d2833e9dff15f4023873a8173194405c4d79862635e2777cbf30bda0482746c7a3013e03ea4bac61918e516a648785a8900f16142ba88069017034c56d47f5951a2cbc577439b97e20ee43fa42699d1a09a2164c96912ea0b241cd880a9ddb0ee453c49938c920d0c4c94ee58dc214d276cc0ad1db11a9e5f98a830d4d3b864868efe9daf28dc51f80d5094e0cf2762c31109921112285c28d0cce142a074c0e101d2101275fc2f31e29264e1e289929d6f299c7bc4eab97e6192470441f1856e018c0f84e918aee18e219ecbe707da0cf41464495866e125245bc33b116d184e2588bf28c0f181c3094e4982ca07cc0e44b4797e62d1c71e485986222162722c1a114b938fe1888d1e9bfb2f9c5e98d14853f3544628829e9b8333ac17983669b7300fc05d485f8b8e217c5f546e58bde1b945f94c418026195a18cc3191c560b741738e07188238b2536ca6d17d9108e2118bf087a3320c1e841a3913a068a1c0c8fd070135fe0c88f809afb3c345f648f3933223ca5b9c99f1bf91ec610a8b728be31ec45f342f78be20bda212c1af0849358e6b18bf2845f08bc5f34d77934a3c0a1f1c3e317e527d64d889f48feb1fd45f841ab933206aa6b9cf4717e5359678e8be68dc70cbc37145e5895217925d9ceb717cd116622c8bf08bf717ec5f64b3b96762eca6b0cee517d9357e4cd8e4499772674724479397e61e4c65d87808f771eec5f546dd87961b72366c32b0d99033604c80cc98ff2fac63f87d08d3f0f5434f411d8dc2047230ac61517e1205e40b8bec94eb26ac78f421384263b821a3c34714e917662ec8bf28db7267c36d470d93761c3204dc09b080d34f600e8019041934be011801f0419347e311843a925f3c844974c91808e224a1e8c76b05ea1da408c8c9081472f9c05183d10509307e5f882e90892307a288c51109b5346e17981c499cb188c3194cdf97e2112460f80f508813156312861b1b7528a662a8bf08397142451481ca99ab0c1c2904ccf857e18e431a828f0c060782045cbe70256022c5a547058e0a1e1a3cdcd1b17d901ee03d8336891b0c1c0bb83ec80f70ce4199867912361234242847f17da242419c848b06662cdc3b088bd152e2a643118ccf016a2bcc2c28cbd19aa1b8444d8de317ca09cc6498123163e05dc03d879b04720ffa66acbed0c5214d2667cbed0ec2200a660c74d15e5324e05a8cf08de705a43794c4f95063742379c5830de5289e5138bf0987b2fb444287a698532fb43aa8d3c971f34f45f64b8b97162e3c5ff4bb197622fc2611ccd517e51d4e5f687531a7930062be8047094a032419780bb180a0b8448e4bb18be608545f8809d080a10245d8811b049d2fe659b8bf897d3221406a877c97bf17fc1728f7c9637149c61e85228013228c0044ab180ee01b4135450b85da142a51dc1690bfe34046dc4a2f97061e4a514c033145d202e4058368914b2fc417788a4944f0b842024a2592ae136a163c641058d215e0958856852b0a540b1824893ab1aac59b84d6938315f461149979332337a039c08100e609d235cca8d0d7124e637a8a6701bd21c65978c771d75201e6608af28feb026c226840885b30c3416c470381aa2b5a099c1330e051ec606b8b33050910365418ddc809f35f4027840c8ea32fcc4d88ccf197e2c6a3a7cb81191d1b7604987fe8d9b0c2c16c4305860a343235ccb2f121e324a349c01700220f8430d84388d0713342608a3a8cc32c0c34145d19c6a1dcc67645bd8ec62fb22dacd2f0a39155e2c48593172d152e3128baf0fcd10f618988ef0879146609884b9024513763a78f6880c30184146445d882a38fa1ffc28d05d611c21fcc52f104d0ece5f38043025a03f21d5c17717890bde17b8d9087030b4c5858ce686ab133452f843e864f05ac17182d482eb0a34333817484cf297c26e423b9f4a0b020c9cbe705c20ba45e9828d07da3002063c4a7062901761778d2a80a72964146403997a60a1402e81088027004c2de85d10326004c0298d890aee37bc09b8f7f0b7a17445f38f39012e0a34048891d1efe0064063823b06762f9c01c81690aee0a8c0e7802d1ecd08ee142809117cd064e0d48be6822709e413d832707560ecc14640539efe2f9c02980130b7a174406380971811014e0298be71aa61052029c0531aa62472029cbe71efe2f4c324811317ce011c2be80530ba2004c2de82a30aae3274146873b094e30b42e785c51a1e0c1c3f8405380262f9c1518f7f0b9e16f42e88019003a031c0298bd3034e0cec52c414f97da1d844014113802616f42e88be7022617440098be705462752089c661013e06a2081c2a319c9004e2bb8012817305fc15b827480270e045f380d50206129c0898bf1029e3dfc2e88bed07022f9c37a823b02262fc4009891d0b9e17145528103144e) (ReplayFast.packedGroup 6 0x4c4e980890c520ef45f888d5077a2fc42df8147011218a411883bd14ea2fc20a3c08901aa18a46a981eb11d21c342ba82f3028e30dc6948c03047e090c22e4231802602243148bad17d608545af8cc30c4a272c32b8bf083e70f3c4c541eb85462eb45f5821516be2d4402381eb081605a446b81f301aa0b5417982eb07da360a0f9c0890dee1be47ef41eb811218a438188d517e1066e09b850282e70a341f680510b5902265d682b117d6406404486dd082a2eac5d68beb00260ef431286571a1a2cbc6618b5f0ed2243c57c829918a62e945cc87fd1f3a2c1c4b984cd098228fc522879b0a9102265f880d50c4a2eb45d58b5f0dea1da41588199032a2fac661857702e603545d68beb016a087c1eb808882e707ac0b983e1111905ce5f582b7016a243c11881f302e62b940b28279033508c615b80b513162f142668ac91a7222340238415202107ae6bf8731166207ac0ca8cc3033235fc0b58013056216fc1ea83e1123a0c6c28484150a2a15aa0f5c90f0a0e2be4370878d05f6098c0f582310a92368c760450782d615dc5f580b5121e2be455687830a0e069c39c4507850a141c26684c11a7228fc525841505c624fa283c693178a038c5728506a0331da44384973816a3184189879b09c218bc4b94c13868e304a808ccf70509403e3b7816511510f664d283d895d72bac232479d85e623446f5416d8dea3ada0acc15902da1e72459cbf1077a22ca783c2e90afa3c1a33fc6170cfd31960b3865118c9373e6e78968a01b23ec2cc4e9d97e60b4c232480b90162f9a5e1cbc31d393b6613d844d1db12b760098adca0172fcc1e786490fc93a2e6ec8e8aa01300bc02685ac990b2fcc31e897c8b3b3214259cc7917e504865f985ef042a04820eecb3d17d612cc58a8bad0e6a21240ee89d70b3a2b121f2c017001e0f92802c5f31c053c5e4cc8e4e9c0711f400985de90a33a747018db710a134361a38d3a8b0f12b41568586914b2fc425288a498271324609430b861634320cbc197032a2fb43b086291f6917f65f985ef1e2d125e74b82c785c6238a152c5fd054a125c1635003866e19242b54671854619c2800c1810e6a3d3a7ffcbf308ca330c6dd4cb782ee14c429047cf8f9e322465b4ffb81aa14d27cecb2315fa2be2728ca99152e2bac728485b8982048a13fc85b04fe2faa50ccf9b14323e72623c3bd188d3fe65f9899d19a13afe2bb8ebe9fef0bac1464ff58bde35ca336cbeb0c3219b21a2c2bb06893eae0b18faa9fe704b452ec04102091e7e0d0857714b91a365f8868d0f3e0bcc0fe4d31825634c239dc0470afa126c19b873a838b046c0e24fef88821fc405b86250e3d3f9670c87731fc93fae4ec8df48b8b18942e2878e9fc71abc1c784d69d4714bc29883ed098204245df8ea29e8316242c98bfc9c2f133453380da8137115c04d828c8d9f385c367407197d602b4038826e9a770c2445d4cf58ec233d240cc8ef167a34ea40ac815103236dc7a04d818c2e360272ac35119da39545f68be71542381c7f14c13850a0f846094309899202d418486928d7b0d4435e4fe985e61e927f3c3cf1a1534fe69f8d90844f08ac11388a89fcb388471a4fe38ec2200c6ca8d8506e93f8608c8d389cab08547498e549fbf334c2e58aee9d1b01ec48a4dc5867630fa201cbf10b86292c74641179b8a0fb408b84029fbb26a41e787ec8653008c00e8328927b0084011801d0bda142a3b7c0fd0e761dba136c93d04d91ebe04f87ae9fb72d042cb87490f8124d607e858b12693a2e708828487cb2fcc32488bb07c939d641386509b0f18a417f42918b4a0a42654cb37121e2bca55fcec31951236e1978abe9187236c4618d869c5b2cdc7364ad99cea3a2a56acad515b22ffa330c9050cc10d9e581836692fb2fcc1de897c80e301c4040843e9c5731845f847dd9c5638b43ee87e317fd332659b8cc89bcb2e046f24d6f8fde35ba203cbf1077a17cc2034fd985c224fa51ec4a517e2129c4d28a3c880b180c6ed84049bef24146fb432988ae0ba41944e3b960638ea7ebc91b065e32f2623c617188d17562ea8bf286cf011c2c283669fab16142be8af49b9f07544b94847851e255436b88468c432cc431043679b9e0d9a1b6c39306d90d9e2c2804706cd289e5f8809d0be6289a7e9c90f12112a063b48a808f271e4c5f94fd1814a073a7e7c90f0fe93f360b48d4695df1d845988aee8817180c2f78c2286b722141ad840a9f6f17b47db4abf8aea2afa689c5850aea2bd23fec4a5008e1ff2548c5cb1a25118654884609bdb07142934c2f8bde30ba29dc90f1271056e0ad8dec8a6f05845b1431f863e14dc29d8b969f97180c4e64b6f97e2180c1778b6e9f9305dc2924fc792360cdc5b54fc58afa07cc2ed436d85d20db25b6c9a516d93df623a84a70b9136e61718f7c96b7188c5ad403f807e36e43ab81c69f8716242958b1a852b112414a84569f8318e47b48fbf80420cf27dec0d301aa28da636c161002e3a5c2f78c6c907320e45f84fbb877a115c222430f91421b8444d830f17d53ee614283e10f430b8c3d04fb78c2e177a7dac89b0a69175630b85d4949f069c19d8a4e9f671f440ee871e9f63255c2844fad97e629f46e84db38c0617fc2f78bf1134a308a6afca8f1abd283e0618db2940f1b5c5078a069f57085431d4df397da)) (q (ReplayFast.packedGroup 6 0x38fc03f8c5117e601e45de859d156e37242bb8bf301aa3a6c5e9832f05c6011c0fe8bdd159d37265df8b4b04ca292c1298e5108c93146628805f0b5a03445f34ae9815a00642ca88590c460c4465b8bf119b6115c6e4814f09923b147dd8c61077e243c5f9828500be0bfc5f380d50ae12b865748ae715c216a22eac9a50b3a1752548c9191522334a480c2d31211044e48081129cbb05f47684e4b97e60854408464f97ce12643274e3384f6199c73a492d8bea24b26ffc12d1e45310e2bb8c368cbf2fc408c865e90eb2fac05a8941188a21d21a8c3511c6a37fc62186bc848f2fb43b0871a8483090412380fa9c1718d41ff4e0185d620f26f9c2f306c936c6044877c9b23010c47b4d7f9b5a08346ea4d779daa365c52e8d5f8b8e2e62691ce3503f534366ea81fa99db17fc6814ce397e20ee44984ce18b2a2c6a66ccbeb11763d52661c0630f79283630b83111d1d01de03b808105051f7e50687d50fbd32ce1de8c4e8cdb08743364c6d877a185c74b90048b5f2fcc30b85ae98af0e9c6274c5187c2023a627c619042a40121a2c4cb0689309e5f98f37184b0f842fe4c09899a297c6c0430180c60c023f5c7eb12a92fd6324823e975b297c4d98a36975713345ac4ba594be40325ccce671ba91c7e5f5889b0e3d2e4626684c10ee92df62cb8f628a0b1424628850496e72fb4044853496df2fac73485c71ce23a1a5b6c9a51da52b763b0853495b33a5c4084a71921e29c2034c9a517e617bc7b6406580d20192168c2d11c6a37fc6218efc90371a4c7108dff1fca381c77e480f8d823a143b98e068ecb1d9440746c78d8e28bc406864d10350c963498324958f3d64700482f9eb220ba40acce310292ace6718f42955b338440a4a7599c23d0a1a9ce8906a529767448d9086330c6472f4a3d86323982005c31900150b7616e8e5e945f0b7473046c785ba002a1bac3750d8d1b061ba8e5c86a30d4436046bb86a21aea168c2d10d81230e6138fee8cc7230c145409b81362fc20c7c18f0cc5289e5f58ae51f9124464888fa693af3ed45f649cb88e63ee20ccc1991afd26de47d8b72886b2a3c21a498b834a382a4b9cadd1b6108fe1dc823e8e9f1d3c5f9435b85560d6a42bca2f17e510165c084048f432e145b74537842214da195c32b0f411efe1de8fb68ceb126c51e442590ae2f9a0c6cb910f7d062e5b68bf2831306b42124187831606340c481870ce9240e6278bf28a6714cc5f94471833a11c222ec45d17d91e0e5a08fe286530c0c19440dd81ba3dfa32bc00f18d917464818d5e8ab3361428a83510ab233b44428749096915661a886bb05ba3a4c3c187610e31145674983510d760b746ca8515154217442ac878305b637d432b837517aa381a486c86106ad1e0e2ac878291d3192472548d789823ae2407c80d101d1e0e16d87831be9212647e8908903737d416d480f9fd60b6a400ca830dd11e0e7308b548e67119c386ca970c511b663b08e2c8d631d5c0b481ce8d37105467b469385a21aea32bce611cba1caa2e4ca830d3513b674984ed0cae002c2ac85c9101a397c729869306a237cc67646939b2a0b445ea8cec8caf0b741a886ba859705fc165464d97d6399c3a08ad8820b04ac04c81048bbf0bac38545c99cd22fac00585c7101d15660058e61101914ce5468ab28a3f315c53f45159b2a2a84192451387da0412283ccd315f113c666c851f06c91376155881688e305ec40043218d620c8222ec8851c6511262668c16886b2434612441d8aee24742b544118dee18a46698c24880f085446b432784323022190cd23158d0c6e00a800d1d2e2f02081c10305460b560b1828d07da2972121c81b0fa108c6062863a836306c45f8408981122a347e941dd9c920fb2044cbe7011106c6224841c82b32f7c39c82848113090c044888d17e212941de8d53013a289c74b8bf5050a303c203815908ad022611887351136090c5f886f70df210d4044876105aa3ecc59e889b03ba275c42481b1051d0b561218bf1002613c2121c0130462090c5f389a5063608c46a989a5111a3c2c37b86f90a26180c2ba88ad05aa0ac439984dd064e0a1218dce4b01121cd444d8fb31e1615d437c86f70a262de45be8603086a3e5c59e831b0c5215cc46e8ec10ec23c2218dc89b033235fc3ad816b03ba14cc28442d58c52156400082f318060a1214cc19b039509e659e86d88487090c5498a950c51090e4d282430112180c5ba42438462004c10a861b0bbe0f541eb8d7717ce090c0448cb3167a08c439a889b042a2f9c46b86f70dea02d406a857504f22f9c00982150c36177c1eb83cf07aa1044693857517ce085446b8299003a0bac23842998e6a226c2668be707da0a340218adb094e2b242e4890b056235fc3ad82850642193412f810884f3094c13c86af024a2f5c1ff4279936e1ef2121c88d1e6108c604480d517d6186c118824317e21bdc37c89a517ce10d465982151aa609e42df83d516ea2e0414c80890dee1be421a8beb042a09e42df89a516ea2e041ea80130d960bcc0a342998c520ac46bf828502d60c8420a82d505d6194452c891c84f3004c2f785de84c7247478a424384620ef45f5861b042a310211fc4991d1908c65468fd2811302245f341eb8606046c21d41478296093420a82a88113022437b86f91fbe2eb45f582150c4a) (ReplayFast.packedGroup 6 0x17bc24083fe933f2fac5ea899e95e3160c6c78f688d3b2fcc1e7869d1d2e17f24c3cf35130e12c24cfc8ad17cd2246023858305c639021e9c3cf07a63d8221ec43d1121260e48d88fd0ff9258e0698dd492c3243c760495d81a22eac7de4941915e0f8243fc76110fd23962ce8f82912b0f3c1e987809013226c434819712011efe7958f3d17851d3e2f7829e890317bc6a841f983f2276a229c881112907e65f38a99152e18a422e88ac815b071c0fc8be703ea24ac1d480ad08a6120421f465997ce126c023807b201d175e62d8bf084ff39fc13f8e7c8373008c0108d9a835b06b40d78982836f06dc0dc89828bab006400d8d9a836b18cc0da45c9910a1d54357890f0c2e18cc0da8dd715322a5c31487b711c9170e3c38625022912c677d8f190c190f4605183af97e61ecc3d486ab101212c448142478f661aac1d7422f97e62a0c3a74227994608320ddc149023a06ea0e0c6250a4906d63aa88f9142a0fb408486e10f1906361788cd282e329340c64141877a115c0a040a3814617dc5f840a381462f9c0238171093608ba0b8c1b502e215f4722417197ce06d465380a30c2e011c0b88de0836b028c5f381b5111a0cd474b41b58382160c0da41c1921e1d546ee8d4d1cda2a144b18e94836b2f9c023822682e317240b88585044d05c6541890f15ee2bc44b089630c560f42051c6a51282065c3df8be70146243c02387a91ac203540e0867d1c5a15f40d085d5111a3914570833511b205c41458c9712ba28fc25381b482e31ecc65c40a38bee2f9c12387bf008e2e54357849b1ad62f2c7178617079e13040b880a317ce034c24d899f0482175a051cd61038228cc515867d01460bd41e888cb0aa6170c32c8691013e3e2a051c90f1bba0ccc5f3849b15e2161405141718666034c14e835f05e2067c58f80b702e2273a123c6f5048d23b664188ec98b7011c25282ef0ffa316c6de4c5191a60a123dfc7bf17e12f2e2cb8c50975b1bdc5d6499f95062f2a364c6c9133e2d2278ac629035531460d08c508e2f06bc0dc87168843108476ac5970aea400a453ce39114d0b2e08c82ca968f1da45a34e219daa3c22428c8511ef5348e7108d2282932fac5db81489de71b7425f4e899cd23c545f54e858ed21e325cfc4b117063bca5b7ce8516dd25161a1864912890a061408b9e898f190c263499d97e226747444f3381aa1e9a794cb030cfa2bc2656c75519593c8e799806093eb2e0c4fa499b930e3c8a306cf290c1910d64cd84349e2b3a1478a4b259d0a3b523f2c6170fc91836559860c935b26b47b04aff964a2bfc5794f5d965e31d2287c2ef116e143a42bcbf314fa215a7acc4150ad530e610a8c3899fb14c40bb86190a4123e606a8e26824f02a4095812690e703d408d8440836b2f9c44988b90509047e2538499147d01ce0398d2680931d847cc40319fea2fca014c02900822f9a016c8f910e500a6018890f036a00cc024802d005203543b385350dc202d408f41b5836a161467e8b3715e61d845f640318b06070a014c0290062070c2c14031805a01242d64029805200c42d64f55850a247439c4ad995b22fca7a6c667186d00d65f380470afa3bfc01a83689e8b26945ba43a382c63f42160c2c11f0e0e8a6d8cdb117d93d0e2f783a09e5b2d544ec8bd51ca53c8e77d87428faf1dcc74287731d263bf45ea87d71cd23c567388f098b8e365a77ece531aed1846308860517f93b762608e569da313342608d389d972f9c0958f4c9d8b1cfc7c38f8e9d1f35443594e8d97da1bd438d4e899eba2fc2137c6e1113609ba741c4570772111273ac089184505ce06881729cc315dc7244e5f965e3d12715c4cd14be02d40874def8042007c00c82ab110a093c5f34cc39236133423f8a3694eb3ca453a4c418d5e330a4a3cbf31d2e251a586c1a118c5110621d8c6708810a265f583a505122c3229ec3bd188214f26f4c09f0dcd212e425878c9bab130476549eb93e21d8426e89ea859f1d241674dc980262f9c19b8e2e86b33cac1ac4d998aee37ba6c8c4a50f4136361df8d8c9ab7031476e48c78b2e356a439c8c710e533f62bb8032808b06842be804498a315f48014c3f8c2e37a25eec3511fca381a599c49b1b212ba61778339187d2b1e18886230992366246ec0b51d89236e5f382a3008e160c3b7481b9c32206a307cd6f1ba9183677d8ac71b6e3cf22efc0b50055143e1268284897b15d41a044b58726177a1b5cb0d06d50a26056860f051209ba1a0c39305d60daa165c60d11ba0a2a03ac31119c201d4333859510b20b2c2648059096a0d047968be6896b0e441cc448991f6284c17f8e2a85972fb431182cb0ec2228455b8181199104d606a8bbf17cd01d65f687611006143c03a80d317cd01d6287861f00ea01fc25e807b015a1654188886510b23f0c09a812508a6017c32082f919fa2f9a03ac50f097a02b4311859510b20c4422282f9091212d428780ad097a0c443118445090e1654244885905f20b2c5f68761156e060403a88db004a16b459b8e82896b2ba45f68761096a0aac5994ae980be15c45f3450f95d22f742648bed0ec22f9c2ca885906223f0c1978c5101aa2efc09a82bb1a4e143c7824c5197ce1e9c1558d271bfa105c16c4bdd97da1d844014bbd85e628a2574cbe717da188c188859510b202b4574814f0992))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbd43b4876b122226bc7be81f282ab2fac235817f0c320c4c08a81dd02aa000400b8b4717e229c441d87b31aa905565f582b70c3205fc0d0859719b222ec05480af114e055461a41f385e624fa0eec75f0f521eac13341798146243c0d0857d008e15940ab889b0f19055e0228a5f055607745f889991c9e3ef425388850751028e0a7804514be165c0518179008a243c5d683d102ad05e65f5846b062629c20abca5f0eba250c2748a70829f01140a78a7b03e601145ed8bf3029e1b8c31e864302ae0c5c5f8815902f107ce5f58a8103e606842be8047065e011460281dd05e607c443f41f397e205641af88ed113614d20f8c6f910c210420eec885055612947bb8099125505e617e804482b33b1c4794157856e018c4468047065e167c2528c0506da27045a382e1072e0e540bc81f11ec633cc04c84690505053e0228bdb17e6053c5f88a7b121e2eb418b8157176e23bc52f889b0e6a250c59e8ac50cc6373c566884682af223448784a5008e23bc52f8beb02fe186415b8b47043a38e4565881909e62184145868b119a2dc20a7c04511aa0c5c41d40c58dea1bbc3a940b9966e26fa04dc96b196225ba022c0b90b2e031465c862302ae0d1404d817f022a34940228885056e2f9c50a859107da053c05c8cb9008a09145f38157013605fc2cb8623022a28541f689a50eee243c6928313110a23e43998ae11c6e1724416414f91f22fc405a8f470a3238dc2268099084e053c28040c5818a2fc405c80451972026c0bf86230b2e2f9c0ab80b5022a0adc0ee815917d237fa0eecbd5144d05661f68ed90519055e5c48044829f12a414140c5848a02e400989a50e660112056c3b900f629e2022c14f17ce09140568b83017232e43118a83018a08bc3c08bf118f22a9402240c582ae2f9c05c888d197202d415b8f51015a026c6ec817f0c46165c36188bb19b219ec08a831307a209d406283ed1ac229c406a8c9a82af055c65c8be71ea2091405c80b5056e011c2be80ad0342026c311859702b231e44d289bd13762fc4123875f094a31ac2b283691a4a289c26c831308ae0d5453841598172091400989030159055e1228df9015904d615b8ea2815b026c65c80b90aee188c1228be7026a1bd453381f3008e19d405680b9048a2f9c02384950ffa246c7e389bb16c102b65f889a51f8e18fc29d8013090e02b40ab4135813632e405c8597142a188c3198be7016a258c0ee8be7017205640238245013632e431186330b2e285405a8963056e06846ec8ca30ffa0bbc252891b1b7a13640ba8457013236447bb83c11dae1e042668135167107765f881dd048a26945c2809b197202e4311867b03422f9c009856508ca28042338a971ca218a46998ef909de351a0eec0b903422f9c2bb804703ea223404d8cb90c4618cc0ee82b702fe16442cb8a151bb20d1465389411176287c4578e0517a612e460841f394ce1bd4311863311f605b40f98a3713762d820acc09b1972188c05c863317ce165c50a80b512c606842bb81dd048a0ebc05c8cb902b22f9a1d7cbf116da3a6c43a409b95ee0f4c122809b19722f9c05c80b50afa22343a3866b121e2f9c02380b90afa32e47a880b5048a068404d8a7d1706188c472869b1f5a215c1d78ac1157a10f44b488b1145a2f3c3be474797e2062c7858e45066a3362335ccf501350f4e122809b17ce02e4009818b17e20f4c04d82450172004c42b8abd1f5a26f44dd8df687a715943fe409b97ce20e404d82451ffe022422e409b81362fc405c8be702b232e20f9cbf10342398424c83b913d5026e05c85771972188c1228be70136011c0f989391796126c19b83d3151a38f44d687470c7d07ce04d8245170a02e45f381a11cc232e40f98623056e02d44d289631ec239d4457866a8e8f26ac17a80ad102d07ce31183070a5e231a04dc0b917ce068473082450e8e07ca022c04703423ba4022809a815b02e43208647034202b249cc90f127102b615580ac8e8f1bd475b466b862a129c44683e1008e0684730890f0cd628da04dcfc501351a6e05c8be7111a091465c8b4705621d1c4a18b9e8cd713345e280cf0d362f4a0f9ccb917ce23ec1228fff134a291c62a808903e628e20acc1a10e7235c404e8bdf02b236345e9866a99732fac5ea8cb88e6738f4399845c99732f9c4564ca781722f9c023857d034209144d28dbb08ca18943cf8aed066e0cd42338a971ca218cc0ee8629094e055c76d8ee50ce637340678038962b207c58a4ca38aea0bbc6e287ee848b1fa45ea82448c1f183c6d6424581722fcc30b81a117ce22342be8bf31e2632441f082448bcb15ec2f241f18b3e0684779817903e12d1e36e84a5082a3f6414245dd97e60ef42ee4875899a38da3f7c8bb12e51fa6792887482af1e9c59c876b168d0556142815702a9089e3f487ef044d2bde3b08e8c9433008400f801917ce034c7bc47d58d1228643ea499f873207da448caef18ee35820fcc3cf077a14ec5f840b9933e07e45f980b917e20ef410a8eee817322440fc899f0bb2267c0fc8bf30c3618cc0908be70a762bdc4cf82b703f22fcc442875519461e9c06a8dff016a186c2e680b891232bdc44288909947267c0fc851697871d8459b8cbc9757037c37c8fe089fb1d8427e4af7915a2f9a448c75510e2389a3eac7d50fb50cce19988908903) (ReplayFast.packedGroup 6 0x3b245768ae70d520b2202dc0a901160adc0368005008a17244cc8a5f121e23bc5978fa31c9e3ef40938a4b0b06031400285c901520114446806d05fa31dc045805b023a1cc4387411d808a0adc340883b000222ec05a8f3a818b06840238e49182a256434581f71fee36f2054c005011601140368681128a397c35788d681470dec20f408b81161724002806d17d622b402dc045176e266402d866114ee256472f883b14be23bc72781d5086a2a3c4608a07138a271c1e8828e811701b402280050d0223a2036c0050b2e1724022899914be243c7de806d05fa2eb437c8ec9011605fc388861908d6045429883ed0145022e04580050b92243c022806d175a0bf437c8beb196a223461340a3886638da045c0050b920114051899900da243c5d682fd0df23b242ba808b05c617bc115408b800a223474b406d800a17240368beb026a00143248beb08421ec2036c5c9008a00144748a6880cb227c10b406383423b52002c8ad0b9201140318a630dea001406f8917018900163b08065000a17240228063132e0ccc023858309ba22a40af80d70cb101960fa8062800b17240228063132e126c53186f517d6371c44e86df03460abc2c180471b9a034c6b283a9126a04cc2458485163e0014351806512aa152c3dd406380c603540ab88ac80c7018c5f784c900c604ac02285c91332297c4878fbd033e243c02285c91332297c7de8063025601b40548c1708da025c5a5406d921e01142e4899914be3ef4031812b003e01b472f88ef165e3d744ac86af1b9e042408e86e102920eb2036c0a30b9201145f58a690b02243c4cc8a5f1f7a018c095806d0b92011452f8063121e26647de866b17dd01b6199849b0b0635946b5808b16960a84142806d02be05ec2388c17096e13147d88e050b6e16420cfce4f1496011c56d40b18bda3b32031c0450b9226640318f610162091c4cf40b18b920114031899908ca2fcc54b84670c52297c4878fbd1482292c058812d17a21df2058c5c9008a018c2328bf3152e2664233862914d2243c52f82fd1ff218947b08beb02fe199c292863116820c4c4b486af11ad018e02285c900c602c47a88e5f121e3d7435788d705fa2eb437c8fde816301142e4806317d60d7c0dd8583008e067c6418661152205ac45482ab01623ccc3318300833f018c4488bea8163028c058819e837701145f58bb70b92266472f8a5f121e23bc5978f5d0d5e25645038dcf036a160c02386990b4a047602285c9036a011c2c1899917d62edc52f88ef140e243c7de835f093623dc1b2847f05e606ec21a88e105ea18a408e85348b4b393c41d8a4b1be610d20dac5d11e29018e45688850c7e018c2d281b48cdb160c705463f8cda011452f890f0b9226647de863e8cdb2f545f5466b8b92011452f84c11f41198e370878c8cc3246448b835f195d18fe15b8ce51bfe0a3467e8a15062610cc5a087131d7118ce00f8fbe8bcb007c0108a191dad17265f885f68b87137c382459f975a3084169422b8456140a2bdc427064515464878a5f10e2321a28fcf8f035a39ea117c1fb045d06d630b81b48a0313dc27744e99fe213a227acf3510423c6455644ef9312210a274c989200d13667ca8fa889af3e4c41b44c79f263ea2005c00b101912a682386d2892b411c2a84469a0921b4a21ed04909e9109e824855083ff28dc0ff8a38824f34840934411803631921fece8517d90f4e50487de831f06540c741f583ea2fb21e8c8850e2d0ebe3648bf086eb166c263436d8fca2fca1abc74d17f106660ca819886ab18f42f2434b95ee2fb21a4cc3917e509a61348bea868b19b45f5432585c20dd2152c57b05490c2e10c898a860b266c4c342e186a21b0209ac0d3008a3fe431281350cf5049e6408127099a1c4a123c0451ff218941234255854605a404b825484eb221c5838794833f0b1c471819f0a3d099e048866e84ab08542f78254848f169479141bb97d62edc0dd424585ca22ea117c3251c6907d64428755102d07ce2d588328147028c36c40b98d5e02e20cece0706a1053e07881228147028c3c980448147028c6d180a3008a053c3248792829f01145f5814f033a07765f98baf1ff1067605188e882af2214713414f829e2fac022875101462fc41e284991229053e051834906962fc45f5804513ea251a051c0a3029e19844828761150a2a1c65e86290f7214d20a7c0a319ea028c022814f0dea0d5c4d789b31ded053e0ce815702fe0d1c03182b703ba0c140a78b7d02f235820eec157056e0674031817f0b2e01145f98b831362170c5be80a90992036a0abc76103ba1bdc37c8beb1136028c0b88045160624143ae867d198e218468c88f115f21ed459a8c7f0f8e055c39641dd9ac22faa0cec0450146067437c86f711f607747cc419d814623ec0228a5f175a0bfc0ee8bf3033a165c235853506261edc3dc84d6833b028c02288fb175a07746748bea82f31bd406a8d2082af291451f415597462522051c0a30db1053e0318beb056e053c5f5817f07f9053e1828beb029e05fc30c85a5033a0874453414f86160a12051c0450f2622340a785970342028c031815501460cbc0d0857d008e226c0cb8ec30ec2055c3c6415597d605fc30c82b7060a0c2c45d88a68147053c4468597008a297c4878bad02aa028c022890f175a297c0bc856515da)) (q (ReplayFast.packedGroup 6 0x2641f64105894a011c0828583076a217437885f91aea16cc1f58a508aff0bac1838dec89cb162c3ab418d8c5227ec06f8a050319131e25285ed05de303c6958da086530c7c3ca412789921c5433f866703020c0204cc1650a623aa40e14061865e15d4177812700c2165431286a70132199c51a84db0652025414641ad98e23dc47c38e19098e3a242bf81ad140616ac1c984e488031bc42fc840115e11e861d982410cd9147e28f81af0725131e7c381571bea31c477d85ab098e139639b8ccb0151131e7c3898d098e27b470e8f8f041a1392054cffd09ee02a23cac9df19c205dc7124519816a1462036c06d12a91e4e1a2828489df1be437b8c7709dd1e2e30d80b51e4e3dd4620477b8dea2d3a3bbcbf718ee3ab2360c9dd087a15ec360461d903e18723b6c6f90dee2afa3b5cb0b093d179e31a863705e6179a3b4cffd09ee1d42368c7530e6519665f886d101fa129c32c46c59f5e208418286c48ea706bc1d646c58b56263436247519f5e07cc75e86c48c7f160c096863f07d90b6e16d87468e4704b439147479f5e20544188737108211a4191842701162b4c665898d0c1a12ac79047339fda13dc396cf871ee23ebc1828a030b560e4c362c7370d890e4e7c38f7117e2263426383931b251cae08788be8e47010c1cc8eea8e2f10543ab42d9866a0b62389cb2b0cb512363338a35091a2c6a1d6cf710c1a147c2d583ac89b319146a484d90d4a2e8445587bc8a3f3dc43068a031ee22fc44c684c70a3e191214cc57702d20a644e647118bf23b5a2d9c12d02563da20aacbeb0b6605543ee46df8346386435f86de8e1f266451f47058dee1be416946ef924e23aa371cd95103638645dc86df8a822ae460d406189920c442ca8ab500c2318222dc31708b5150e40985b3119e3a946ac859d14510c062b88301177d13666a48ba10b91113675e8ec509b10f065f989a51ebd02662528bf3013211343d083c10f0d06e62368542836f208455681b9036e35bc5b7460f883618722eac91d02b509fe13f8e81037206dc2ea860e8db739ec2ea8dac8da726e459f8e1f1d010a1e6fa8286855f3c8428041b39ee208ec7c781b2850f261c14382ae801728f400546ab8d5628f2364cb251e122e6452e45d58372175470641b39ee206ca361ca61167513be7268fde89d313bc27486c28d8b21046658ad30d8711a404586c1884e0c8a33aca8d13b514061ac885086570f5419544e589ca39ea26bc6751a9e135a054cad309de02a20eacf7104763e3c2638ccb095206ce36181b303a912a6274850108d21b04191423b9e6a08ea054c4a9011602a2361cf7117e22da465581d59e6a0752360c42709ee022a35ac85907c11aa60018e1e8af7404c35443ad8e6e332c1d641bb9ca606ea1d6cad309de10f4045857a85b30f5416c419183220eb2355c81b0d26348a354d0170d6910f680a843c8117405404546a39e562aca234d01d08d112a680e84a889af20bc26b45ab8b56135a34dcf1b106519d6417883285c30b8439543a992ca0ea20ddc6750375179600c85e483f719d40fd461d969218720f8cc7703e11046011841086df0dbc6d34325864a2fca319c0190c651a6668686ce8cf73ce45f340639612018a229c45317d919d6117880e89eb37d43b284f48cd71abc2a94663966a1e422a9c6171812360422b84c90aa625a2330cdab1d0519665f88b951c2918fe1758d9e84db09bc136450795f6141a318c1771931141e59385068c3b37043d146059216383a2f1c745072108be11781a2817b2fac0bb8ae5017a09aa164c2c9063901965358064850f0a1c6cb40ab8d561c8a030c0ab00c117263ea872111321f122dbcf87089e26320fdcefd03f516465f985910f1d169668e8e828b2332fc3c340c597e60b4c062413d9b2a34f409e457f9df618340dc81b71cf23a222a5c6bb06a228bc170872b1bea183477d82c905ed03de30e80f68a830b8473844e59d12280a26ec6230ef605f455b44c58e6a2cf43e444b797d61b5c42687ba8963178c3028e02892b113c75e445b91aa09e2113c45b044d122e2c1882681371abc04d447f97e6176463d812088db15fc2818509026e1504146446b97d60a2c3978c7e886b0c4430b8528885715d47a64421964632b2113c85f044d0e4e7c785d51cf50dbe2ba832f05d60e4c1b7441f968611121fdcc2517e50f462e5876c875b065427543a98c5e259c44c87cc86cb0bcc62143539146225c390432596f21e2a180c6e118810bd63b08afd164e252a13fce5313da38746bf827f1896138a164c1b9036e39e2157cf351bea31c42588efb1b2e09fc59f42699d0e357c1a9424787f635ea11dc7bf1ef508ae59b874d0f9d085e43b8f44827b04f419041f782ee09a20eecb371506243c58284e4837706ec0ee8e2115720c920facb050e9a2bd20eecf09037507565b4823b13da214c42a41bb9cce39c45f58d97130235da0d1c6bb17b9067e5f989bb0ff1055e51e8b54826b0a146c68dca82670bb458e412787323692062cbf3175e031208ec4c117dd03165f989b10f1d02f605e84da81531254191408ba03a1b12036c7eb12fd018e524888f0f29016e2158630808b1d3471640058b92011402d86db14c61bd4002899900da001402d85c900c614ea036cbf308ca07740b68beb1ec23fe431285751f8e19d46928313121e) (ReplayFast.packedGroup 6 0x1404d8beb0066011c3b08d7d1136114c3c6888700fe15f419783410b2a3fec33190011ad20bec63f83ef0ede0f4c40f84ae821b283425f815f1111021633186ea80ff026c5f68beb0ec2226c7fd8ad717e101b62db851e80672fb43b0803301362fac44d878d00da026c5f58bed000a00cc3b0889b0f1a35844388bd5008e0aac0cb810d01362fac5f68005113600cc3b08b73121e1e346b0887112421abc5ea80d5149e011c15588070e6a0bec1aa885d078e04bc0988017034a222403f820f010a159430387e6821b2fc422d83fc80db2fcc58a843680cb05244cc8c7f0836207430e403380662fb40028b370ec20e1c48d8ffd1e6a026c5f5889b0e82399c2ac8f211c323a4c5ea834b03461e347038d851ac2250c0cb84531b2a28f415588871542011c17080d51d3a15046fa874b1b2e31c4501806501362fac5ea8047070e31742b48aae80cb39b427e89011fda10042c284f71ee2048426b804f0a3e185c1bb884108d20c8c213808b15a6332c7d7849b1e2228ac1db858b0142179c333857f0519013e59b87611d762fac44d8a5f00ca253c4cc81d300da11ac0f688e7080613cc63e8b8d04021e92019cbf1094a2fb459b8761070e246c04d8beb11361e346b08943032e03545f0810d17e22fb404d8beb008e226c3c682ab01aa21742528335067631740278032821b39b44808f9f15e100ce5f882ef094a2fb45ea804711361e346be8f7705ae024c48e8032809f2fb404d8beb17aa011c06a858b17c22fc41da83c7123a0ac44448083179e265405d8f070c5202145b8804f033e12c409d810d0bd2155c291438797da00147fe8f3501362fac3a08e670ab23c8470c8e9317aa243c1a581a31c0e36144a181971b2a28f455086e305c23a1c3a58d97070e3fb427b87fd17e211f41c38bed01362fac0cb894317aa1ff45f88e9d008e226c3b0878d05560ff223ec90108fa292c24d8faf1e2e1ccc7c3875288fb2fb45f58943032e1ff45f887611d3a160c6b080d5008e226c3c682ab17c2162c24043fd907a354c48f438797da001404d8beb1ac203545ea804711361d843c688870556114c0cb8943166e243c716875d198e19f4000819f0a0e01fc5f88b950232232c7708c97080619641898bd70c2e1fc43488a210c5e1a3a03fc047180a27041da83871cb601fa0e9cbeb113616c45da841a82433a4c6c2854a81372294090809b03a501c669d807086d72fb44428e2681372fb404d81210b4e3f4a17bc0d3130908865f688850ef9026e09088a503a615d43ca8bed069604845988761114a186c04d832f065639dc25a831304421e545f6834b013639dc1898575065e12d430d812116621d84452888508c20f0401b82f71a76190c31e807108fa14d43c585e118ee3d4c15982f31a59088602383471a7601c429a878b011231dc15d82b3117a11f42b3863d0bc20dac17984fb1ea6054c15583fc81371e544748121114a00c4487861b17da0d2c05a8b310ec2269454683c10cba02243cd8961146e16a444385490a6a133411086e10872395c189809a8ef322142308778806f069c01b4795914a048465d80308ef31df472c88ba8df700f40d38f6680e32fb444d84c9016a2fb4370826f17ca3c9c03880a70df5167e213832285ef186c5f687490fce30f4435821d043e18a418789b4831b2fb41a58b8513321e0454b84670f0e188c6398583008e1d841a083ed05ee0632261c59f1fa50bde5f6849b0986034c2c78ecf0dc2320212acbed000a38645508d951d260bdc69e825504190df624d80d306fa0da2394c8591d4d0c8674986ab1e5a37d430687d71b0a1afa090c3210e520c8445286d302411ca605a8623024219ce5f68761195216147e9890f0c422a5c54c804b0c52011c3be8d611a863b6c29a86730766162c37086670afe0fb40b2877903851b4e5f68999121e297c7de87611c5a3f4c54b8a990e0a18a40238edb0b161e82190c729024106ce7908f35140636547b881b3064204f4369479397da22143a48f328e5322945f68b85134a188c02387290f021d5c3c9891b066a0cdc7e3876108ce15a42af8a970a6218a46c38cc31db614d46e686e1016a1e523c9c8a50e521d5c5c28bed134a1e040238467152e18a43808cf70f251e565e98bc48a3f280c7c3851e8f2738441098f548eaf2e144d286210f011ca600987b0875702d45f686e107562f92382ca4b0936343a380ca4b09360c521cec39d1a391aa65f6889b0dc202d41878792878336c41e0462197da1c145fd443b97da0c5c31086f718510c3e5f6805f01a20c3a1c9cbed110a23645438a850c521df203fc91d1e0d01e60b284db01863992037c06f0fee01e403f8b4a80670a140af80331ae9071638087431cf506b631183070876071458d40a9835a34bc79a8c711ee23e1c501898709ae1cdc0548ccb131a1aa41c9469787da37a21afcbf106be291c4828761196a267437c86968cef19dc2c7c49b008e0cb46e1452b8b1e14ac26847158c8a1f6c739414f966e19142e48a650d1d02be3ff80af029d07a615f81e703d21abc05b89ce8d5b1ab46b345c98b9232242e487d50e521f04352864481572cdc05581e68d4f04ac24645318a623f2233fc6af0d5a27421b9c583134a011c1d9858b01fa199c098812f0a4e16842c7866d1c0a119c71e8a971d6618a41b9893705d6))) (q (q (ReplayFast.packedGroup 6 0x240c7f68aa100c63cd42ac8f211d2639a40ab86e31bea34fc55680a8809f018c5f68761009e028404d8bea8143013c0318bed0ec2026c5f680051b0a068c0278aa100c63cd43b080330ab23c8470c8e931cd2055c6fa8aad01420f3c01940a19f5e15442ce834b121e21c436c8ca91f9e3e1c6ca86e30a6a0c540ff8fed077a34fc44b88a304c227dc1108f711406183428f8e070b56332c1bb80a109d207547c7831d16d21a243ee409b90e233a2027cffd1542018c0238bed000a3cd43b080330ab23c8470c8e930696243c36c8ca91b2a36147f685850d5613dc0278bed000a0d2c0198d851b2a018c3b08ca90b0a1b642ce8aa1008e3cd42ac8f211d26186404d810d01363dc45f8806317da1b6427b834b006636143b08fed121e36542ce8ffd008e297c369873f1f7a05141e78032828b393c2538417085a33f40a28d7d0b161e820a2cbed000a206c55080631e6a15647908e191d2639a40ab86df1bea34fc1438aad14061d4473d8d271b3504361ea83cf016a01dc339810d113635f43c6883d0bde3544090404f97d6399c3268741113633a422989431afa065c36f8df50f1a0354480874b1b2e221c0778bf1009e3e1c1e78faf0da10486765882b024104367d78f8709ee206c7f68ffd1c3239a40ab86df1bea34fc55686d081370ef401940638066018c5f5809b021a018c5f58bed000a226c3b0809b12be1abc023803317aa33a43c680d5149e0aac1eb83d5033e0f82086cbf318f214ca04dcbed00c62fac44d857d0ec200cc0868bed000a018c5f5889b0afa011c59b87610066026c5f889a907ae0f5463383cf123a243c5ea8d7d0f1a33a42298153038e221c06a8145094e12b42518a3f1ba60f8452786af0f82083c10487e30c5e0b145fe8f410c863d620a2c57d038e02ec4ca84e50abe105404184f0821b2fcc63c8ce90f1a240c06a80ef17e238f42338a970c5103be155804700663ddc42e83eb0b65026e1de803280c72fb404d803317e631e40778bf108ce38f454b862901de2fb4031809b17e600cc63c8bf10ec2043405a8cd10c4a2e14567857d008e1c0476d871d00ce051406f84cd1b3a247455741458afa011c39d80d30eb22652086cbed01362fcc0198c7901de2fc471e8467152e240c2be80470e0a20ec19b80d3048103be5f6809b00662fcc63c890300c6011c3b084a50ffa22dc0778569077e363428782b11b9a18043868ef8817315ec2cf409b8066026c0d381a507c1026e03180470afa2aba03bc61917a608745f680d517a6378c29a406385022fc4031875717e5018e5f6803300c610ec5ea8c67016a0f541eb891d0afa2cdc3b0883f082a2f4c1f086fb14b21abc03b85cd1c6609b203bcbed00c60a045f888850782145a031c2811ee22fb4002803300c607e46ca881b1e6a3c842ac8e190d560f3c7968bd51b0a2a8435f81b71f0e3a4c73486e3050e16ac6fa87731d12147c7d78ccb0716319c48783d507ae247459b8ffd072620fc27b88411fda10545e983e115a62964086809b17da00cc5ea80b507aa0f5c48e88850afa13542e785bf0ba61b842b585870cda09cc28c85890b2601da04dc1d316d2026c7c7406397da22143bd803305022fc44d082c90506243c5f68b3705022fc417e86f90dee3e9401989a11c9e129c3c9857d008e018c2dd85650c7a190c31a8eff06d21dbc1f682a1037e3ec40a283b1017216b2031c283121e2cdc1408bf1006626847278a430a2e018c5f68761170a18843cd8b75195a137a164cbf30c4238f2120c2411aa2236a141c3cf00650a0601984a50b3a0ef41dd83bf17e6240c28786210c01074e7fe84f70d81067e48e8dcc81930d1c2be8047065e0f2c25283c9180a0e9c4e0891d07ce0f7c1ca8397050636fc06441558d521e32090c2f30c7e360a086cf9b1c3e104c65b40a19cf60b24428409b9e423cd45f68005154239a46c286e31d2634fc501888517d6186473d8f491e960a8c1ce8d150d1501fe7ed895280cb0a0452940338066026c5f58943032e04345f6809b17d6226c3b0853500fe21c45f6800501362fac5ea876100fe2cc40508bf1113614d463b8fd5109e1cd43c68197128635f40198ffb008e0cbc03284c907fa2fc439a889b062e2e547618cc70232325c46586590626100c5eb86911185043674e8c5b17e1028662d803280ff2fb404d8beb11361d843c681971286114c29a8bd51afa011c019807f021a067c0e98fed0b060b5c5f6800501362fac0198bd5008e1d846be889b0a6a114c4a1819706961e34443807f021a067c0e984f71fda38647908e071d26067451e864d1bea1d047338d8515421b8c6cb8a751b2a3dc40908ffd0ab22ab47fd86630e7e266465a80a10ea2140438489611e0a055216bca0d09920c4430b8c3f01320b5c239815f1b9a1ba40e18087051a147429589c917c2081c2d08b1685af2fb4002809b17d62f54019858f0696160c70c8f211c0e3a4c0ce8a3d0c9a37d43a08e670ec2361455086e31b2e29d46ca819f1ee204842ac8aad032e250c44d804706820834146890f0e121c8c59b890106b2214455584e30ed102862c18047093628ac33b80a10bcd074e44d87611ff61d745ca8f0f0eda3b0c6638119166a325c46584030992185c5808442833f316c019414986ce1db2086cbed01362fac44d87610f1a00cc366810d17da) (ReplayFast.packedGroup 6 0x14640918bbf0b12164c0a5812f1c0a0202050c0d102121abc0288552813723ec585862119cd026667c80818c6a21cc0b940638dc22fb444d80b5068a186445083e116b2087c06783aa806701d430c8bed192a228444d86e1001623ec05a834500663dac5f886dd175a019c7cc89730bda018c64285dd0aca159c2ae86430aaa33742988bd3050a146452c839f0d66095c066406794be1be44ea89ef0ee900ce05a8a5f17da2284370800b079e192403d80d31dba130430f8915047e14645df885b19e212745f8812f133231240338bf113321164451889702e200ca033c48d0b121e0c6d489e31779018e47d8bad1146225c64a89b11a1e30841698a4d148a34645ec40618c921864626404f887a277405c403391a2266447d8a5f0c2a2ddc270842314120f4c5958b110cb62b542cc400b8066013c005806317da002c0308beb0ec233a44388bed0ec201845f58bd511361e34155804f00660d1c1eb83d507c224746e9406397e631e47b08bf118b501865f6800b0ec2018c0338bed0066018463383d507ae011c027830f1a760a145f280870b060204019806317da319c00584ef018902061b5889280cf21c429a406380c2013c5f68033069613241ea83d7008e002c5988761065e0d1c48e84bf1a7612f46f8815b03020fb404c8bed006601841e7834b009e0cbc02384bd07aa0f5c48e8347097e34ec0ad83ed056202d426483bd17e226a463387610dc209bc0338f271832018c02c80d514720a34437808106f2110204cc535188203542d6408586020a32033c04f17da00cc030834b068e34ec1eb83d5097e15f419780b518ce011c370889b17ca0dd4041816f106a0ab415080f30512026460c4061808e002c5f680050ec200cc2ce806701922fb400280330b3a011c005804f0ec20cbc1a3857d010a2fc404d8033009e0d2c0428bf1001632ec03086e1009e0cbc1a580330b3a393c437838506fe02d406d409b8a6a31dc04d80a103e218a4179800102960f5c1f0841d0b760fca064c0c918b6013a064c42f0b06031429a8c770dee1be45778fdf12360282062c58300660f541eb804f17da0c3c14288bb17ca021c64840a197e22cc45f687610e620dec0cc84630f1a1f14411882503a2183a04dc31702b10266075836880c30d1c1ed88bb00c102161a383c906aa22ec064859b0135019e5f6800b00ce2fb4005804f06962f540198047065e0d1c25e8779010a1b847938431085e0164329408597da002c21d876108c214d40f882f31b31019e277836a80c72fb47638b8e80c30cbc2c1804718d20f741ed858112663c7c304856d0b362e5c1be400b801600cc5f98c79009e019c04280630016013c03a806117d62fc44a181971d390216031800b17e602d4311867280cf2fac4a181971d92175a031cbed00162fcc027806317d602140278bed001600cc5f98c790aea0cbc25a8761008e316c5f88e3d14d23fe42338aeb152e18943148c731a8614d476d83ed19ee1c741b786e100ce05f4558408598b62fc40c6891b065a130a031c943032e0312005c04f17da1d84019859d00162fac44d8bd50f1a3fec155804700c6160c6338099024220f2031c00b17d62fb45ea80470ec2226c3c688870556013c7fd8453032e250c019859d0eba331c33e85070002018c5f6876111361e341558bd5009e3fec6748033094a0f2c7bb863307ce30040a4406380c6283436c84bf1e9e020c41a406397e22e5446580850805002e5f6834b0066013c3b0861912ea04340938309016a01dc2648145009e02844ba812717da0014031834b0ec20c2403b84c91792387c7c380ef021a386462d8d8517723dc427b8fed1b2a206c00586ab1ffa3a4c79687d71bea0b6a0a2c0a907da16b402f838f0d69049e077810d00c62fb400280330b3a013c0508c5b17e236147b884f71fda011c70c834b1b2a1aac5508faf1ffa1d0c3b085591e423a4c39f8145009e028462d8bf10e7e03bc0868bed000a3864031834b006616746c28bb91ee213dc7f680471b2a1aac40d8aa11f5e3ff43a187610ab23c847498f2d06421f5c6fa8a75155a1a6c39b884108d20c8c59b8793024e393a0a2ce0705c237d4556814514ea183434d8737108211a459b890f14be393c1918fbd024d05167008254824f109c253808b15a6332c4c684291792049c1c4838311ed03be086806317da00cc2ce804f0142316c5f8858312ea011c30c834b0ec20f542df8b8501de2fb40868063028903be50680b500ee0c4426486a902aa2f2443582ab07fe02a41f780ef06e5051648784c2821b01d402740a197da028436c40ef9d4a33aa054cef503590286019804f0b2a0d1c35a4067897e2f4c03386e681370d1c19783cb07920d5415488bb0c860322031c3cf0065013e0318bed0ec200cc0278bf318f2026c3fa8f6113062fc204dcbed009e00cc5f98c790ec2026c050804f17e6018c054804f17e6018c07780d309362fb4027803317e631e44818005166e1d842c18063008e260c3fe82ef15d20f0c48484791b7a057c53686e90c6e402419e40ef8da62fc2054c0b50c4619ca050cbeb19d20ee45f88e3d08ce2a5c314409b97da013c0198bf318f2240c59b87610b06018c7d7890f1d76130c6c28a99152e012c3148d610efa03bc5f680051c32013c5f9803318f22fc423387611c7a2a5c3768bb90346)) (q (ReplayFast.packedGroup 6 0xbdc72b8ef90076009405d406797da002c0188061120a26dc0d58f6b0df224042ec406197da002c0188bf1120a2f0c37940339432142a018cbed0ec22fb4018853500c200cc00286f70df201d463b8b31099203541a580b50c3621ac03c834717e234ec2bb80670b3a268c08c83d9037a1cc40cc85670d5e1f140b589cf040a0722033c03300c22fb4018886b068e0c2400585350dee1be47cc80751a762cc4264806701aa0d2c05a861b0102159c04783d70b760f84131824d1b7e06040f5808481032fb4002800b006600c429a86f70df215dc030807917e2291c1a38d3b00ea31dc0448b310c360fa440282b1034a057c6f88629059607240c088c50f8a0784709406197da00c429a86f90dee002c7cc806100d22fb401885350df21bdc0058f990aee1e34155879b00c203540198ed1010602041eb83d510d6247441f8f5481032fb40058033006214d437c86f71f3201847688a4704ea2cdc06a834b120a02d430d80810872021c5c683130c9215747ab862f1a321c9c63b86af0a62273a043cc490101020e05a861b077a17b42fc8f6f179a043c14683f71a51018630d803117e21b741de85ed0a7a06c43c6886b055615dc030801f02ca072c334891c8103002c47d8bed0a6a03540028e8d016a186c7688439179a0c4c731818915521abc05a861b00163b445e689cf057e17aa03cc0330dba02d430d8031068e0c242648c131a7624746df814100cf14d474680d5179101860308bf080672fb43b0803317e226640058a4700622fb403386c3120a09d42e885350c5231dc68c81990f1a1e6c3758c5e80cf01d430c803317e22664018800b17da001447d8a5f1ed61924069861f0b0202d476883cf166e312422c81ef174a1ab435782bf1dba15c409282b3025a0fb424683070b12107c0a5406590521e32019c00b17da2fd4019806517da00cc67a800a80cb23ec7b58bad0ec2186c29e8bed00620ef42f681b1001621a42bb85350f1a022415585dd0b9616a42b3807900c30fb4030403397ea186c1aa803100162fb40328bf5077a02d430d86dd0062002c5f684c9068e3d3c26e859506222374394817702fa3eec1f883f51de6302c00088fb175a00ca032c06517da1d8400588fb17da2fd40338bad1f31019647d8a5f1ed624f4748853d07da2eb443480610eb61d7c430890d00023ef476b85e50e2222ec02882a102e6042421984b904ca0612030c5ed0a6a1e3406a82ab0bf22174459803b048900ce3af8534805b00b46c3403180162fb400286e111423254019803100ca2fc4041800b00ca2fc4523803100662fb400288a10dc23c9c3578061197609d404c85770101020e184861b016a13241878f2711761abc02c8be504de3dd4053872b0b3a0f3c1f082b1010e020c59887771d5a1f0c0bc86290aee0a3446281c9060628a43ec87e10c9502060308031061e186c0328bf11332002c5f68a2905e6231434f88bb17ca020404182b11b6a18a41d78adf0515020634f88bb07c2358c04086d48133266452388a3112e32547c489e913c20f4c59482f1147e3e443e1406180620c3c26480b50c3601945f889990016291c370806100662fb445083430c92034c1e78915168a1464057812f197609d41f2900b0daa381416182f31f1228a2040c7ff0c06301a03dc3051b6e3bea032c031061e336c3f740618c86166c26740318066002c59e8031034e020439c403180c21b845f6889b016a0d141f0803080c300cc03080650aee002c5f88a47016a186c47d86e117da004c044809914261a0c70b807b1fce018c012851b0ad502065f6896d18ee30a2032c08100c22fb444d88a1192a0ef42f6861b00ca151c36e86e1016a0d140198b3d001623ec2bb8e910b6615942b38cdd00ee026c142408197da002c67a803280cb01847c2800b11f62fb40198013011236c411f8bfb0556284c2bb806517da002c67a803280cb3a4403281a701a23ad432a40658aee17b41aa82ab077a1b743708bed113602d41a2861b00c60a1409a84cb09723374172844b124e115c2b4820b01d22f3a030c00b11f62fb452f803311de13cc4bd89790b821a943d686af167a228c44b8c951142226c370861900ca02842f6808100c217747b580b5077a15942aa81b119ba02f403b814c81432fc45238999036a2e4c05140998112270a040cbed001600cc47d808900c20bfa032ca7b02e21534032403397da226c3708033016a0d14040808f061e0f82040c0330c322fb445086e10016028405c8bf1018a069c068803b0a32026426684cb1da202044d485650c7a157452c8a6f0d5e29c41898fc310ca2c6c5fe866705421fca040c6190102134a04cc0d10a3215dc05a81230bbe2efc097848d0b12164c7028098818b02045f6889b0dc202d41a283e1006102e6050808100662fb459b800b11f6186464a88a10dc20ef47c28e910bba25cc1f685650ace337403b809b117502860198cb317da32540058b371c762a1c542862911f62fc437e8a471c361a0c14d8062813729643358108810300cc05a8bed11421b8400580131bf215dc040800b17da00cc6fc809b0aee2cdc47d88a10dc20ef42f68e910b6602841aa86dd077a1b845f6889b016a0d1430c813500c60a1422584470832115c26588b51f86010410585691de2041a040cbf1134a3b4472b8063004e003400880d1083a) (ReplayFast.packedGroup 6 0x2fb45f38b5d1212226c67d8923054605740a9404f97da013c06a889b0ec214d2027c04f1bf22fb2027cbe7009e2fc41de8bed16ba18944849005043608641ab8060809f013c1de8bed16ba2f9c312809d1212401410d821900c22fb444d8b5d12122f9c49184c680c32f7c7aa404f97da2d74424806116a22ebc5ae889516be2f9c6fd84c1009d01962f7831a80c32d445ae8b5f175e2f9c69c84cd1bf601845ae89db07aa2d745af8be7000e37ec6a983571eaa0a8c48e8657053101864ed804f85463afc5bb82350f0a2d944d34033817e08c2018cd89026e3662002c00517d90096569804e800f002c5f68005000e2fac44d802500c21d84482834b032e35846be878d128603541e88f290c2e00c4264831100662fc4523806700ca0f3c7218f1100de10e423a80b717c2199c59b8ba103d21ef43e285a303a2207440f81de80df019c7044065862213247d78f7117e22fb40028beb17aa381c1738e93033a1b1c3a0834b1b2a2a847338d850dbe365c70c8a3d05c23a1c40a800b120a1d840cb89431e520f4427b8fed1ffa0bd47c384a10b0a01945f68005166e2fac44d87610f1a221c6b080d508a60d2c005868909b218bc03781e880cb20c439b884108d20c8c213808b15a6332c4c6807b0d461c241fc806480df1674769406797da002c0038beb00c2065c4a18905120100ce30b8bed0ec20ef401986391ad216145a0894a80632fb4002800717d62f5470382e71d2601840ce86c70e820d2c6ca8aa11cce361436f8d971c3228f41708e87001624143b0819712863ca41e884f71fda3ff444d878d110e35f46b082f5004a3e1c79a87250942240459b85850062019c7b8807100ce3dc45f68005000e2fac5ea8e0705ce3a4c030819d0d8e1d041a58d951542399c6c286df1b2e386451e82e11d0e20540128f87130e16ac3b08d7d001624140cb89431e520f447fe8f350e4a24042508585006201d459b84f70c2e3fb444d878d110e358406a82f5079e130423a81e917c201bc0a78667131a0ddc42084690646109c0458ad3071a3e3c11d8709041a15fa03acbed001601844828005000e2fac0cb894312021c9479a87611e520f4427b80250c2e1d04749834b1b2a2a847338d850dbe365c5ea8e071c32067451e82e11d0e3fb47fe889b0f1a221c17386c708a60bd47c3897d17e23dc403a8bed001601844828005000e2fac0cb894312021d84012897d17e22cdc25086171ac203541a5889b079e13047888a3106da07a434786030bd61fc46bc898f03c501d636286890c5e3b4c2ce853e80e31b1470e814f035e0afc55581e71b260fb4357804117c20d7403e406797da00140038beb17aa00947c380610ec235f41a58e0705ce3a4c0ce86c7001624140cb89431e520f447fe8aa11c3228f46ca8d8505c21d0473386df1d0e365c79a8725120212842c280311ac203547c285f90c72091c19e403189ee3fb45f88f73089e00c4362406597e2083415c854280c70a8c031406180c2159c0038beb17aa15dc557804680c7011c48f406197da001c5f5889b0ec21e342fb8bf1001617bc75f8065105623d4436403181a600c2019cffb0ddd00965f6800717d6226c005803317da1d84012403385ea1d840cb86631afa1e344a18453006624143b08f2917d6226c7fd85f90bda2bc2019cbf1133200ca012c061004a001c5f6800b00c62fb40038beb004a0d1c44d8ffb1afa019c082406397e2018c7d04067800e2fac0cb8943004a331c000834718d9018e5f5900113f627f438f4061800e2fb45f5889b00160184012800717da16c45f5800b06861654324834713260d7c2bb856b034a0f8a030c2f50ec224140cb86631afa1e347fd8f111286114c7948033143217e42f6866c8067221c5f5889b17e21bac51488c508d6207440f8b48806317e40184025800e002c5f68beb11361d8459b84530f1a14d44438024806318e42f68032804b1be437b8a5f11f616c45f58ba50f2212dc36b884d174635042708d08800f002c5f680310ec20d2c03080670c3602d400384c9004a001c033861b06223f9a012c0251b5e31dc75685350b3a0c3c0878070804b2fb4018834b00ce001c2648309016a186c0058761158e283404780771c7e1aa42ce8bc912ea21ac05483ed051a049422f805f1452346c35a400797da00c40058061120a3f4c59b8075000e31d454780691d31001e03a800b00622fb4255890509fa16141a58067016a186c0308a470ec200940058031120a2fb40028bc309ee3ff4749834b154212ac7038e191b2a1aac03080751b0a0b846fa87251e6a14544108fd31fda2cdc27e8067016a186c3b086f70df2240403c8081000e167408c8a2d021e16340f282551af2075c497872c800f2fb47498005001600c41a58d95154201840338f8700ea361428a89050dee1be44808e190e4a2f0c2558f351c0e1aac1708df501aa01e47b8808109ee3ff47f68b37016a291c13a876105ea3d5c53280070d8a095429781ac804b14d43418c7b0dc2018c72b80d10076009476d8d8a800f2fb4002872106a61f5438a888110c61f0476f8006810301a476840798bda0ef46b94075801600c44828bed00ce186c1a58fe70626253426083cf01a612ac27e8585166e2f0c05a8061148e1d8403a8313001628c45198d7912d225dc4928ccf0cfd01d629a86e100c6)))) (q (q (q (ReplayFast.packedGroup 6 0xa8c05a84c101a62fcc5f88499013a3fcc05c8bf1000226c44de8a33059a1d7c328862304de14d205cc0b509822fcc3118787009e0c342d240ad879a2f9c15180b50982034c5f98337188a02b41e68017002202cc1518bf3134a1e1c5ad88c913ce0bcc5618bb2815b2fc424c82a5013a03347f98623015a26c46a540ad816a13045f981450f0e013c186866119ae05dc2da844b088e061c7a0402f89822f9c069814917e60cdc3018135016a043c2bb8093134a2e141518031016605a41a780ad17ce05245f98135021e024c5c2816900620a8c301802f0ca2092404b89a6815b03ec0fe815300020f3419980e3148e02b46228249013e025c05c8e570b5a0aec096814a815b05a41518c53016a0e8431d81a9025a027c094868d04ba02b412d415382d20a8c33c83a10c76098c09682590251052e0a583ec817321f47c640ad94221112017cbe7069e0a8c0698337008204b40178b3302da273407e8c9309260acc15d895681272f9c5f9810f0c06034c04982ab0efa1bd40568c930dc21d843c640ad97ce2fc4155877d0dea0a8406984c1015a19043238c53093215dc67181650172054c43540b997e22f9c15582a10932338c0b2877d0dea034c26080ad0c82191c2bb815317ce1e342de80b881272fcc5f38bf10c06043c62980d3098202b405a8bf10c062f9c24c80d30bf2338c0b286690c82191c1dc89f10aee13040aa8093123a02e426d846d10d62e242a286e11dc505563018be717e2126406985f919c605943208647077215dc5898b4b088e04bc51241538dc21464512414f922619e4208410f8c06034c5c18ddb17022fc415184990772340c1cd810f05a904d60a48bf317d6226c0278135029a164209ac6030aee18d45f380d3054604d41f68d64829b26ec4de8a330ebe14d20a5c57702ca052c30181b90a11052e2bb8e910c6e0bcc43640f598461e1c312832881c30c7c07a80e102ee07020a4ceab1b9104765f5861b042a2eea07dc1a701b229ba076c5c317e5038637289a681af3aac5f3814901f62fac0598e8b1b6604745f880fb17d6052406b8be701663a2c6d1818a81af04745f8800517ce03ec5f580b302920a8c0d0803101ae05a42bb8f31188a09245868333012e0a3478680e101da05b47354145842a308a08ec0fb17d600145f382a3013a28ea07dcbe7054604745f8809d093203ec0698ff281f704745f8800517ce027424c814b01f617cc027814505462ec422b82951ab6025435b8c5882972f9c08e8bf10932001404e804f028a0a8c0698ff3029626ec4de8a330ebe226c29a414b97e2027415187870b22180c4e68d5b1261047602789a50296047452a8718823b2f9c06989a50296013c3c386030b2215dc0b481a10546318c08e89a682972f9c47441499e3a2f9a0a2c487090a1e7a0a0cbf311f6297c4e189b70df23e0209bc0470805035e5f38005054600c40b48577161a0e8203ac57702d22f9c1a780f500ea31e44d289b10b1a14445f8407597ce034c1518075148e21e4373407581ae2f9c069834f00e903d65f3812d0256155c2fa89a680eb08a41b2807481af2f9c24d40318aee2f9c151834f003a008439d80311c22286c2978f4d134e2fc417980f505be180c2fa8a4700d22b8c58d80d70aae04dc2378213194a0a1209bcbe70e7600c42bb8a1b17e200740108f4d05e601a41a7852f01ea2c6c70882df01ae291c03a403180622fcc6d981358aee05a40cd89cc826719245f3813313a621ec717413397da1bdc37c82d31275049e5f98a8301890496729827e82472e040278a72824302742528da082332a343338cd4821f341c08d8404821b1614413410793622fca082c13317e103ee5f885f3077a1022079c57507fd03be54288d881d708e4373407f8e920a3c50b86a500fe0bea074c90f166e20ec54388d881b7297c38740338066059c28240c997d6186468e40c597e6013c3c740bd93b213d205dcbf3009e26942c840b98aee05940e480c309b502be4a180a9832e0b4a04ac0a7012a0922002c00517cd028e541852f104e2cdc2bf8585198102865f6889b0109026e5f884a505d2307c6f288e481330c4c1888990811f047c07d408b8a9e1342043ce531d0e089c134408595ba2fb2041c7490ec63c4a040c57d008e070a03dcbed1116323203cc097025603fa03bcd15085501d62c98be700e23a8468b855680e32f9c7508b4b1f962b8a037c2a3008e15f464880bb0e2e176a027c06f17da243c59b87611286065c1698af911361e34155853517ce3c1402780750c0614d406a878d02d62a9c3bf8f130ad215842b389a71b7201c420e40759c520a2c00086030f1a0aac29a80d515ae1dc45f88fcd1702247403889a6809f013c6478bf10bed01c6048884a80df2fb44878808809f243c027406197da1d844eb404f96ba013c4848bec809f013c4748be6809f2f9c6a98061009e0a8c7e682d91239013e5f6804f17ce2d745af8ba9173a3234673888312e23b0445240679e6e0b64142406196ba276a027cb5d07aa0f5c5f6804f123a3f4a027cbe7009e2d7c5f68baf00ce01841de8bf11d82173c1eb8b5116ba2ea45ce890900de3c4c15180470afa058c0ae8f051eb20f8420a814b149e296401f82f3051a2b246c1810b10e501be5f68c8d1a6a2cac656406797da226c3b0853480c30f545f380d517a6) (ReplayFast.packedGroup 6 0x226c381808480c32fc403886f700c10226451845080772fb46f787a6806b2fb4017c89b0a69001e0038be6805b085430c801313a60f3c5f68be7005a004c10a8c4717e226944878b6b1aa602d47088415006a048c6fc80c9054615f4023802f12ba0fb46a98d1515b62b240b98b58806b2f9c0038d53082a004c10a85ef05b230cc5e981a714b202a464e82a2805f3bfc1838c2d15921102016c90f14be26c451f82ff094e035405780ad05761b8417f8a5f136228fc253862b184221dc0178a5f015a1b8417f80d513622f9c7b587af005a2fc4158875b18ae1e34155808f007500be01a80b917ce15e404480d51362085430c82b10eb61e3415580b3063e14942c4802e81672b6c05986e7007a380c04883d5050902e64888d8711962fc438140af8c32085400989d317ce01d405484171a4d02b652f89b1147e129c17f8be7015e02b42c98589005d02ce301856f181a08cc075402f81aa001c03a82151c220a8c02388b9161e03f420a87af08aa3bfc01740af85fe2f9c06a8a5f136228fc25385ef00820a8a056c2ff0112035452f89b1147e129c3158c2117ce085430c8877015a297c3158c2110ee0bfc04480d5136228fc2538007042a3dac3d7802d17e21d6c2f980af03021e5c0b586a0815f01cc08a8102815b01d401a80730a4a0454328828d04e202fc6ae82a31a8900d617f80d514be26c451f84a70c562f9c0c080ad0c0a361c3af85b9006a011c45c40ad82fa05dc5f885f3013a315c01e8101022e04ac0c98b70815315d424040419a2a010201fc01f00360b8c215403585460854005817718de384420a857d0546004c13e827704f600d41ea82a9050a24742c98589162e00fa01ac27b0546186410a8c4f1c062fc411c87050069024e1088f6480eb04b40c140719702085a035ccc517e501061d9829f01e500c60158bec805f19441518fab049d00ae755802b015201ac2418475015a024c5f380d3005e02dc01882a31bce01d401d80dd0c06043c69889a6806300c40568093005e28146dd403181262f9c19b80d30aee01ac23a802b008202bc52380a90c82191c05680b3028201c401883ec815f0a8c0238d310d6101060548be702d233b415180ad0126034c059802f00822e043ce813713ca1642020c02302d202a400d801f15a2080c5f382a300d61904323857701a618d42fa8b971ac900ae054806b0c82120c323802f016e2f9c0d3802b015e379c0188041025a04ac1f680e08083024c5f380410152084c48e8333148e01ac05786410c8e11d406980b300e308a41b28070815f01ac0d380a9090601040568093005e02dc5f382131bce24740a08332805702a4056809300562e0403a402b81262f9c02080a9016601ac109891d0666291c32084830c8e00bc05786f9120e290437f816917ce034c059802f016e21a420586e1139a00ac5a28c81037102be059809300d602a40188be70082084c48e8333000205a42de86410906191c2bb80ad01a600bc05b88030816140c07180af032a2a547ad85c51a1502be61d828b0dc207640158b451902052a054cbeb016602b4027878f128602a2035c041066e2f9c48a849a808302b40498041170a36ec027807517d501065f383370166034c04980ad08de121c1a7806b02d215dc151847b015e00c43ac83cd00ea180c4e68041042219e405c803b00f2283c0e740b997ce034c24882f90076202a020c67b07420fb402080fc815f02b40498b8100e901ae0b4857717d6013c05d87870c0633bc4e680e700d610742c98ea080d701ac5e040ad879e047444d80b30ec204cc29a409397ce0cdc5f88499012619241e2891481272fc41dc80b30126013c057878e812713045f380d305462fc424c809d1fe60a945f580b3005e0cdc53c8647019a01e407f80b9015a024a066cbeb17ce0a8c5f8809d147502e65f382a300622f7c0a7828c815b002c5c181710ff237442c880f5151627fc5d38b9b13f218a447d877d1dce13ca049cbf1066e2f9c0698a790c8e0a8c24c809d1fe62fac10980b3005e02dc66f80930ca202b4066891d0f02188c1468a89151610fc31481771bce01fc2258447030e00ec491866481672f9c069802f03b60cdc0598be7005e076c519859d066e26944dd89b117e21d7c24c89150c9214d43be86e111362fac04980ad0c4602e2059cbf30c9213047768bf113461d7c788889b023900be0a48bf3005e02cc5f5889b009e05343c340b397ce0524059802f015a01d45f88e1112260a1205cc0d30546126404e8ff309820ee405a8e230cf200ec79f407f8c4618c203acbf3134a308c5f98be7016602b448e82a30982034c19b80d70c463844142803b14de296403f8deb01721e7401880750aee14c42b58c3707da11d411440b997e626945f380d7066e0a8c05980ad123a3844142803b01a629bc52c807f1bd6188c05a84c1017200c43278137028218b203fc2f300fe0c1c05c407f85e6188c5f989a5016a130406980fb08de0ee4698840300fe279c3c3407f8c5a347c1468a23143a0afc0bb8c990a4201fc0e640fb85e602d42c68eb107ee284420140b98c462fcc4d280b501a61e1c0278ecb1b060a3408881f6815b2f9c1518bf3066e02b405c89a5079a005c00880b3016a13040698bf30f0e18940278b5b061a23247588d1d13ce0bcc08d83f70f461a5a05cc0ad17ce)) (q (ReplayFast.packedGroup 6 0x3345f58623121e2f9c08d802701a601d42608761006224240518e2d012a3be44918d1500fe0a3204acbeb02d22f9c02382a3093600a40698d310e3a0a34336822d1a39009e01180cd17ce0a8c41c80c9121e037c2668b870ec2046c023871d012214d42c18be7008e1b8444d8beb016a188c03f8e571b3a32643838bd3050a009c46d408b8546011c38e80910b0638440578bd3082a1392011c11d00462fc40508beb010a160c311802b97ce326404e82a300fe35ec38382ed05ca2f4c1f686e68047243c0818023005603340648ed1028e02840c38be705462fac0b4802901a602d404286e100fe216c5df83ed0cce06b2011c7550e3604145f382a3016e1b9c01180b709562f9c04a834f020a1a540a280d70252180c2fa8787009e2fac07d85570201008e011808b09562f9c0b78129025a04bc095813107da199c18380ef07fd02de011808b0956025434a814501ae2e44082816f17ce0a8c0948097029e02dc088812d025e04c407883ed0cce0c1c0778f4d05e608d4301804081df153c43280f70a4d022e0bb80a117d5008e2558be7012a0d3c34a814501ae2e4459b8a5702de04a40118097029e02dc088812d025e04c40778667146a059c04585890b2624b42844023895611745f38095069e041459b8a57054604a408b834f0036007c0118167146a0a4c2ab849b01fd045e07786e682232f9c5a286e1124503be5f3812d025e0fb40958131146a03bc3058f4081f72f9c15186e6812b041434a814501ae2cdc52b816f08ba2f9c25582a30252243c08b8157018e2fc407d8425183a1b9c4f985ff07da199c74780950115041634a814501ae0a745f38923032e2fac0698b9101a2188c05a815f1cba326207dcbf119fe0412070c27b049103360b4890f01c200c40668be7054604442c1890903260a340698d14819b1d8408380cd024e013c372829e819b243c07080310d02297c0838a4117d62cdc27e8e2d0b06098431a86030dca189c65b8c731ada033407d80310402225c29a411197ce04640a8890f0236038400e801b0032034c088866f013a2fc20a8cbe702a2126c08c83b682a32f9c52f890f05fa321c452411997ce0a8a088c3b705f9042e48e806e80c7018c6cc4101825a1a9a077c021003a04645f9408d97a60232055c12b0c7d001600280ab17e502b60568bf281d3245c077403380662f9a03ac07517cd00de01b8be681cf07ec05940e38bde36cc5f940c3838a08ea052c00708c9020619a8cf680f301e425382a302da2fc47b580470afa2b6c45c8081014a2fc400080e8814b1d240b1812f026215f40238579054624741d181cf06160304061820504061054142861114de1abc088810b04d62c842628fdb0a4902061f68eff066a105448e830b02f630c40c087070fa61d2417d4079894e0a8c03c816d17e23dac2bc80470afa01d456d88b9026204bc037891d066a0da449f8eff01c6039c14681630102029406181510c2204042ad852882db0a8c04e86f081b32f9c5e18b370eaa2bcc2c284ab09361d3c0b680d9067200f4151876e832b07e45f38bd5042a2cdc3aa89a91cda32a42c2819504a617bc203890f042a120400e8075159205cc09b85df04be024a0cac75511363aba059ce190d7e06ea005c00b17cd000e00180b2811302245f9419390022fca051c0a317e500960018024809f013c5f9409b81362fca0c7c0030759063600187468313000c3b441878cea2fca0c2c00303a9060e00184a882f3000c23f417180060fea0b7c1dd17e505b6001869c82d7000c1a44165800616ba0afc48917e5056e0018e4a82b3000c56c41579ca22fca0aac0030bf9054e0b68bf2829f063c5f9414d80063aaa0a5c003102105263fa8bf2828f3adc5f9400980122fca0a2c38117e505060018d72826f000c6b1413580060f8a099c0030bb104a66ef8bf28247000c46f411d9bf22fca08dcd4317e5045e6888bf2821f000c408410d978e2fca081ca1317e50406001853e81fb139c5f940fb97362fca07aca9717e503ce4dd8bf281d72a4c5f940e185fe2fca06ecb7b17e5035e4de8bf2819b2e9c5f940c9934a2fca05fca7d17e502e654c8bf281672fcc3248810815f247453f4089934a000c546832501121ae43aa8031165e243c4b0842115f234d44b8889709a902b65f5804f1c521cbc121408d850a0234133407b80ca17bc19385f080972f4c289400380062f9c41c400380062fb402586f70df2243c480404b80962fac050404b815a26945f38701009602b44d28be70e02001c2f7840705fa034c03a828d0cce0bac74f404b80f6186400385ef00062f9c203890f17da012c14686670afe2cdc3aa840d021a2bca025c90f17ce012c03a40ad800e2f9c0508beb042a094a047c6571bf901ee5f68003151a3f4a038c043073223dc3858a4b1fd1018617984ff049500b647f801397ce1d9c3a68fcc80072f9c0018d53111a019a001cbed17ce0a8c057802d17d6004c030807117ce20e44d28d5311360b64047807b0aea0a8c01a8f05090217bc06a8041094a010c5f1809f094e04b4001878d10d2013c3e580ad16ae360c0ef81ed0fa21cbc61d40ad91062f9c41c804f1e8a2de405640af8b7a1d247e640ad921e2cdc6568e46811f17bc5f38063028d01c65f38013066e38ba030c02d17d62fb444d8869009e01845f6802d17d6) (ReplayFast.packedGroup 6 0x15d461b85ef00ba2f9c252809d00fe0e9c058813f009a0054046404d97ce129404e8bed00be2dfc0b082ef0bde01742ba807f082a04840218da5009a03e203fcbe7054501f6226849517e101ee729869901ce280c36d80c280e32fb40a6805e80db020c0b440618e9200d202fc02d01323f4a02dc169054634040d44055812e0382022c76111361f1201cc5ab1a9e07ca017c02f17d900b65f38007005a05a4151801902662fac2f78bed09361d8402385830386226c7168505058e1ba403d8097141e01fc29a402d80322fb448780d8803300b45f68761042a2fac44d878d003232a43c44019800e00b45f68be7043200641958bd31d2e017c02d808f099200f410d8473062217bc0b4858303861b643a7866d0a0a0e941d982070a5a0e4425184ad0e8900b6003801917ce00e47498e531b0a1aec16e8e0706a21d944ec8df500da34f44568e190d7a1b2440a816900b6160c343804303862fb47e68767003605947b887430142243c29d86d9005a2cdc09e8fed09921a8c0148efb17d6226c55582fb0f82138c3978abb12ce06245d582ae80731d3400c803902e201141488bed10e21fa44eb4045808a246c01c817102c201b430b80190bde2a6c1a68b3701422f9c03a872301aa1f4c06f8bed12ce378c3e04045800e016c01c8171185e027c0b0801900da0e645f3804302aa16740b285ef0142243c57f8ca909562a6c2c28b0911ee0bcc03884a708ee03c45648d83147e3f745e4823d07522faa01cc06100da00640aa81651ee2361418884f7008a003c0368bed17ae00e2022c0071ca61aec16e81a313b2386402a833117ce006c00e814307321674050890f12c22bfc0228ca909562cdc7f68b091e422cb427684a708ee2b2406d8a3f1fba2f241c88f8714ca36545dc8beb1cce34dc2e4873d0dbe021c04a818c80c3016c00980610b0a32a2030c007014a016c0098617166e1dac00c806d07322f9c02181550b3a059419583110bde02840308505024605841988055165a029c25384a3095a03c4072809f046e01f4038848f0156167448787ec81572d4c26480cb0bc5029e00c806d0662016c1cc8be702aa16745968477025a1b9a030c01317ce2c140fa8fd7093e2a7438588f7094e0182052cbe700b617bc7e681690ece38b4282406d800e17bc02d810f02aa01b430b801906222f9c33380a50e9e059c12880a70182148421a8a7b1682004c0fa8d13008e070a052c10f02aa01b4146866705d63a7a036c0071915016e5f382a280332fb436c8bed17ce1d8400c874f008e20f4055836100fe05e44eb8bea80332fb436c80191fda3a4c0038e53014214ec6ca869305ba2f9c3b08f21121e3cd47d784f7042a2fac02d80a10ec20bf478b80d5094e01d405a405b9f0e016c3aa821517d632a4646878880b7381c4568e55008e0a8c379849702d2160c168829b0386276405e8909166e065c44d85cb155637d47fe818e80331d8402d80a105fa035478b84a700ea2f9c65485850902006202dcfed000e394c050853b1b2a1a4c16e8be715423c842768f351f5e3e1c0b28f711b0a08bc4ec805b0e9e2f9c23880ab0071016e02d815502ca1d3c7f68e9317ce028429d8d851c322ee40038e531b2a1a4c16e8aa1045e27647b88f871e423cd47d780bd1bea02cc50189870b5601b439b8ccb030a060c0d98e07032a399c092405b97d639a42e389510d9e3a1c04a8aad130e01b42d58377030a3a4c6d6403982aa0f542ce80a10a762f9c6a986170ec2243c0b88bd3007200f415e82b515b6129c25184ad018e02944ab887100b502d65f38ca905461614782848080ff035456d4019854600640108f0500fe2fac44d87611ff63452056c4a70e3902963f68a39147e035422440a382aa31ec06a80a3000a17bc01940a397ce02ac14b883c810b17bc10a8d53026e10540d38a59015101e600285ef0af208540a0810f19160f5432180a900ea2f4c04985370ac6044a029c03117ce0bf478b80d500f100ae64b895b01d1002e59b80e880132f9c1518011034e03446fe8052800b001c0028bf117da02640524005800e2fb43b0802b1d5e001400588fd17da00c404c8908800b2fb43b080070f1a0aac2fd8b37001604742c186390f3623f45f38869013217e468c8009124e001430180dd1f8218bc042811f0ff62d345f940858bf6002c3178bff09c229146bc8a3f0966184c3f88623015900165f680850dee02643b0800b11fa1e046ab88e501e628b455287f1000a0a345058d7880132fb43b0800b11fa026468c879b0012028a015c00717da226c5f5800b023a160c311802a8147002c08380fd148a03b2050cbe717e212941778b1c805f1d84017409981ea02e431480228007008c04c890f042a02d4050800301bd0286011861b00421334715859d07ae0f5438080a11942042a050c873060e110409c813f16e2327c01e8b588133243c30c814d01be31ec71540959d26365a03fc7610046001c03f82ab0f4d01fe10a8f42804f0a8c0ae88348047008c4878be702361d8441c80270112201c0a48047054605a455788350ad233dc38e80911ea9009e0138be701a620e40648761121e046c03a807f009e02ec15387871a2a180c14f804107fe161427e407f921e2f9c08d802701a601d43b08beb0fd2188c03f8a671856228466480991a2a0604333852080ff))) (q (q (ReplayFast.packedGroup 5 0x26a021c003032101060018152807b000c781403b8006062a01cc003018900de00187808067000c19f402f80060432016c00309d500ae00184b2804f000c3424025800603aa00cc0030191005e00180be8023000c666400f80061e1a003c83917cd000e2fb8bf10006001c5f680530021001e038801880072fb45f38d5300be005c003800f0005005e01382d91ea9002e175852f0a19001e038800b11f6001c5f38839148e017c2bc85ef0022005c10a815b00d204dc3218a390562058404980d50c5209ec13b88d516c605f42ad84d1146a255c2518074802f01c45f38d53002e017c5f3800700da15d42f7809d02d60ef425282ef17d6103c44d802b043205841ad863b0a1a14e46078844802f002c47d883900be01b42f78beb00560ac410c81611756005c441888b06c6275c04f8a6514b6004458c8a4711a21be4516865f15c608f45518b8b09c213e4389401797ce017c036800b1136004429c86f90dee0122005c017000701c402f8be7000e01b441c80251aa617bc008890f166e00b400588d9150e0b64314828501be13344eb8beb042a101c001803b02e500b65f382d91ea900ae02f82d90509005e5f3805f00da005c44d853517ce017c01382b1001618a200bc07100be003c00b815917ce009c1588579107200445f58069005a031c7be86290ae600aa005c00b002100b632180070bde08640b0863b0226158c68240258dea228449186f511422f9c1518fcd125100460038be7002201940168062802300b403f80070bde2f9c2bc8575005e190c01e80d51e0a0044042804102c2024c25182771f6100467f680711f5e00445f88e93000e394c5f6804d0346386418c8033017a3dc44ec8df5006e36545f38aa11b0a02cc4c380390e6e2ee479a8beb1cce0b3c0218f2100f601f4665822b0c8a00945f58bed007a013402e8c8c804b3ff427b804b10820b04012404380e201fc01e8f0501aa00bc2b3856505b2028c0548a591d2d00f65f68749007a2fac4eb403d80222fc42f78be7007a3db43808078806f2fb403880110a762fc2019c32b005e2fb402687490aea01fc00385ef17ce159c01b8e970066010c0388bed002214ec5f840439aa6272c32b8e3118060604175828d00b21c8c59b87d30f8a01143708f2717d500be0ad8beb0296086c10c841500fe2f9c0178f05015204d402181a700a23d9a02ec89b0e6a12ec63b890f16cd01365f38d53111a019a025c071003200445f8807f0bde3c5c17e8a4b01aa010201ec071042a028a008cbed00be2dfc0b082ef0aea30dc2f7805d17ce129404e807f009a004419d803d06e204ec025404d97da017c5bf816105de) (ReplayFast.packedGroup 4 0xc5423b84ad17c63c143738667051a122c005804d0bea2fac2ab8100800f2f9c02380210032017c018800505460a7404880ad062a1be40198be7012205a415185770dd200346a88603000d00365f380cf1e5d001e00a800d00462fac024800e80032f9c010801900be0a8c02780070002235436582f3004a02440678b6500ed00965f38169054624740288d46800f2f9c0108019009e00940038b3d00be001401d8dfb00b6024400180d50dee18a43af82b10e622f9c0238db9082a247405782851eaa1e643e98f00804b2f9c00281690546017c01880210032001c5f58049113600e402186b701c60094314827910ce3a6449480c700c20a74037402197ce20e200bc04f06ad001e00b8beb0092001c0278026802f2f9c02f80170006035437c86f7111a00ac0108679005a2f9c02f8003111a00ac01088d30cf100b65f8803d007e15d417183ed005a39bc373402d84460894281402b97ce017c0158019005e084c5f882b118a100865f3862302fe000c15b8073002e1fa437a86f70df2035402f802d02ea2f5c02b8108802f017c2cb817f003a005c3118114802f2f9c01d801700890076010801d05d610aa011cbe70cf219c404885d50509000e001802280a3000c044404f80060262026c0030175012e001806a8093000c02740458006)) (q (ReplayFast.packedGroup 3 0x8400c805f0062000452383150df21bdc01e8d39099a010400281690546013c00b80391bf62fac02a8029134d000602f800100061bdc37c80210032007c00d803d134e013c6fd400197ce011c15180130042006402f8031001e008400c805f0df21bdc0008e1117d60124025400180be008400c800100160034003841500120a146dc804f1bf5003e0638081011600d45f5400d97ce000400580070042006402f804d00222fac708841500120a141718d3315c62a7c01b400b97ce001c010801900be0074175804d00222fac70884151a662b8c54f803680032f9c023805f0002008400c803102d20a8c2bb80ad0e3a) (ReplayFast.packedGroup 0 0xbed17ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080080000004800010000000000000a4008020000420200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080080000004800010000000000000a4008020000420200080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080080000004800010000000000000a4008020000420200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 53, 58, 77, 87, 98, 101, 103, 156, 175, 178, 207, 219, 235, 250] 0x4000800080080000004800010000000000000a4008020000420200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
