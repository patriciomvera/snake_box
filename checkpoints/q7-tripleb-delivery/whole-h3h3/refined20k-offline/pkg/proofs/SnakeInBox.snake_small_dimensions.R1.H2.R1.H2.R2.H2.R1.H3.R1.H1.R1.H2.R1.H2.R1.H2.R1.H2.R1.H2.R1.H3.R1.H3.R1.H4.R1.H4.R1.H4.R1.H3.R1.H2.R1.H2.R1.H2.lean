import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ca19431845) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2744680d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xcb58f240)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762744d893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x128820)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xee1cc33863)) (.fork (leaf 0x1722a453889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2644a893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12581a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021fc3783f) (leaf 0x126645274))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbc5712e0)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x5702e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14c868))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf25dd256)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e23bc678af)) (.fork (leaf 0x12223c46889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21dc39857) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb355f2bc)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x110a1f)) (.fork (leaf 0x1ba2744d895) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xeadce252)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea3544a855)) (.fork (leaf 0x108a0f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ba36c4e89b)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xdfdb824c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xc3d802fe)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x15222414809)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfb5ef25c)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ce19c31827) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xea1941a825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xde14427847) (leaf 0xcf597242)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c23746d8cd)) (.fork (leaf 0xea1cc32855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1d239c728e3)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4d88b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe75c738c)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1be33c4f88f)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2644b893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdcdb2362)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e639c718a3)) (.fork (leaf 0x18624c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc05792f0)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be27c4d897) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12d82a)) (leaf 0x10d1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1ac3284d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023c4778d1)) (.fork (leaf 0x1a228448889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd65a5348)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11b806)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2844e81d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xee5d53a8)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61dc39863) (leaf 0x114621440))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17e2ec578ab)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722844c889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe2dbe24e)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d239c638a7)) (.fork (leaf 0x15a2444688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xc758730c)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844f899) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12f8ae)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be33c6384f)) (.fork (leaf 0xde1a433827) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x14227c1081f)) (.fork (leaf 0x16629451883) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c72869)) (.fork (leaf 0x11718d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xcd593242)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21d439865) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ba36c6a8d3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe65c5388)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023fc4087f)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e638c698b3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xdbdb035e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e6394718c3)) (.fork (leaf 0x12622c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11d80a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf45e1258)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a233c64851)) (.fork (leaf 0xe21b435865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbe15c27847)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de39c6786f)) (.fork (leaf 0x14224446889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd4da2246)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xee1cc33837) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb5563234)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023f4768bd)) (.fork (leaf 0x17a2844e88d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xecdd2254)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xee1d439863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3945a8a5)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722644b889) (leaf 0x14585a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19623c45883) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x11f88e)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844f89d) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfc5f13e0)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 17 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1b435863) (leaf 0x131832))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da3946686d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x140850))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xd159b244)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21d42a835) (leaf 0x138840))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb155b2b4)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b627c4d81b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1298a2)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ea35469895)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110619430))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x17e2dc4f897)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144858))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12689c)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d2394628a5)) (.fork (leaf 0x19224444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11e88c)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xf8dea25a)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1b23542c855)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f63d479873)) (.fork (leaf 0x1a625c49883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd85a9248)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021f43a86d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb956b236)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x85)) (.fork (leaf 0x17a2744681d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf05d9256)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13e2744d88b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe3dc024e)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2344580d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x120890)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c48821) (leaf 0x151872))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xff5f725e)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ca1b432845) (leaf 0x1308b0))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227448821) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d239c728c9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x121812)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ba36c668cb)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762744d88b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe5dc4250)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023e440879)) (.fork (leaf 0x1622a452889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f63cc69873)) (.fork (leaf 0x16a2744a893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdb5af24a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1ce394718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b846))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbd5732e4)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7506a)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12c8a8)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233c66891)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x20230440841)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16224447889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x123896)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1dc39857) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb4561234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023f47d8dd)) (.fork (leaf 0x17a2744d81d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12a824)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be35c63857)) (.fork (leaf 0x1021c437831) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f636c5d89b)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13225c4a889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xea15429845) (leaf 0xe05b924c)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19623445883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xc4d82302)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14227c4e899) (leaf 0x14f86e))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfbdf025c)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd219c32849) (leaf 0x103e00260))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x122894)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc738e3)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe7dc838e)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1aa34c62895)) (.fork (leaf 0x1de1bc3582f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x17a2d44e895)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x146685286))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdd5b3364)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13224444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xc157b2f4)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x11620c05803)) (.fork (leaf 0x1be27c4b81f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf7de825a)) (leaf 0x1181cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 20 4 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3d479873)) (.fork (leaf 0x340580a012223846010) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x124898)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e42c839) (leaf 0x13a844))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb8569236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023f460881)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12b826)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe618c29833) (leaf 0x114e22442))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe35bf24e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19a2744688b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xea1541a815)) (.fork (leaf 0x1822844f891) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfedf625e)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 14 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xda19416825)) (.fork (leaf 0x1662ac51883) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15e27c4888f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xce595242)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d439855) (leaf 0x1378be))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17627c4d893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xe6dc638a)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ba3344e88d)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xdc5b1360)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e639471863)) (.fork (leaf 0x18622c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbf57723a)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2402803004003004)) (.fork (leaf 0x1be2844f897) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xf55e3258)) (leaf 0x1b633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c234467851)) (.fork (leaf 0xe21b43582d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1a224446889) (leaf 0x141852))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd5da4246)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1dc2b837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb6565234)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1422744681d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xeddd4254)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61d439863) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee39c5b8a7)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422644a889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12781e)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1962ac45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc6d8623e)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c4e821) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xfcdf23e2)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x105603262))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca29451825) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15e27c4780f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd1d9c336)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1d42a835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb255d2b8)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe9dcc252)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba35462855)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee35c5b897)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148689288))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdf5b724c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19226444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa213425845) (leaf 0xc357f23c)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x12222408809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12e8ac)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b635469893)) (.fork (leaf 0xe21b42682d) (leaf 0x133836))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xda1ac32863)) (.fork (leaf 0x15229c52889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd95ab248)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023846e8d1)) (.fork (leaf 0x1021fc3b86f) (leaf 0x125643484))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xba56d236)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x87)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf15db256)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be36c698cb)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1368bc))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ea3946a8c5)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe45c124e)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2744888d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xca58d240)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844e899) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd219431825) (leaf 0xffdf825e)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 18 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ca19431825) (leaf 0x130830))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844e891) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xcbd9031e)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1a233c668cb)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b62744d893) (leaf 0x14785e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1288a0)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e635469893)) (.fork (leaf 0x1da1b42682d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c440871)) (.fork (leaf 0x1d22a453889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2644a893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12589a)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbcd722e2)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x6704e)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12c828)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c668c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x106605262))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14224447889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x123816)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21dc39837) (leaf 0x11f637270))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11a804)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xeb5cf252)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c437851) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be36c4f89b)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e27c4b817) (leaf 0x14968b514))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xc4581300)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfb5ef3dc)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2a4528a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x122814)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c23746d89d)) (.fork (leaf 0xea1cc32835) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe7dc8250)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de33c5788f)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ae2644b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdd5b324a)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x18628c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc0d7a2f2)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13e25c4781f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xf75e725a)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 20 3 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2bc538a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c4768b1)) (.fork (leaf 0x1a22c448889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x124818)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021e43b839) (leaf 0x12363f272))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb7d68236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x2023fc60881)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xeedd63aa)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1722dc5a8b3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22844c889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe2dbe37a)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15a2744688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc7d8830e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13a2540e815)) (.fork (leaf 0x14227c4c821) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfe5f525e)) (leaf 0x1a233c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 14 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ce1a433827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x7a0d416825)) (.fork (leaf 0x15629c51883) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19e2444788b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xcdd94242)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21d439835) (leaf 0x13783e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b62744d81b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe6dc6250)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b635c69853)) (.fork (leaf 0xde1ac3382f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x17a2b44e88d)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2744c895) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe214426811) (leaf 0xdc5b124a)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e6394718a3)) (.fork (leaf 0x14622c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11d88a)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4d897) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf4de2258)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1c234467891)) (.fork (leaf 0xe21b43584d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de39c5786f)) (.fork (leaf 0x16224446889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd55a3246)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xee1cc2b837) (leaf 0x12163b272))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb5d64234)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xed5d3254)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61dc3a873) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c578a7)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b22644b889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe0dba372)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15626c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc658523e)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844f89d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfcdf225c)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac3184b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3945686d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xd1d9c244)) (leaf 0x3703e0600b91682a04c038)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d432855) (leaf 0x1388c0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb1d5c2b6)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b62ec4d893) (leaf 0x149862))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe95cb252)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ea35469855)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1be35c4f897)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e27c4b893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdedb624c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea39462865)) (.fork (leaf 0x15226444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xc2d7e23c)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14e86c))) (.fork (.fork (leaf 0x10218428821) (leaf 0xf95eb25a)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 9 5 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1da1b43584d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x20238440861)) (.fork (leaf 0x1ce2dc53827) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16626c49883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd8daa248)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023846f8a1)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125643274))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb9d6c236)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7)) (.fork (leaf 0x1ba2744681d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf0dda256)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13683c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da394668c5)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe3dc037e)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15a2744888d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844e899) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xff5f73ec)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1422741081d)) (.fork (leaf 0x15629451883) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c728a9)) (.fork (leaf 0x10e18d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x121892)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1be36c678cb)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b62744d88b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe65c5250)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc3582f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023f44087d)) (.fork (leaf 0x1722a452889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63cc59873)) (.fork (leaf 0x1aa2744a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdbdb024a)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce39471863)) (.fork (leaf 0x20220438861) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbdd742e6)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x79072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf3de0258)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1a233c66851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x107607262))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xba15426845)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de39c678af)) (.fork (leaf 0x1a224447889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd45a1246)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c237c6d89f)) (.fork (leaf 0xee1cc33857) (leaf 0x139842))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb4d62234)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ba2844e895) (leaf 0x14a864))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12a8a4)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021c428831) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da394568a5)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1422644b889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xe05b9370)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15623c45883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x11f80e)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xba1340e80d)) (.fork (leaf 0x14227c4e891) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfbdf03de)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xd219c32829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da394668ad)) (.fork (leaf 0x13e23c4580f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd0d9a244)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ea1d439835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb0d5a2b2)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17627c4d81b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x129822)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1aa34c62855)) (.fork (leaf 0x1de1bc3384f) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ba3544e895)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12681c)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3a472865)) (.fork (leaf 0x15224444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11e80c)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x12620c09803)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xf85e925a)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43582d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f63d4798b3)) (.fork (leaf 0x12e25449883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x104a07) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb8d6a236)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x5)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12b8a6)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b235464859)) (.fork (leaf 0x1e61cc31853) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3cc5b8b3)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13e2744d893) (leaf 0x14685c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe35bf37c)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x120810)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844f891) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfedf63ea)) (leaf 0x1a233c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ce1dc33863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x15a29416825)) (.fork (leaf 0x1c62cc51883) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xced96242)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1d439835) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63cc6d8d3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b627c4d893) (leaf 0x148860))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xe75c7250)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x17e2bc4f88f)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdcdb224a)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e639c718c3)) (.fork (leaf 0x14624c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbfd782ee)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x640a813024043084)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf5de4258)) (leaf 0x3943a8670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 7 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b435865) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de33c5786f)) (.fork (leaf 0x16228448889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd5da4346)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6789f)) (.fork (leaf 0xee19c2b837) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb6d66234)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ba2f45089d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee5d5254)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc31833) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1622bc568ab)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1722644a889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe25bd24e)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc758723e)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xde13c1780f)) (.fork (leaf 0x1822844f899) (leaf 0x150870))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12f82e)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 14 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e23bc738af)) (.fork (leaf 0x19e27c4780f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd259d338)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xea1942a835) (leaf 0x11e635270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb2d5e2ba)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x10ea1b)) (.fork (leaf 0x1422744d895) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xea5cd252)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa3144a855)) (.fork (leaf 0x10716f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x14227c4e89b)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1922a444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0xda13425845) (leaf 0xc357f2fc)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1322240c809)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfadee25c)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b635469853)) (.fork (leaf 0xda1942682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xde1ac33863)) (.fork (leaf 0x1622a453889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63dc79873)) (.fork (leaf 0x13a2644a893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd9dac248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021fc3b83f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbbd702de)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x4e01c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf1ddc256)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f636c6589b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x10813f) (leaf 0x1de39c678c7)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e2744d81b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe45c1380)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1422744c821) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xffdf83ee)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 14 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x271c4af89770a11145e40c8a7f103914264e38957151e254a283c8cf11a20bc2282c82510460bea281c981138d0f861f084868a03170c4df44f990da21bc17d44ed8b8e26fa275c2d105d913a631a88d10c21139e4e0868914d61a0a272c10702120be2271c78d120a2382270c35f06ba0bb226fc9bf0782020c06d435986b60d6417644dd86660ce417c44db9c6e391a1edc3db196513661ed8cb089af0f6c65744d587b632b2269c3db19550cfe19f8bce89a30cfc5e644cf867e2f2a266c33f1791132e19f8bc686d30da45e044c986d22efa263c3691779130e1b48bba89830da45dc437186e22e8a25fc371174112f61b88b9e89730dc45ce44b586e22e6a259c00b172512b61c88b3c89530e4459d44a387222ce223ac391166d11ce1b78b1a86ef0ddc585446f86ee2c221c3c38715f90e4e1c38afa869b2bb41c9834d15bd11ae1c98ada80b326ec02c446791062a1c443446593021e8c4794463908e22a4440446193821a24529868688bf16544ce873688bb17d42fb89d288b71e2c48288e288af1e2c48287bc88a70c4c2a4883d0a790fee6628cc70f490f6e653800119510f660c089c084f709d413d89c10c721bd21ebc08300f10e361a883a305560e721b9cb13011e2c521b8cb9706322e621b4cbb50c762eda1a4cba5141e2e9a19fcbc306462f12196cb8317022d5c5038b5881cf039c5b6400b80162df45b6832f00160e3c1c88b7d065a2cb459e8b4f00160e441b78b7d065a2dfc5b28b6716ae2d645a58b3b07ae2caa197cb41140a2d0a196cb6d164627e4592400b87b20cfc1c88b3f071e2cc41c68b2106ee2c441b9832f06920da41b8832d001639147218aa08017002c557432d865a2af21b8c371158d0da61b48ad486930d24572432f865e2bd21b9c37316050cfe1c8838f06de0ddc1c38b5316aa2d0c59e8b2d165e2c9458e8b0b15fa0f6c1a6833f15ba2b7c56c8acd03162b2a1edcaed0b9e2ba21ecc391071e0dbc5b48b6b16ae2d641e98b4f167a2cbc1ebcb1b162627cc58a43d396b22d5c5a08a0116850e4e1c98ac906222b2a1c9c33f15990e46599832116690e3e1b7838d163d0dbe1c7839106de0d3419f8aef15e22ba456e8adf15b22b340bf8aca87230e1c57f438f86ee2c321c6c38d070e0dcc580438d86ee2c3a1c3caf700062be21bbcb0506262c1a1b9c32f06de2bca197c349065e2b8a1a4c36906922b4a1b4c37106d22b121b8c37106e6390c7208a9e86e7002c5564371865a2aea1b7c32f069a2b82197c349065e2b421a4c36906922b0a1b4c36906de390471f8a9c86df002c5554369865a2ae21a6c32f067e2b3a197c349065e2b021a4c349069a38fc71e8a9a869b002c5544349865a2ada19fc32f157e0cfc1a48e3b1c722a5a1a4c00b15490cfe1968ab2865f0cbc19f8e3d1c762a6219fc00b154d0cbe55a832d93762ac2005c9b7154500260048a4900150cae0048a4700150ca60048a4500150c9e0048a4300150c960048a3b0015001e0048a250015001600289e3000d0c8e00289e1000d0c8600289df000d000e00289dd000d000600089db00050c6600089d900050c4e00089d700050c4600089d500050bee4de89b9139d0be64dd89b713990bc64dc89bd13950bb64db89bb13910bae4d3800a85d3269400542db9346002a163c98f00150b16498800a858722fc00542c1917a002a15fc7b9000d0af63db800685771ecc00342b58f62001a156c7ad000d0a6e3d58006852f1df400142958ef6000a149c77900050a463b9800a851f193c003428d8c9a001a145c645000d0a263218006850f190400342858c7e001a141c63d000d0a06305800284ff1824001427d8c0e000a132c575000d092e2b98006846715c400342218ade001a107c56d000d08362b480068417159c00342098aca001a0f7c539000507ae29b800283c714cc00341e18a62001a0edc52f000d075e295800683a314a400341c78a4e001a0d9c525000d06c629180068347148400341a189d6000a0cdc4e70005062e271800282ff13840014179800e137c0024177800e13740024173800e136c002416d800e13640024157800e135c0024155800e135400241538006134c000415180061344000414f8006133c000414d80061334000414b8006132c000414980061324000413d89720022092c4b30011048e1eb800882430b1c002411f858a001208bc2c300090416160800482030a5c00040ff852a000207dc293000103c6148800081d30a3c00040e1851a000206bc28b00010356143800881a70a1400440d185060022067c157000902be0aa8004815b054c00240ab82a20012054c14f0009029e0a68004814b052c00240a382920012050c1250001027e09180008123047c000407d815e001203bc0ad000901d6055800480e702a40024071814e0012037c0a5000901b6050800480d7027c002406980ee0002033c07500010196039800080c701c4000406180de001202fc06d00090176035800480af019c002405380ca0012024c061000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1a4c602493387d60bb2262c009098922ee45d8aea8947128c5ba487d90fa382a498c87d1c1124ae2518b7686e70dcc58b486990d22c9a490c03b00c20c1a340c6811381244e68c833b1a351c26628870918a5243644e874f11061f1c178490b9382146c490867e822f0c1408b830691d31a7c0d682fb000a0be246ccc8d0ed6322a466cc5f18a2288c62948279a32209c68d48bf8ac6026c37948bd937e036c4fe80d88c870a9c1bd45cb938a0fcc2cfc44b0839061e0c389c0883b1094516841c81c726fc07189e701bd14ee126824289df158429d44b388a2109a254c253047911ce129823d07a707540e982ec872315842eb438f8c86271a1b8c9c10c7219fa1b7c13904ba057a1b4c31109dd0d2605080ff05d90cfe41e883905e1039e1d283a113a1031e4428a891101002e1a488bd067e0da41bb8bb306e212a4239800b06de0e3c1c88b9317022e545a083d301ce2d0c5a08b8317022c4c58a80c70b3e26fa073cb1b165e039c5a18b830b962c92073cb3d16562cec5a88b6501ce2de2239c473169612cc1968b60895312cc19684a916ca2dec0058b94917b2f445ed434997da2fac45e834917b922f61bb8baf0992134425fcbd117b10dde25f88bd09462dec1bb84a916cd22f65c884a316ea2db45c78b8314122e02251c37716c62d841e98387869a2d1a1bbc34d08e62d321a6c4a3117a22fc1bb838711760d3245fc373163122f64348b2891772b9c28f8ae8800f32640038c9a9173334c0028cd4914b33843e68ce29147360c45b8d848887376c2218ddc90fb381c24b8e0490e7389c1958e28895b38bc0048e30895311cc5a884ad10d20e3c5964473895221cc1b9847290e721a459548718ada0bc43e4888090db271c2e1856d129d21a65918563164915c631c875b0ae1219e042807890cb0d4414f8382830713cc2df4181938e255c4ac88510b8502964e08181014a060a180c30105fe0e0a431c2fb06420be2430c9c712ca1abc4ab485b85660b5c14c47cf938e20ec3e748578f9616ea427c497126a121241ac7050e061412419c2bf057623822bbc7d50aee15e4178482d8aaa176411986f88d07270434187ef03c60bea3fac8e314fa23923f7c9c10cfe0a1434147ed869e0d1417c47df93821d94319867e8fb7025c17c47d9938e253c5458956890312044e34105872a04141cd47d78872058224bc967092e271a13fc9c71196254c13f88e08fab176c3d387d38bce0bea3e8c1b703720bb23e7c963118225623ddc42b086a27422e2c5c5137d1ee64fa81f88f6f04c40c681648f6b085409881fa89cb139417c803901c91ece24c821903ed1ec6215834306191ebe10a81b7025207ea20bc415082e0be23d6c0bb017a0bb23d5c3f907ee0bb23d4c42d086e27423d3c5db0416175a3bfc49107ce121a301c21705f1180604680da8bfb180430189d28bf7241c4818901120a0bec2fd85fd13a51df66e089091b851dee4448a65111519fe33f89c08ef327142128a2f083d1dde4a7835306fe259c24a89568bff12ac2ff4775933a214c2cd88808ee723343684771814a0be22b6c8530ad91dbe3e282f08e9f21443a747538c6a0bc23a7c7c511051d362c1885311051c46388870b13a50ae622482b88d0b1a1c52786848a4b127c1bd44559382149422a8a1303090d861b0857d0d35191e45886468e97302460f421b98a2086c62947438ca614ba15cc2b9066115be318856e8e63155437c47198c6e1c62391ca510bc11c864e283ef08921b4238fc9c507de112c368471d8b06214c44445c792f2171a38dc53f0ae9193644e864c8e33260c283871791ee29fc47d470d8cb21b9e30c86108c8f1db432346d9938a107451e84208da721cc4e946d1883a2712367c9810a0e23da366cdef064e37c2331c89d0cc51b2e50f823c8d830f9c242469b8f822222347cd590752356a23fc35308fd1a261a984808cf734dc6a246739b1e0c946c8464b9c22192a337c3ef08f519b651a84828ccb0f9c23e46638afa1f04444864f951e16ea326c589133a1f0444245f78bee386a325c5f71c311926481890113a514e632986350a71191e4cb89b08c8b25f44bb89d28c87121450e847a8c7b18f42ee4641847e286c11d463f937e1d142bd85c08c7b293c2ef461d933225f43b189b08b4f23d454a88f88b4316842d385dc8c1f15dc29e460d8c420bea305c49503761202304c6b10c21181e24a84808ba326242e846058b12267444345ff8376121a2fbce150652385a2fac63911e5175636486c705e1174e4c185d18c721bca2dec84f0b79168e2d185af0bb9173e2eb8a5f0bb1171e4bf89d28b871b1436182f08b7b21341784189831227022ddc57d0b7322bc44245b5838208f22d8c67f14de1a022d6c817150620522b3c9bf0e8a159a2d2c78f12c6237a2c5c50708c915d642986c50b0614f22b9c8471152222a2b8c6bf0adf260c379456d90a20bc22b5c6bf138d15a613a824487db0f9c1f68465138d159e4df889d0b1216fa2b2c2cf05960bb22a1c9c1028e112c1ec44eb85a613aa29dc9850de514e618c86b70c2e184229bc96912a114ce31b82f08a63093c0e082408a5f270431a867e8a5b06d4122452b874e0e8c17c45298a5227440d4818f0d0114a60c981af0d01149e32984e88a4b249c494852383062702290c009132e248c4be89b08a3b) (ReplayFast.packedGroup 6 0x14aa51cc905146b241c17d4a1f88da287a515c191007622b2512c9f50701288624a8a1f892e128a50ec7870db924ce1f489328c0326fc12e860094370a7c14c413382660592509c9c7092a07242404a11892a02141bd460b8c16271a507c2a1053128260c681910a55281e0a0898c940b10fc09b815e940306340c882f893fb124424349f984de094c12349f784ba04ac0af49f3806625624f4c8c911960bc23cec8c90f3a1ef244cc899112a225c4df8439007a0c1a4f3c22903e113566cf8d7b09a9278e6ae8d6a93c334ec6a749a99a76352a4d3cd1d1a61001e0038d08934b33cc68448a599e6343a269c4d31149268e62b8c6a9343315c638499f8e363102474cc2d188123666168c468e331c6460f44b5896a2fea45dcbe117f522e625a8bf489872f845fa446f87f6236468f43fb800e22e4685400787f611bc261800719790fee1fd8cf488df21f423789a9190521f643989a718d921ce43189a518b1218e38d89a318851c6e38d89a1185d1c6e38c899f18411c6626588bb1815132e25a84cb17ed0f5e189801306b20f5a25ac4c1096a2f8a016c00f001a0c44027856500590d161a78829105e0d14431470d8d32069447446098cba231418c86350c361822366c14f02961c62264c3130aa21c6a25bc31911961b1c386405b896e016a1a6c34d09910e4e1a68b71072621cc5c444c1869a13043668b728887110c43e49ab935621f24efcdbd1b9927766df8dca93b736f46e549d99b4a36ca4ebcda51b6127566b984d8939f35546b349cd9aae35924e5cd551ac9272669b8d469387345469449bd9a2e34a24ddcd171a5526e62678cfe87b731dc1ed49b798f20f6a4dacc4f18c526ce6268c629363313c63249af984e30e2005c00b182d13460058c1489932dc4260434d89920d345a444c9968a2d7a256ce1d095912fe70e8e22817302e45ff446b81722ff2005c0b9001630021bbc46b17c902e64d784bf09a2132405c8377176126be2358be8935b11ac5f344ad9c4212b22fbce130bed21f6700887c926337f449844439bb2110a4d5cdd7088521a66ea88689147374c43444d99b02136226bcd7f09ad19ce6be867311463622339c6731b29236668388b987f633c2267ccc3099d133666084cc898f32fc26348a59976130a1fdc007114a22e465c83fb199122e645c8cd6914b229467243db99120f6a25ccc87097111d6642847489a7320423740079352134c0038c7f11b2323a003c007193926a663489a798aa269661f89a39856268660e899f980e22ee5f984cb896a2f7a260cb87072512d643988bb099613045d48b85096922ee5e88bd290e72dbc366cb4516b50dce56c837289b72b5c1b944ad89b612b44398e2c895b12b471a44db89b61b344398e2a8d9b12b471944438d9a37b42218de28d9b1b346fb486990d237ac2218de090d31b346fa44d989b2228c6c644d98ce6366226bc4d71146362a26bc6731b2d135626a88a31b0d13563398d92899f133c26a83fb19a1135645c8cde899f229467644cd899a133c1fd8cce899f22e466e44cd914a33aa263c4c7099a0fec66644cd9172336a263c8a519d1130e26184c707f6332a263c8b919b1130e4528ce687b70f6c26188d9192d130e0038ca48973136425c88d9192912e60038ca288eb135c23a88d9192511d60038ca088df135423788d9192111be0038c9e88d711ac26780b9175a131a235cbd117ad0e4e1c984cd098612e45d5439397a22f521b9c47510d20dcc237839308d622ea42dcde51252379a29ac0030d3e1174286853488ab249c22a442188422712093c3190282049a3c0c24d026e07e236ec0010f921e7c3c046db8dba1b6c47940798626020403c47b98002216a3dac21502621ee43da46c1938e124436046e786321b9a2fec313013601e22fdc901120617f42fd49998626020c1aa80788c8f0c640a181268013002432347438e862702307c3130c1d0fb61ef83ec8aeb0c4c2ba461d8012187216ac2d508c509ee138827a9323093c2964457800a115a274c31909d1149e18c8526883b10744e24867817e0c4c04c8355037e219a496c39f13ee0e62468c88314c6222a456c1611416058a3b6c76d001224b445a89b08a73234429c40b1864202c2241c483138d11ee23d89c6890b12144e346878d0e27023dec0010f010ca61948990897700143de432b865612ea06fc0df137d16fe2df89be8b8317044df4521915a148214cc0010531263e0018534931b0c6409343dd864a0f72328c3230ca125e6189807881b303644df40db81b626fa06ec0dd137d2566188802c830b06144e042c9800a0b220acc32302b1109621289c4883f107c4e24423884627124abc4211389184618c861092a7254c4e3495592ae271a4a7c009136124ae4a789c68a7b25644e344bd92aa271a251c951138d11f623e89c6870f0c4c29e40b9897a02e45c58b8d17062e04196838701722e2c5c085ed17050e1e4df810f16da2dc45ae8387065f2d042cc8b42817324ac2518b6d065e128c5b68979125602e41c38b5f168a11d4434837308de0e4c45d846b15ae27a456c497989462db449589bf16b22d7405c8386865f2d5c5ae832f070d02e65a080b9168525de0da897384e2091a4b3c8970b12119a4afc2d705b20bb231fc9bf09fe18fa4a4c881150a221a4a2c9c1027e06340c446939806))) (q (ReplayFast.packedGroup 6 0x3484691882719de26925c7c98312552e3606d806f01b906966018c05034a06b417c4a2587a202741ca486586a20a7c51288648fa717943e94b8b82be02a40b04b89938e260c0c04a598bb629642ef4b878f8222744424b8583e602ac0fb4b7f85460c325bec51b0bb5042e085810d13a12dee1a882b714352de63b08aa696ef246c16689568ccb271c2488664969b04dc599c03502bd284e4e38b3307f2284c3d54b33938e12542418485038a0d62509c3591425043e19684c1021e2db257cc5910cb6145427b4303860628b4185437995f20de2598c08d169a127c57cca3306f52b461a989d5892a0dea45cc8af0b2a220238cc32305f5136e26d8bef137e2be45ac88b913821d2c594871886ef136c5f889c117ba2bdc1bb8bf91819216e42d8ad0935b2cc44ea44d596662cc426a4673966219ca439c4db1359134e56c84d2898f2b64263437389b60dcc4398c70899b2b6426649b995b226e2235c4db08d52dd626d8376896b0dcc26d84b48173136c05c43fb89b62b641b983fa800f0dcc26d8ad9000d267e26d8373133d218e26d837310c511be1b984db15b211bc6984b7386e6136c45c487d89b60dcc43e4b7186e6136c4398c6a96df136c1b987188997136c1b984ca8983136c1b984c0865b136c1b9832c8e37136c1b9871b188d26be00589ae9357216c4d5444390b6110a434c85b10d1228e42d88a293b32ccc4ec49d79666275a26bcb3109ad13665988d7509b12dae5998da096d32ccc6d145858b0216141784145828a26324c8c27113212d9e2c7885311012d960af805702c92d8e0b6850d0fa92d8617d8a390f3223e25afc25302bd2d7649486d09083210442182f096b7112c0a183d896ab260c581c96316052d4e08f82f8868b34641a28d1a96a300cc06d4b4f8a36249c40a43b198a208a462943ad875a0ec44e84b4d811a127c1bc4b4b938e1afc4c2892a9693093c11e4b47930618e437d4b45970617b45c04b439472230438b4b41918228e44724b3f84de090a59ec78d05f5090613880b704812cee21c8337883e28fc4ab4335866a0cdc4e84b39938a10e42114601937e00f41e08600966f27041378147030d2bb624f8aec966b09bc1224a738dea29cc37944d18e8a02344df400b89b613440058af717dd002e235800a9667366c4638d9c89b72e9409c8ba686e7136c0208372966335e41e18d76965f163c2ad8386884f11242134b2d8b26144c27b4b2b937e02f4129803101b52ca63498bdc964f252c4a088f2808b0114017895887770eec1e289d082670634099482d8aaa20b437985150a652c962b1856107312c8e2c9851306d12c8615883a31259043e5c1810f170117c62f888fa963f1e1446f4b1d8b1e164c1784b1b809e2c660188958962f0f0c444418b831605fc2eb4ac18bba06c42eb4a55937e179c27e8ac114aa170258ac5e90bd6274a560cac1137d2c4e17d850f0fa92c462f285550bb9183e2ad860e961f09d43204b0d806a2562585c5610b9d16c62d889c096131e7c178409393821a34317868080f7024c03d45f1856a23ca244c4a10912121a2f7c5f10bde274a583c253047d2c164e28433083d2c0e46089529603260c5554aff9252206257ec26f04752bee34682fa95db0234576473198a21c4c62943939a9a357a1a6c505106a1cc2196c34d065a0e4a57cc4db007e0dca352ccf71a19037e60186a51809014e06f805301b52bde601819518090ece6ac83b31ab52bd64e0862f11f60a343434af38e2a0bea0d9c9c106e218e40d94af198061a7c6024aef985230c2576c13703e52bae628871518a50a1e37c82870de5116622c89c095d3072c0e682ec95cf06f40df82ec95cb143c40c470798061a6460244ef930a158427782870df106ce0d986868e031c043834aab8e062aaa571cb8317022b8608a811905f12b7e30882f08f2f0bec27c879710d51c1e38389d295bb350456dcd511ac101ee03d897895b332d41548cb695af09d411d4ad58a0a0bec3cb881e95a736e46e34ad19356228c2fb8931097e192c25645d9838e07842ec47058e0a0bea567c27713a12b36329865705e12b2e6188c4495931c142ac86f8958f22cc2b0851b0bad2b1616482f8958718b438186fa851f0a3c14486fa958313f42f385c4957f27142198778957b17942ab85dc9577271c0e0849508f92ae64e284510da12ade31c856113121bca3f4c74515491f8e3f187e911cd292651c8a48956b24a44ab4ab39126227c3244ab19252114440a47898f121b72557c439007a0c12556c2f115360da2555c6310df52aa62b180990bad2a9e39f8aa58caa1cda551c92912ad28360b08a0d02cd047649484491029046e08e811b13a12a864e384ab0c152a7e2aa85e50bc52a764e0892706e113d627a83689537197c32e82f09533158c04e85d68f231e0c3c887bc952f1e9c2ed81e114712a3613782468d07205440c82ad0d052a2e38f89c09513196c32c82f089ef13dc1b443e387ca0f8c1764a83825629f60a1898c94df04ac4c64a65864614aa531c595137e1d042f2854b113a140252fc20d046617723c7c9750f1e238252bc6590dcd294e4df854d0bca1402527c2fb0a0a1e6440f4a4991ce23943c5862305f5291e46188c505e129163c287bc948715543828a3b8dfa29b437c4a1d91862872258c4ab096224aa0cbc197033a) (q (ReplayFast.packedGroup 6 0x257458a4cd385f214ac151838099a302541ce47198e320be2667c43113892bfe2248afe85330aac14c4ccd915e1a0a246c48d0655332e4e283ef08452ec64238bb08827051c2094cc9849a2a32663c885151e2222331c8af0cc5331622886d88a6f271c41d8536998704dc1268ae7010a07ca660c9c7133a211c4954cbf807a2d7a65ec57b0e821cda65dc1c906be026403c4aef98be23343848aee9973127c0f94cb7892e25940f94cb5887610c43fa4afd938a10e420f49ff967e27fc57e46a798061a9c6024cb39a3220bc68d4cb1938a10e420f4ac78eca2b1a657c48f065532b63e5851910292a464798a9111e932ae58e82f10f8e2222654c99d029605242ce89ec994f016c0624ca5800a0bea5bcc99d0d6a2de25fec06f17f9328e04380e4994315742eb4c9f938a10e43bc46538296053c32986190c66326264ec99d174d1ae6454869a8d6f086410989d08d1b1adc35c82f08c3f187c381868d0ca10ef61e483bc98fb18dc3084c7b8b2631da608c3571255292e4e0826f0a8515364df854d1496294a56ccc7d04c231ea05ccad90172285c5fc40b98172304250bcc03180a2fc450b8bee993734bc1ab8d2c993327a456f48dd91ba2a4446f45f9892e258c1bf45f38be617e417d4145836e0fcc0a24c97811a09740f98a19943207c264ac929089223ea649c76b0eba1902648c51505e1323e2b08ac0991b271c46089d88b23238453d88e48b1b16342c882f08327064c0c789d09917151c1c34c8985f2180c045806f00ea01ac05846cb8d9608fa4a7c987129d321e2cc856d110132164e0851b16812a360da8a8c99071dac13786f8990315ec39b4c7f849e1eb411e4c79811a07ca2a6c54d137d2d064e0876506e115362a685e50b892cf64b18a3916822ea43108b3c961722cc58549f583f227d40fd4a238a5631aa0cfc83b144506660cc819f0a5531de42388ab110131c612687b698db31441128c5298d70e044fa838298d312741954c13847a280c1214a2392c627624dac9c70926120a4d8c9b5136231446298c49144630f2605c7ab08f52f3e4b288de911b225441d888c9773093c5b4c1c1048d29de4e089270e8527664e384a314ee14f24ebc99d0479191e097864689b313644ec44c789b2275a23ac475098d11ae2358c1095b302e460949d996d22762267cb691b5d13362668ad9099e34025b1c4cd19f924be2668cfa89af35c426b4459925e1162518c15718151e563ca8a3094f329e45dc4b2d92be0bb44998bce8caf195c5964b5582ae2d8a58dc0b516352cee59d89c496072c0c4e34a8b96aa271a3aac57b0eaa17a42ed478991861e22426c65515151e76426879c92a3271c4b188c112a127ce16989f287af00341eb4b7b85a20fc45bd4c6590521fb44178718835721440d54a7d87d20d4415087b88aa30fcc53e45418d5a15042a883868c2f1ac430b86590c21287641c8a1c98c7125c49c8480917721cc45d45758abe15d2630c8970afa221a62cc9850979315e1f883f305d931563ad8a9b0e6d313e4e387ab08f931362e18b54988f1eac14c4c4392c6271a620c9e912a530fe2c48c398eb61afc3f44c2f93021422616c9c509d630ae218841e984335bc26b4c1f8a3619fa60ec05112b1305e220832a982b094412489d0981728e431188e09813186c3084c078be20bea600c24f03ed2ffe05f80c105d926b64d689d696df132c5b7874b15ee2fba036c897110d01ae035806d03ed2ff64df808701c52fee3e487cb17e52dae6af867396d635b4339407580e601f40fb406f80de01d40fb4bf7937e140452585c495f71a4457d4bf58eba1cda5f9c6bd0d760bc25f6c021003e2b8c5a289be97d70aa44714a31948e1e0c3de49e39a3228c468d44d593c613525cecb9d0edf1f1c3b74be980aa2702241c9c708fa28dc2414819915e146c40c4bbb977627025f3c8af0bad059e0b389eb02c92f962c185450d5a2f62090c12105f12f8e0f9807103f1298661e8709188a316a087c9bf16b2043a2b9c46314c215ca5f0c19102d1222e4458a611101180e10a860297bf12542434bdb908a21241784bd99092157c1c34bd7801a0b4c0198bc897ab00cc18248cd98c2233461e8c448eff0d4c255877e8477090c4ff823a97a723045e8ca3911f51ece0da87b2979f0acc1a88a0e979b03044ac4bcb853e0c3a5e4c2ed0f5a25625e3c5190cae2f16279836897870c6427547318e622bac17d44ff937e227427f85c0978302fc4904a2784a60582464c8c911010c261848a27060d190e1e188970c85248604c8978877b0ef44e84117822e248417c4bbf8786221a5decb691b592eee22883d897731d3c44187c70ba92ede15182f8976b289c1bf4bb38b3a166c1784bb1930a256a5d7c7a5125928a61cd8a29073127c61c189f106f92eb619289d297571d743794a6b91fa29ac47b4ba992c623045334ba588722e92533c8e114ce239a5d3c6bf1306256a5d2c03d02bd02762b1809d0ae12e8e3d087bc974325944ad49ed88c622a4464c7cb10e106ae46481aa830b27040c289ed030d2e7e095825d03e52e762c4889d11051f161e08aae8f0f0aa43c3837a83571f1452241a7834e06ac0734b9b80720c1a5ccc92708c92c7e17889e9163d2e5e1e1889506f5159e4df84ff0acd2e56094813b13192e4e1bf8383010a0a7c1764b919a06) (ReplayFast.packedGroup 6 0x2e426eac031137d370e57382469b13375410d8c5a9a8f00f46a349b5936a271a15fc2bf1b1131ce63984b89b8337044848dc2981b303461144098812101a5bfc33316fd122e245848681330d7c04c447f892a11fa6f8c70d18091ab604b82108a9315243564d219a4234ca6f7c03d144d37b619185f288bb117451c4deb86821ada6f4c4c30e95379e0e281c905d91ab63568b2e932302dc4c844538d5a114a6f2c3330591026604c83949ab71af46c54a0b8c62241c31187030ca107d60fa8a0b03ed35663a58c328e372db45a2871a8f0306d43c043b38e9623a21d7cd591ab60ecc1d745e18aaa178243cccf91a190ebe43c83ae9bc723a44d14de19a4234cc69e4ddf8a1a1a026eeca3911f1376e12681669bb3360c00287309baf300c60281a506421a626eacc3314c12d361268b4c9aaf00d40af4a61987a29846228d5698df35345b547db873e0e6c15787da980f31bc23a4af58e9630cc62249eb96ae26fc5b68b45133d0c36250848b09010c2e18689eb061521f643e84d295a72bd4603485b93b62ef4569885a981318dc6044dd3809a02d44f94dd18b1a0bc4657c51506d1309e61382ec934f00cc0164977806625621e4c263079232ba43ac0b7049e25da003c0071226269a194c87506510af615e829b11f1373635586ad05e1032e06580c90609372e45985610bb936fe00287d285130a2447e4a779382146c53b4dbd825e26326d0cd8d1b4136ce3618db18c6618426d2c67b1b4936be1358249048536b635e8c8a9b4b272c4d64d9394da364a145c2fb14720a2c3fa4d9597de36544e04da3915e22226d0cd931b2114060e885009b3f070c35f824d0479367644b85be9917157c6454d9b85ea22b26cacb731b29366628c83689b2f06d459f4d958e962ca41974d9382da05dc6c04d9196222c4a6c7c16d162536360ab81731b01362e2a3860e9a131e346844d89856a34d234cc6990d3e0bea0a2c12b0289361e13087451ac536162f28d808bc305dc0b987d30bc229445884d8398a208a46294a5b8fa62d542868a5b0bc1360651c88fd0e2e1e646bfc63105f535f6095898c9af718c438b4d7986420bea6bbc6370dcd359e5268d670a0135ce6b982fa808700bc0214d75800e269a5d6cbad13a134d640d8a51103d13d628a84f49a571a640b04c9b90520bea61dc83111522222370c6e10dbe23ca613c4e10f7124c631d87168c9724c43254c19912e20c42be88ab11112dbe41888ab18c10cbe60c832f16dd136e1978c1909b5216e695885a934f326c4d34373865e30641b949c99936272233dcc9b0cf512d619784b4800f0cbc60c8006933f0cbc60c899e90c70cbc60c886296e70cbc5b9487d865e306443e4b71865e30645b844cb865e132a196c32f06591d2e60c874a8e373064197871a935f30644d7400b9832002c6138c3a8bef34ac2fb464b9a56192a699cc9b1a65309660c8c24984730646114259993634d20c7c259031e05926b9c799149e294440d47238e4617726b8c8b30a2a20526b7c7a311f9010e02189589adb18bc4838a808e0b1c0c3824d6b806a00b26b3c3c3060911be096898c87f7306464d832f07f6269c696846e9acb086c61e4d638262059c05781f89abb125c046837888b300f406c4121824211644e284490839355e62e8c2911d134c60468cb698170d4c60846838a562c9222ccd31138904860908d31138904862cb8239016e02f405d8c0b1aae357442989c5115e10745bd845908961eb44e083190ec2048428d8d150d05357645c87cd1675355e4e384a706a611ea605c99d18162712341c7a70d05355660c832f16e62bdc3a549a1934211d26a7c51f07b1352e0968d47887e057a65cc12f197135161ab883b0701302e4e384a706a6302a69fc4bd1526304215bc2b7073104864ce865f0cba21c203bc8af16f9017e03b805f024134ee2ad8d149a6f02bc0fd4d3187e60fc43d64ccd8f4e3332697c137197134b668189e29a5738344c58e0e919b312c4664199832e06640734c1b95361d8439b4a4d8a02293427642298452089417c49b5838226d260ccc190386306a694c9c50872107a68fc8c70ef1347601d83390611345e5de8db89a2b1f243e582f09a1f02bc2954d0b82ee05b451c4bd587822f52684c90511cd34061e08d009a0f1ed467f49a39346134a682c587113a1f1c4424d0180720c3a5e3c5870f962f1a4d4c933083d13564d484d499ff180c17c808b03f533f64828a6693f70e744fd839e99f714ac1a9838490ef0f0443b4cf58876255a3dec2f117b61ef2093c12f024d13061978b6d168a132a087c32f0982043a679c29b057a29aa344c4ab0d1133c64978d108c1712ac1a9860a99db18e42f8892699d70f9c4da421f89ba087c19a4ce999c62712260cb450981339e18982f08caf1f1c32b4ce58ac221aa671c43912ad2a0647c8a8111f5338609c813711bd2ade3b28ab699bf09340e0823c822304441a383dc90ef0a9c59845c58b8a14045fb804104c2057a38cc03102bd0ebe1d788770e311fb668c87ed1a35337623a8c5b18dd336e2cc83c308cd33661a882ec8e171c2c3284cd7815e0be2519c39514660e5a296c24d0a5901ce1bd807307052b6634c868088eb2b6423a44d395b2134a25ccad9097126de56c89b687b72b641ed43fb95b20fea003cad9000d11be56c846e99ab)))) (q (q (ReplayFast.packedGroup 6 0x279e2ea84b084471dac1114087810e279a67ec75d1b351e363c68cfc9d0f1d7435f86789cdf1f4c5fb44a38baa128a554caa9133138c62288ce2990320ec7184c598cf6272a2a3c54717ed0846199833904211ade1fc8e6e867b180c19e86b6959f2c6c17647f58c42241c3fa421d84d62b3a108c21104392dc66f38b7097572fcc5d546178c6e185a306ca3911ca34243064537938e1ad44ce8536836f176c3d3845c824f06dc09347d185da1f4409349d9938e258c4ec46798e8a3202198c9c70d7e316212dc9d10d6e096c0fb40ad815a07c2113c8af1a2a031a025c2f909ba012c19842238c7619e41ec4211844e088c17c413f827e0842742c1c515053a0e57b8c0c821b04341ee4e819b9e228a73fc45b05f529d637a8a750ded39f60e480789cf7188448388e29cf3158427c879b131221aa73bcd1515120bc42798dd09ceb12944e8445d9202240c22e4e738a3e01542eb4e71838a07244af44d790b624bc26b44b3887212ca1e4c43507910e463ae8390994b02dc6524e6f88a21b42652c27517712a5625e8a950945316e62d84b884531c4c65282289cdb37f436a4a6d91fa29b447c4e01931238026a9c92f1aa5135e68884d68c5318a430a8c989cd7055c31186d489fb26fc27e85e70b81062e3ae818a9cd3158437c4e678eba364245fc637117d38ee3e086a91c752d7e09c8b5e9cc7349412c49eb96ae26fc5b689eb168a398a732c57f0bc1398e4d18709068d267e1a3899f1cc5209e4138cee9cc71c244d14e55849a3952730c8c10ba5397e1f38abe9cbb09745d24e5b938218e40d98e578de6395c37d4e598952074c0ea8e508ba7260c4e086390ba62d1c0d98e57841a0a3a72ac13702c92bae5758ccd87621f0a3efc9c10eb6165428d87df1a763332729c433026e2d7a728c9c509d62bf2727c76b0c8139363e68b3a851f23ec2f8828f05f5392e5738c7e9c9309345738c129c8f146c5f34e45886604dc24f840693b327a44ec4e438e62000c6c14dad87a636b2720c8971b4538fe34f86809c67075471946fd8eb61aa437e4e399166384a537ce3914dd38f63d188b3169d328628d87a68b1b1d8432e8a9b0b1a328223ac15708e938ee457875d14861414527850f0a2d38e6095816b02c936b605b8dac9c6f0d4c55d4ccd93821d844578ccc9c6b2d8c68844d79a4a135a381c7ab090d099e133848c8dfb18b438186fc924313844904c278f56309a713ce27138138ce0e984ea921f19244e9890f11c52b7e4e0875b0cbe144c1b8494f95362b7a458c99b1162253a718c96317ad17fe24a83530bfd38b62cc8e2c9407337c5018e0a9b4715f46d14e2f892e258c2414e2d915e2222715c1c10c0d38a645785169c4f2a6c17885190eb60dc2712cb8b05f11b5635487050da9388e30a861095a727043b085710c7206cc4c1855515a5388631c85f09adf260c6c9875d1b1a364225fc9811add12b625f84ac9c3f18e44e44d939b2637f2702c6371a2937c601a87aa9a7734ec5f34deb838209345c1cbff1c09181e1a9860695871ffc5484a819ada22ac5408475157a28e252ec8ab1c251bf637e8a5d15852e065c185f317011a5634a869713a5062e2b088b303163742520ca4108f936b61298e049b130cb42614d539a22350e6928c229a83125404681f699871aa465e4c758a361d945854bd7918232724e4c9890f462a424dccc29186223646c444d39aa635820d4cc03035230121a3cc2910c6268c6b284d2843f1adc1a38dea843b087c10e83348b0316046d647c39be2300a3cacc030d3230122bcc015001a330a27ac7c30af213d2329c1530d86194a323c14d02a21e521f2c3e5037a191a4dbc011001e2f5a266c9b709990f6e1ed84cc8bef26dc4dc44bf8bee12fa12cc2591391309612c8d42984709646a0446b88d6309205cc0b9184912e663a84b8981f303c61149a993522712186c30d138d11fe23f89c6991720dc6454d3f9a7e271a305c60b138d1a2634489c696f3338c4e24a318b2a2de250fc1731461067e0cf89c6934f231c50f4549907a1522355c8c50d5502d605a89a6949b29344df4cbb816632ea57cc7c315f12d6e5ad89c094af1aec462863714ad016628f80588ba31af42af875b0ba1387628685da9c0318dc5d54ae397062e047008ae2975715845d54b71892611f2269cb7109a5386e04580b09c331d2439e864893cb26243ad89e49c2f1d6c6cdc6a90e6d0bce1798d9a9c2b316c4d04deb9bd6180a699c4f9147234cc17d4a5b827207ca23ac16d14b50dce1b984749c2715844c48b110bba2b0451c8a8111fa18c43cd87d29c23160c2c382f09c1f066c1784e0d8922120a705c24d0382090a42dcdb51b4e1df442d4e098e962362699c79b0f1a12ea56ec9890ac21d944f2c63914e5135e12c8add18410e4e1c984d682c705944f2816286ef0ddc6114d239a4634ca6f1c70918b5136e26d8de29c0f1374187439f925a0e7c59288b70b9d37b65c18b811bda2b8a04cc3d1013135ae0608d6a9c0b09d41234e0394862aac17d41db83b606c43404e01800a17ca15fc799057e23f26ffc9050f3223f26fec17902da05dc5b04db9899e36e26fbc97b162930260e786888d571aac6044c9b9a32346c6598c9a9beb1e7c5a74df38a1e2962280c5010b7d37a65ee89c117e22bdc6f44b918f5a12a24f1cd3313c6) (q (ReplayFast.packedGroup 6 0x175a279c7cb09e62f1c6a783688bbf27141f682cd0f961e8c4948d7088f327141f682cd0f961e8c2ef8289133a27141f682cd1326265c12587cb0f4622a44c08b0f0a2a35c41b4881d14b2247416085ab08f226fa2efc41d125235c21f6c9c50f961e8c454851515622de2144c24b029605244f64283902a20841b4833b1dbd09ee0e18f10849705340a58b1c8343092c65481a1124e270413a8847051226fc05b8640834306844238289137e092c65480b704f602dc587427b9382146454e876b0c8108fe31d86391775068642388a9138a092c6548289137e02dc3e587a3130206840cd86b910421f843f2823f0f4620541f68b0f138108fe14180b70ab221ac132827b049e08fa141c8c1050614121f6c63907da2afa18dc0b709510a2644e85870d71092e65487cb0f4622a44c08847062205340a4814b18f62c743318cab0a2a265c4c989bf1122271412582891252249c48e89c10ee61c4418d82d70bbe158443585d70ed61d64111823b13a6070c16386f68e2320742828711036a27fa144c5150f4635c441087e10fca14144e287a3130223041418abf07be0a241f646738ce61a3c6af47118c621c423b9c91d125222a44c08b5d0ee611e62b085d70ed61d6411d89d3038611e44ae85088e231c442b085d70dee1dac0e1823a8bbf2ba44ff4283920e23fc14188e284973a542ab824b0bbd3c4623c892a9c37025c70d4f0f9252108a520c9c714821202786c239046207da064c0c9019a0dea785c4eb1d9126d64e383e713693c264c584a70c6e1c5a783c98b094e2a425b4c24d16d13c164e2844b07de1092781c9c507e61b42780c3e31b7914be4e0851b124e14ba45ac92311692236457888c9933054c0a78139193122d645a861c9dff01042764efd8ada271a576c25d15d939d62508e749d3f05dc0b98b809d2715f4455863c942b0bc42898aac91ab052c46a446b88d6300c05c8b7517ba285460240c3937e15fc061436b86da0daa27bc76f09ed39ae0a58e9e9acf359c4df4d878e82361a5b8cb71138d38ae0bc8e6a96732ce44e24ce383923a4a522c8c314892e8e4618ba28d6f1adc4e24cc399c62712259c2cd096522c621c89c484cf0f1413347638ec622c2597ce2b138d181e30389c68cdb1d74661447b938e19b423d44e98cba13a204ac08901292c6e1af81d5017601ea3dcc853165d1c561ae87b8824f0fac09342298e2a08a241bc2d91635160641b85809df7022c5da4ef9803a00640d24ef78046007c0d2418b83160bc277ac03d13ed3bce15183a318d53bc601f80da949b125c4b2808d173d279e4ce856d13cd17362e68a4c9ddf271c4c1886c8aa728e417d879b14d514fe29f8552909f262c4274eed8862108a775c0e718d52a5654a89c69dd3244458a4e8f9d1e271a66ac96119a93b9e4b5896f13a5335e56082fa8947128c4e34a5b830e3b5c66b48df952a271a27fc7cd1d65116e4df891708b613fc73d87d286d70aa41b58a5b11bd149615385249dcb0fa46164ccf8f9a333c20f46278f9a34a230ac6270c2a253a46ac6351d3e235447d4ee3886e31a2707c2811c1d286609b849f143234ba152c3df05f2105c1528e449dc31ad44b289549dbf01041834edd853e0dea64bc139192d3b6e573853a9db310e41844ed7830e01241ec4ed58b2a22bc0634ed381163b461d3837e9783020c5e04def887237ba767c8b712912d2e4e3899d0663211c1988a9316953b364f489c695af0f4c5ff8ad69d9727141fc841c9d93271421883e7083d311e62382ec9d8f020c1c0407d933a01f2762c75d124622c2761c57b1d8613cc4384ec39d4e34544288dd080730f0401c8cd29d8318944b288e49d7f1f346d14ebd89ba08440fac08b03e93aee38086a91475149e30c85269d730d4414f83809d6f125c24a89549d6b06d412687b49d67271421d841e9d6322dc4424eaf87ee0fe423c8b908f0f0f043c34c79849e12540e08c789d5b070424a8b8497471e145d14b2f8d8a2cba52ac9bf113a29521ccc7a50f460e62755c9c70d5e260c2844ea9924e2a42274c6c709d1378e6f189b89d4f345445c430f85460c3a5d0c6b5174104fe10a813e8ee3028c05481888697014c295434380c21dc210fc215042e087c1a1834b05f13a960428bb4976f0f0c2958bb50706022c5db4acf811a2e7c5674ea384ba31e25e7c625179d3a8628382f10ada1b7203ec83b12cd01c6038807c959f257c567475f8ebe148259cc44b16713a7e31a894e944b0a8c67d488d8f82223208dc4ab1449042e08d810b14b11ee61fb87b89d071eb47504bb5976a0df203ec07d176a3a7a625c87313822fc45fc8e8295df30c46258aee9d43094c11f4459937e094c22c4e1f924e387a74fc07d00e20df227bc2f1163a13da04ac3a7012a041c0584e9d8eca15f428d8be68c53052c314466b8272098401f866b02bd1ace35983869d3728e422e850f0bb53a664e28447085b10b44ab4e97888e255a74ac8b30aae21aa3e8c9330fa1154e2a98386948b1e7c5224e93801a0d64748c08512f12e3e4e386bf171d3a3e35f892a9d1b271c4c08cc09acb14ac4f84bb3837e2d224d0c1c316910e6e1cd88b71029090612781b504811d2e3e48bb286e7043c4398bf9181a130c3a589b91852218c1b98d6513413a2e21c84269d1331b45714e318b2a33f26cdc2cd1c61) (ReplayFast.packedGroup 6 0x12542414b678eea3a82591c905120e364251ec8c11add27b64e282390b2e27b44ce841d02ca189c44049ed938e12542414165889624a44c18a910c6e2304536875f133a1afc2b681650f961d44559888482cb26742b6885310a21f2c55888851c1e224c0b2434b8a1e0d2a425c16d0a1e0d3c40b47c7933a31da2c6c8ab13821d8471e8e470a361f2c3e4855d0b1a14bc17847778f8e2c8a0b2ce190e6d02ae05580af02c911ee28f85431389118e423884b15750cc63bb8239066211ec231877688f7271c253847a8eef1ddc11c8331118211ec4e38a3715751f8631c8be9047d1dde51e823906621f846608597083a24a445489c90c6e0d4c55d899d108e32045d889ed177e125c5ec8487011e0e2c3bb4a698ac21d7453441c7838e207a231c597133a39342314a6b918237fa37fc2fb0e0a156437f4a69904a22ac1198cd6947b0cc411c86bf138e125424142878eba1584143411982320362410c49d182d18ae3158e228ee735b44e0464385e21dbc3b943319042271419883f707f21eb44df8597046e231c32183ef11561d742b0898907222c447098ac10c2e28e431d87168663271c4ce8330941b2f8c52d81f886630cc44e34821938a030405f87ab138e267419840b18046007c0988a011bb501c603a808b00e202c233ec08d092a3b72321c67d1382190c397860b156d19f64ce8643938a190c4e088c70b2e19f44e289c11042030405f87ab066120864e285971302190c463876111560cc41fb83f90f5a26fc23a8abd147229ac3d1467d938e0fdc1fc87ad17fe26fc3b089271c71190e1f789c7133a0cc230bc51f125219f41ec440391ce29a44714373812200ac3d680e9060907f657b837281ff04dc5b2402b81fe00ac17641f3826e351a099c43f026504b609689c507d20fac3d689bf093e08e411881f3138a0f9c4e3866283e707f40f989c507ce271c153899d07d628f44638403062601a403186430b76185c68a4403926613ac1888025060a336c30b856c83e72084031840303e5208615389c507ce271c4ce83eb147a24cc2758025060a336c429885115123a1a2e6c99d137e17345ce41fd825a28f41f388c7047208c46ab8e55026e01a40318b6503fa07cc05785370d6714ac5da45cd937e1d044ce88530a8a1acc2e689488a4b27042958ed7008e113c0cc8188825b38ec58287cd0b2e26744578ed5117222141ab83c3025a271427580630a4904ce0998a090a5600ec506412d915e165c58287cd1c76267445c8851005608e4118831916ce27140968dbf16ce2a24410412d9a96359c00b8013049604b40b3816b0839359e0208d669da32a247614e3b8472120c24989c6983f307c4e04e0d925210926e1ce0d138d36fe39f84d11971359e50a89c087c312441f04135826a101a6aaceff1acd16e63e085b8853b36fc17c4299853a0a625f0c03b17c130ae61589c49a3b12441538909080d338649486d0929b2fc44e089bf16ae2d146aa442787de109a4a5c7610b2a391a3d4c439059a3472214c0891da10dae17c8a01006e289a1a7c7a70bb6078417d40d19076252c4a0894d151e0d5c75b808d06fe0de44298851129624ec1a7836b074a0e840688a9b138228246f740d183820974154808d12962504547894d1d6e24ec1ab853b1d5e121c25280d1083e035c77a8b9081a31ea421d80d119c207f21b5c2a9074a0e845448acd13820704127823d048602f405d827704d61eac07383ed084a10a421d8bcf06d50d3e133843713890b7668c8d1b05ba0d3c2958d449af30aa41538a391ae723044704d7190a621445444cc5859a33126afc7cd1171254621c818d1159207641d8950858b2054162881c9aaf10e449981371aad32ae58e876f110932a61e28ee2994f22cc1c843e1894e0f82337c4a70cdd31ee1788139118a253a586c2d316191bce37d820d0de518762ca88af0f4d1436492861c89cf2704286869109cd2fd64e2895f157121be2ac886f10d52e8e5218aab069a35ca590ce3b0eba2aaa572c9c512be1b4247ac9890f4623d24f7c0bd006630724dcc9c1030e27bc0c448258ac222ac3ae85950bb9037e06f8d790349208635f8bf484af095c19544278872109a3f2c43b0ef11f864c5898508f51dce5ed8ba2884f0b3421347119312396a26bc4b909ad177e32982f08a17023475644c5894e0d4c590447987aa1312237c24d1b850fb6223844f13a10d2e41285168513373c782885a85070d2c1bf424b85da24cc23741a1904a2b92050c4f10a160da2033c84711521f2c125888911820a244ce89c50f961e8c4548067033602841f687cb03420a244ce806703362714050828307860c44166833b193e0c2c0748e4887db20544948927083a270413a8b0f017e0fb4275809f01f20f621f6c92916f10d264dc89651d550a0e4e287a31152208428b8929059a2de2050c0a111521e8c125806703360a244e2899d0f960c4456389c115621ae44ab82d11db5028621c89c480cf27141e1824b03421f2c3d188a905060fb412588a908f2177c0338289138a26741f68a2d0bbe109423c8311017e0d241268c1280cf145435c8289138a0b343e58e3d133a28b4212831100ce027c1ec80130142027c11d8ed70186329c02c4067851226744e284eb00ce09341214283938214644938815059a10e414146f7827234c235cc76b0ac2))) (q (q (ReplayFast.packedGroup 6 0x271409e88c70472165c02c89c707f20fdc3d689bf022a225c0f689c5027a01644e383f907ee1eb44df8115112e165c11b805707de270446387290e4e26544cd8a531d3607f44c5871711fa23dc318891d0c2e2c4c52c85d7162a1b7c4b5832883fb016411c860683db318442b833f137e271c3038f090eba2c8a0c3c1571b1d05ae41e8d5a822b01644e3833106a608c42cb8237047204b46a4813d00ae27141fc83f70f5a26fc1f789c1118e07f44e289c706a626fc6b489c1022a33bc5c3872f0e6613d40c38439016228ac24a852b176a0c040f6815e822b2db419688730172002c6258c371362253461988cd022a12e4266868f1a7237ec4e08dcf1b4e24bc0b589c508a20b3421c895682d7340c68889bb0cf6272c4d6885b184235846a88c231a4a346468d8cb31052182c0b541fd965e12544c5875d1646368438b840d11ee18c41ec86171cce00a452c85d7000a1eac2f6856300c601c452d8f0c830f26fc3a086250ace245c22d85450f0a083c178416b8eba1aa459781659316380a08acc330c162982082c105138903165f889c117ba07f2061c91d162901664e08057138a04f411c82370462016405e80bb0f56030c0628165011a0f042cb8bb1138a02445d2809f1a620c644ce88c702d605243e5865b09e6089c464836906ae00fc06c8ef3022a296c75581fa82cb01644e280bd027a02ec3d5899d118e165c3d6810101d205940a581490f96089c44283c30196260c35f895482cb016409e80bb0f5a04044e280bd0f56231c4ce80010baa20741e0808d1dba125c5c440cb892e02341bd40c5938a02f409e80bb0f56267446382390b2e08c449484190836114455885ad0f961f240b585d50f5a207408080e901960f0476e84971711030e4e28059017a04f405d87ab133a270411c82370b2e08c428f8515018a14544e28059017a04f405d87ab133a270404f87ad005600042ea881d018503165dd861707b2106420d81650b721f04062416582d61eb400081650baa20720b5c99d06320244438856d1a621b2454a41658782231c08080e901963b7424b8b88818b1f9c40f40c38c76271406183c100021754080899d011a12dc76e856d134d030e6f7816b16f1016602b8059137e271409e80c31252231c2cb8a3f1add030e4ce8d5f1985016e32289d312ba256a02cc479137e165c4ce806d00ae22d44e089c5027a231c11b835710a6214402c8d69025a369c1988d490b2e26744df806d0d1e34e402b8b6d065a21cc05c8c4b186e253461988cd001626c43268cef0bee2d5c27e8bdd17e2270457b871b1bc612e449784791a0634444dd867b139626b44e28439116a373c09e88c7046e0c64363805b137e27044e2859702c9016e4ab87cd0056221403183c3113e224c02d851f0eaa0b14559864513a625744aa83ef0d99016e1ab868f1a7235a44e083d9014a148c20882dd141218ac1a4405990e234545df83110a2a215c3aa82c5113e224c559864513a623dc4ae83d91dae061c5d88059141216ac02d8dd1018a1cac061895500c618ae2368bb489fb214442989bf133a2a2474344799382271422882cd1985083e4df889d0ace2a243a2863f0c32083c31584fd1cfd06661668ce8820b11441668cc281e326745c78a571d0e196c2b64057938a030409e80bf00ae262c62b80f10209065e4ce887102a2279a082c6391d5103de1668b7881e32714060813d017e1eac4638597016e26fc4e080f7027a02fc11b80f100562de207bc9c7133a05945c740f3877e31a2078c09f01f20f6202bc9c5027a065c49480b7137e030405f87ab138e26744638331047208dc11889270c9a015c0788bff0122027c1ec89830d7e218407980f712aa304408284971419065e2cb89c5018204f405f87ab138e267462b88c7032e335c5c74197933a221c4428853032e18dc68a419793062a4202bc9c1066208dc23c80bf1a1e0f6429180a5013e00ac5ff8057020224b202bc3a507460e841d3819703320d0c29587bb077e015c1834d0f81e603dc5194cd7816e26fc2cb89c5018204f405f87ab138e315c11b887b19ae18ec4c18a9099af260c54886390fc2270440a81651a9d01b641d806c881b231c494840d11f923de463863b082223da660cb1117d728e45364bdf8a560a8c6f243cf879e27425d8c75d0bb52e762538bde943719bc4e3413d993e04f44e08a1b0f9a2d3a50dc41f087227122d3c9070c5e169a09ec13d138a114420e445d9472117470e49ed9c6e271a4a1c2b3143523be4c1875d164623fa09ec9ed137e04840968b9d1182267411c8597046210745d883c11286305c046813d09fe1f2c3e485d511de27b44df8121173a107431b8c1691df15b449588df11de125c65b837902722faa26bcd0f1a890d264608df90692135a09ec597138a27b44df8121173a10745d880bb011a08dc60b863b0782113c4ce8b4f15621dd4440851f177e0d5c0c483190f5a13ac76e8eb9083e04f40cc4c179252260c548494393da26fc0908b9d083a24a4460899d04720d4c4a18597138a27b44df80b7173a10745d883530782113c4ce82370c76305c1a983c1063219f43d64c17977e1dd43e6841f086a02345f4851f0a3606240cc8c1692872c9c5488f07128628842434c17892a0dfa5f4c75d1a752efe4388d150a2a2ac25d8c99d0c4e031a5cec239138e) (ReplayFast.packedGroup 6 0x7ec02b87cd09d622140348063017e0f0c1c08a651ccd015e09680c714ae270409e80a1137e19340828d03066201f434784391a7233bc4ce8d691b9e00ac53f8b57021e37a40a58bf108d6002c6258c371362260c4608d490472165c118841f167628f46c680c1017e1eac0c08ee100ae125c6b1834481e32a2474340c7827a031c4b284971902267405089bf0d7e270401582390b2e08c43cf89c501a224ec66d88c906f2023c30740d19902267435f8983118203c44368c1103f6358c5db8856818f02844df8597027a26744c186bf1182256c429835700560a5c4aa89c10f4a0cc411c8237046229fc4e2830103f6031c07c80f501fa0e742958a090ee2059a063ca3d07de2e72050c0a100be02dc3ae813d1902267409086bf1306230401585970f3229fc3cf8d8d00b227143ba8881110a321c41683570786145417d80cb14b225540e880d11ba1028602f813d016e1d7409080bb017a1afc4c188c100561e942cb83190c6e1eb43798351018e27140508c4712c21422063c05f027a0c644c180b70eba1afc31b86f3133a04842cb87cd110a0f0c063889b0141031e0f689c481431d743af8e9b0d99017e09e802b0b2e08c408a879f138a267406381970f9a220444283570786028402f813d133a065c3e6811500561e7c3ba8a890e8a0c042cb86c70eba1cda02fc9bf017602341c0805f063213aa02fc9bf0b2e26743e6888507861dd45448c871ba22be401f80d9060613ac02f87af0e7e33f2050c11514ae04f40508115032e00ac3cf87cd0eea0c02050c19701ae0aa42cb813d133a1f3444283c311020d5c08a802b0f3e1dd4544812d118227143cc89c1047208c44df80b7011a1eb418c8dd116ce028427881730c4239ec6bc843b092e25942fc82c5084a0cac3d983a1089e111c12d4197822a04f44ce88c1005627143cf87990472165c11388f111da241c25b8219022a04f4015822711e212dc47680c7133a1e7c46082390b2e065c113821315f9065e18081490d92214c0cb8cdb12b624ac24b8353090e032c1034219937e02f405b80bb043202864ce8a8910e23454050851505f61d743d3421982921b24429819712b624ac24b83530e05037e35380de842704f4015811511e212dc476899d11821e7c194813d05460a7c08a802b138a27043d28331047208dc118849712ca03345ff81410122283465b81f908320d9c1b68213043203cc16e89fa86530c04364885312b50c064ce8ed085bb0f341f64227827a230408a899d018e089c35f83c1040a260c75b42c5847208c43d680911a61089e113813d022a214c52b813d137e0454015879f151226747614227818e045409e899d118200ac3cf859719b622043e585d5144208143138207827a26744df88c1171e04f408a802b138a0fe41fb8bff019908160968239046202341bc82a9053e299c3d68d310272024475988e2818f0454096813d133a230401589c50f3e27043d282390b2e258c03680c7107626fc3e687cb017a02ec2ea84a312b61eac476841f175232d41548139140e138462342038f5617fa0c3c353092a2ed208ac9c1022a04f44608187066226740158231138a080c1028357171d08163d280fd13f5080e0fd88c10a56260c4308eb483f7064401d87d6830f04544e0802b0f4a0cc411b823109560d4c4968d0f074628241d3894505f200ec3eb89c4824705540c34115805629fc09e88c10f4a0cc411b8597133a271409189bf03f6080c4c186bf1ade1d7460881148407271453f88c107de35ba0fdc123137e27140158a7f138204f44608597083a112c6b74123824627120f6c0bb0f5a13ac14f8aae824704f435f8983133a23044e0802b0f4a0cc411c82370462048c05d80bd0f5617fa091cee10a1230443da8497011a32a478687b3040608141098207073228cc091852b07da3b5a0b1c41d1ca222c4537413d827a26fc05d80bd138a271c3d589ec827b058c4e289c7027a030405f87ab157506ae2a785c8827b04f401582390b2e29fc0f688c7035507b60b18aba83571d746d0898b0c0d058e1a989c6827b08e44e289c706a619ba08ac9c1089612bc59b85431412147c1cf40cd933a165c74386590cb6321c02cc7ff17d100ae4e284390055015e4e38da7186623342fb834913863692015c1ed138a02f409e80bb0f56271c090805700b21d8446382390b2e08c40668163035619541e0802b0122083c4ab89290b4e04542288445089a2b4c04680f303f62dfc19e8226822b212c08a402b83da271405e813d01761eac4e38059024200ac4ab8639182d089e5cd8602841f1f341668b4e835702ec77a87ad005603a43e24163817a02ec3d589c7146232fc1e0803d06e503360f689c5017a04f405d87ab138e267402c850d0ec2231c0968597035625244298a9b041e033430486b519560bc422f851d1122226c3bb866b0e721fac48740cd938a07b405e813d01761eac4e38597133a252404680590356214c54d82390462089c01b80cd007e1ddc2ea856d063218d464c87ad02c607ec07484d6844f2a6c3b089c506de27dc274802b05e21dbc4ab8513169e24a422886390cfd083e32b85d50a4e15b20f6c9bf00ae165c09e8059138a07b20ccc199138907f64df87610b2e2c420f6c76116aa231c493811507de18e447789c6822b146c3d38a39124e18e447c405980ae)) (q (ReplayFast.packedGroup 6 0x2c3401a8315061115be31c8ea88acf12541f784868a8f34846918d2d134915160468b848a4f0f0476e451d8cba32f2289c58f0ab6391a286c24d0fad13fe3628d8a89fb262467244f58f160ea425d44f3915e1a6a278c9bf011a0f041278b5089a30fbc26844ed92662afa26bc6c70ec219e2268c1c10945130e2e1892a896f186c3c744a386a62e72246c9c100aa2eea10fc21f061111164e282cd0e410eb60d783ac885b11142164479837e06f43d682ed12be00c460e445b9472291c7844109821200dc072407995ce01e2220c9851cd1106e0838ca288231d9420844198c9e368a208c51b115e2a7a1fac9c117de1a4c0f5437395de31ca1b8c9bf0b1203e21b6c7411ba90da644e874c815704c405581f886cf00640108c88869314ac77d82f8867b365447443299316396a180c98b09010b7639e874913a50b164288c1a856b33d44e2429b915e00aa14bc7a3124e32b207dc8c11741035e07d80d7172d095612a844109190a561ad8a10851f0fd4742428d86a60bb41e98bc0850b26ec4de8d2d1a2109a628d89270cba2a6c12dc8af0f3e345440a4239924e3212118c10f0985089e73887208433158445985e284271d042a789751c5508364e284390845081e7008bda840b008c00e8d6483fb1e2c482840283f7065434541eb97f230320f1c0e713e1075e4df88970b06151a0e8c14b029e054c3638614836f230474641978eb62a920b1c2d317a904f60418978825b008c00e8bde82430834119863c822b0a14146871681f336744df40f584d209cc4e840d183861afc12140a187820282066c92916f101863c987830f79017e44b8c3a80b7312462f40578c5a187a015c9c500ae00ac4e3805b07f20fdc5ff87ad03fa00ac02f898b165d017e01589c700b60fe41fb8bff07de015c31c88c70f5a26fc2cb876116aa28e438b405b805627b202cc62f123e1a5c345402b8d7e00ac02d82970b2e267402c89bf025a015c05b805f07821d8432a845f0e8e149c28688c1047208c4429883b0ada144c26881b700c223041548d5d15a2260c4aa406194ce018424b8671040a1f3450a405b8b2e267402c89bf0056015c05b805f07821d8432a845f0e8e271428688c1017602f4440888700b623c4476845d12561bcc3d585fe80b7267422f873b0e8e04b44608239046203344e2899d1abe230405d80bd122213fc02d87ab111e237c24b8204819b01841548ba70143258c6ae406191c61bdc473405f80b226fc02b80b70ec200ac2cb8e470f3e017c2ad8a9a80bf01644df80b7138a00ac02b87610f32165c72380770416249c28d8def0d3218e43454059938a015c015812d0472165c118805f019a1d845aa899d0d7e30e4588843901ea028435f80f5133a30e421c8761162203345aa829710a6306c54d87410f6a034443d80f90272018454d86bf0c520162030c2fb000a0a6c15a811500761f5c03083091a0a32ac4f48db0822b322424b8d7281a3267461c806d10a61afc14b8c1b0e821ed41ab8439110a03441e18b651de633fa050c881110e0a5407e80a118361d042d185af01f21bbc52c81390a26253a07ec8c7083d03e63da8a9b08721afc5b28cff000a0bec314805881eb1d844ce87cd1abe1dd4442829700ee16bc60d40cd8ec22d544ce86bf162210e407a866d019a197c32e856d1abd03d64ce8c3908721d8458886bf16aa03d4066899d0f9a03446af40f593ea10e45b286bf0ec208a45a340d18272267435f8761052e214c54d8c1b01a216a403b40d1942a232c6d840cd96762de420f8929118e260c31c828e80bf267402b8597187210e43ad86bf017e030405b806d005608e411888c1130618e4493879f00be0c8c6c68c571c9a2dec75b877517fe034454d8a830fdd017e3cf879901ea1e7c3cc89270c72260c460899d187210e43ad86bf00da033439b87411d6a3adc068868b06e2065402f87d702ce0bec0208139099213a468a8aac81eb249c31c89830eb61afc2b886f305f6144402f837103b61a043928a9b03ae07ac27640d18f3e267428c87ff0eea22044428c7b06ae2d945db40cd933a2a6c32f865d0eea21b43e687ab15f9017e28889270c72260c460875b0d7e2674082805f0f96393431387ab0a1224ac777885311a9017e3ba85171536078c345405780561e7c02b813d0d7e260c46089c1047208c44e280f5137e03e4074899d00be030405f8bff0f560c642848ee1092e034202fc13d138a03d44df899d01f200ac53f879900be1afc4c188c113821e942cb82311cce28f4066875d064615bc1f7840f03f6304434140f9827a26744e280f5137e00ac3cf8a7f00ae04f44c188c1138208e42cb8231053e10742258d6f17fe0c6407c88c901fa125c4b2893b01a103f62cb8057027a271407a89bf053e04b40158a7f1182270420e844b1ade2ffc18c823913061e7c07c8d15110a0aa475080bf0ebe1afc11881630e8a299c32d8ab30ea21cda07cc31900fa1afc0a48853099221b4443895b1b020d4c24b8003172a2eda07ac02b01f21e7c53f879900ae04f402f86bf130623042cb80b70242267407a80fd029e01643ba40fd8eba36344168d810a1e0d3c313851681f304144e040f581d202f405d82c50f562552063c35706a634fa050c60f0ab6168202bc9c500561e640638a57063202844df813d1382165c118807d133a) (ReplayFast.packedGroup 6 0x182a3e3c5890eba1d0439b899d0c151efe4c5888e8f6717ec77f479d9a421e3a3c9c7ed1a411dfe3fe88130efd17d61e080830be913b671a84ec839733dc0e547859ab23822163c2c713a51e064e28ec91c6619922cfc4511985072e3c581ca836327141f7859e83570d5c44441a38362068c0d543718896332a020c03d00820dc23bfcd1b1a06354a3bbc8c71a510a264e68d61135a30841444719933a119c38c87ff164d1c664ce88851106201c5934485938e129c1f784848c47188c2c8470389d634a2364c9c711821b2234cc2a709220e0a2fccab30b8117d6153849106f5147628e82888b9b28ac77980b1092a0d22184c7bf0611060e0a5814d030516fe41d895a8a470fbc6ee451d9ad23082276c9131a85135e10d8cdc896330a444644138f3e071a1ecc08d13a90eb61c189f106fa26fc04783c30e8216fa1cbcc03180a06a41d681a48687041c6148aee860733dc3bb41ab8e8206aa174c14f0296291c38142c1872e28dc1ce41e9918623820a9ccf9114901ce3798b42804b05340a881530ada00944ce8ea6804b287426889830f9205340a881531d4215b420988cf0f3e00040128929088e113c53688f30c7617e44df80730382304c6f5825104920fe44c680e7005101ce4578d351b4615f44458da105820ba44cb87590c910096268879f07fa104c24a8024805307a40c3402582a605342b6869902a23a8415487c906a617e44df8da307861074765829518d601cc77987ab09d60e941d08421085610d410e8641005200941ec852306860c0a209c41303820fbc251441393821e7c467892707ff260c2fa43fd930615ba1fac35519b10db61e18888819f22ac2ca875d191d02b606780ac863b112c20943098f0a1e72110c439145507fe08783f517b907d610b81f4839b2fbc3d940df81be0eca0e5cd430f2634b468640ff8b2a1f1a04bc24d01fd00c614d81ff0442070c0e581cd039e08bc4af89c7133a29f45968311008a165426b8761146210cc46083091d1a1b6455f803110a621442b68c1b0a3a13a41b68b5f137d00c651887610b2a267414d84b11d9e13b458c80310e320c7418a8b8b07fa0ffc519852b012e2b12276c9bf0a3a173226bc221039a072c4af89c108a21b62184c2ed05360c22110c29b04420b6426b801309d9088614d822109ae004c27644d781362cb2110c77f03fe088435a899d0536135c4df858911ce1d6c553477f88662d3226bc8b1146227020ffc1ff137e06d4576446f849a091a0ffc2cd0442230453e829b036a026c473849f04422674237843103fe135c2b68311135111be3bf8221133a2e3a0ffc431036a2d343c0824b03fe11ba473c9c108a21b6204dc09b06aa3a4246fc57d113a331a3bfc1cf0efd23661ef8449059a3bb246ac83b06ae286a024cb370092292a111c6f9044629d245dc03705f108864e381bb0d710826104822114e9043e0878c0d181e285c11848b1849e2a3244dc0db01ca15ec2f68722911f125c4b284808987260c261488d9c1233743b8887b84361c2a439c9c100aa09d405248719d6a30f2430cb6d168a2dca42dcaf71819212e57b83b2908737bc0548ba4891b270413a848c830716143a28182905322ac739447f938e129c23f481d8536091a3f7c8c1138e231c2538353071d1fae11883b28f7b0cfc4b347bb9152212443547b59152212444046518e261942385cc3d07651a8e48386a30e150cb61968c0d181e285c6c447b38cda2fe460783f517ba36222d3c73b1ab22f7434985a686e726bc1b947af82a6235222dc14f08b512d633684b48f27349c611478f9a4e309212ccd2704b10a165b182848f172d8c6894787925e0a123bbc92f1a2512e662e84b88ee33174603446b88d630d23b7c46b186d002e235800a817302e461a474b817230da3a3c0b900150cbe19788d88e7b0cbc474473b865e30ca087c10f11751ac60878872865b0cb445d406180c20bc2315c62b13891476358851c89af196426b44ed89da271212dc15304b51ce63a58be88d771af435d8e268e5b3c2c4e2472b82963262393c0131e011c0e0a98e6a8def267461f44118afa1042216c42d13891b7e72f89c481ef03dc4e24367803e0d9a0dbc1b7138d1b2677089c68197258c06543e186a60f82363ccc513891ae667589c684c7098c65446a784ea1ae2167c2cf13dd1a6e06082d30085040e28f876b0206176a27fc84309fd09561df8254825b0abc09641d19196074213dc8c704f51a663df8a448d2f22bc015468391823aaa1b9c9b106e519c65c6805d0b92381a337c2530d950dce1b983da8cdb0cb4439466b87820a8c1bc464f8a92225c19f8d151b45041e61e870900b50226083808901c9065e39f86a90b2a065a322c0b9001630dc4d8463f86a2250a297c9c10cba27043b0852e8b6b09342da4635924e396a245c4a1091518ae21c89568c53004c671461f811a12540e28b9e8c3702345cf46158412088437c460f83e2089437d46039382249c71345f9892a0d4c046878686b3271c1ac8aba847308e44e045e38f9a22222eac9c50896330a09dc595133a2232094c12902760fe44c645c9854610e471245ad8e5a29e20e3c1c7102916ae463841c8b531aa43ae8a428b4f2bdc4e045a393c634822d0c217074e386a2cbc7c110a229120c9c9c1032606122b8c99d1b2d0c264e28b790872))))) (q (q (q (ReplayFast.packedGroup 6 0x270c0028d93124e2fc46b4871b18b633c4731807f051228046a180411a7117d61af897882eb10e41fc87ab09d62c3401a895702ea22b2117c439045e07541e984eb161a00d44ab81750fad17be2d189c507ee0fe46f545cd94c6295451c8a49020a1f8c3ee8e288b7328e431185048b57205c543881a83d3267439f8e310cb607a22d1c8af005633244f689c50c4e267425988af0b2a1ad4015836906ee145c3ae8b010872383440a8799069e09d45b4449b809a2c32217c3110a2a2aa417644158b1222bc51e43c581ce105212bc42f09360f1412b459f8cb62f122b3c99d11061d344288a9a882b0ee434c431d87be12bc15884150639115e3cc882308ad152e1e185b88a87158c4a540df81be268a086c3cd021910de28f851b0a85099e21b826686ef06341bb45498f561072020c041115914de1788a891789147631886a289eb25b44b889d289bf340c71a83ac87372424096439987320e6a26accf91a1a168a25dc8271ae912de629871318a1115601180210fd9114e0aa81571935006e0bb81791935006600c801b0fd90eb66a1882703950dde09d89c7133a0da64e389830d910a266d38d490d1e354414443618e0627121a6c3a9176909f62fa872c83d3295c0f4413b838204ea125cd390d1e13520fecd930e0a1d7435485a914762fac2ad8b08820f2714166810681671eac1fc80b30102248209dc13b0a1d062e77b8ae2827704ec4df8a5103f904ee354813b138a06c421c89bf007a0f042d4834d0eba0d4c332818b05a6092c4948e0d1d961eac12981ed09bd092e16985a90496231c24a8482849736044c58a12831710e43bb87c5156a0aa46c9827c827704ec4e241658316311209dc165049612ac09d86068497143c0b28c8106a6199450e85a90a2a152451c82f1148e12da0b2c9bf02ca29440fec02b13f10596287824b03fa0d341a989290d5219941b088c71b2616a43ae816514f609f21b0c4950905092e287824b07ce0fe446383530d5226fc2d4875d02ca28e453d82b504fa1e6441184f5078213ac1718ec6869b25945eb85150b5215b451c86cc84970d4c12588c1084a246421981648497125424141658b521aa43ae816483fb27141a984a70acd068e2f785dc831b03e426889c481f316240c680f900fa271a07cc34d0b52145407c818d1142068c327824b01f21f041a68515031a193c4508a5106c216a43ae86a9138a068c2a7874107ce07f42198e0d149e2e8c0bc8613109e1b52125ca3904950d360c6807d0c15092e46284b683fb1b7c55f88c70a6d05065748141049506360c689c7133a260c364418d8b1203e43e083770d521d744e2851514a2143c0fe88c7148e156c51d88350e0a1e640c6841c83fb03e4354875d0e820da425d837701f21aa428785a91472114c3ae835313162aac1a68e031b021e640fe84f51252115415a84690fe20b8c1d644bb8382181a22ac9290839114e3ae83770d5227143a080f906d20d4c1f386c10866262c706877916410da6326880f0f8222744ce83690e9e1c64707873686ef03e43e0889d06a6106455042819c12135a13ec2fb1c061efc50f4165949207f40b2888e8417151c69e41ab97f2216a0cdc989155506364948451103d062e57b8d58820f167c4e240f981f2271c4ce89830d9103e64578107138a01f42c488970346153c3a080f90336062c44b858907ce3b2466782d105a606ac5b8418b92ea063450e89750f9a200c3ff818b107a15043bb8bea831b222441e833f148e09f427186d48317200c0cd8d151c1e291c13e8e6c81f3162444b81a30a9e1d0407c8589112e200c4448839107a1aac28a82f081f3152c015826f039e091c50e86ab049e03e40bf82f1067e114c44486f10dde2b0a083c50f115e041c0c5818d0eba27142c4851f114a082c4f641078316041c0cd818d0eba260c4ce86a91182395c140856d174107a62b6896517ad062e0c68107138a248c48e880f1026200c0c5419185da284c31480850712061a0c5c75d0d5224a476583530b121ccc015888511160f0c44f88930e023aec0f7818b03d23aec0f785630e0224a42d586a915120a4c494841d07ce2cbc314898b09d61bec15a819083d310e42e6419191d6100a0c5c0251306383c37d41078a1e06344e2854b138a06341a9875d0d521d042c48737133a1e040c58d491b4e37ec3478709187a34e46b48cef1252249c3fe88131d962fc468d8d03001626cc30b81070c2e0c4c3ae81910c4a203c35583530eba10e455a84eb08aa342c40587fd0a2a0bc43c181e90976125c1d480851769041e5ee837715ee10e45ba874b020e17dc4e1867b139626b428e8d611aa21dfc62d8c451ab21f1c6c4454b915e1d7435487410b121cdc4ce88a50a3e27b4105c02b0d521d0446383f91b260bec6c8870508aa152c13a8a3b09d61eac5dc820b1dfe2562452c6a91556262c59747c790ce2db230bc4eb08722ad222ac8671b2106463548aab13162cba0c5c6ab0eba1aa43d1898917ca2aac56482fb1472062c5368515148d062e68a89890f4624a420e88c711ee018430b814d04ea062a0c6c50f037606440c687c70c16066c3a083530956223c460856d128209f41408dff1686152c36a41918376182c1a984ab111e2f5a0c6c9c50a3e24a422a8ecb083a330c0c6819109d6182c1a9846d010a1aca3e3c7c70d6a) (q (ReplayFast.packedGroup 6 0xdac463898b0f3236342bb459f915e15f449389c7038212541a98abb0902231c4c587651b41114e00784d1138d003e4e289c1137e167c457857d001e0ede46089270eca260c6d0400f89a234e45ab86b1185202e40ff8c6706e62bbc63985a30cf61a3c4e08c31137e167c5a28b6d17de2dcc14084df139a22bc6818c750822352456d8e4d1b9e237c6b48cef184233dc26c8d0d001e369c1db8b6b0bb22d3c6a68bdd0f3234f43ca886308a5003e24f8579001d0a963318cee812f093409b809717c60a922cfc8670d1e093469c8b570d6230a405c81ff18ce0dcc5778c730b4619ec6188bef138226fc31f8d49138a272c21c8a03182635a40e181b5037a13ac07e8dcf0c2e36d43be89830c72142438b88d71b4e167c56d84df08e608c42ec8bdc8c7f387c63a8617938a2cec16982d11c91102636e879f11a623fa007c9c5093e0a9c21883df185a10940de812f0812003a229c4d51a42268c229801b0e6112ee3318cee850311cc30b828116520b2a1fdcd0309760fea312c77d0a450ede6d48537076d177e5e385de876f1df429183b68c470fbc25145858ca61612283c79f0a0d1886126823c8a0f141c1ffc92707fd185e26b84728bdf219c27545d9938218e4493851b0eca16c22c2c4c905e112464e085111c7d11ce61e8c4519ba2bac44641ff8d6207fa1dbc4b51b8e161425642b785da0fd415b41919166064219cc3391a0109f622d84ac82eb05d46a641d387ee0fe413e417190620eda09dc13b02e227140e981e387ee0fe45c841718276078c4e281d31bde08ec0b8841c885f1d94723427d8f5a11ca12bc8af0afa36420f1c13b138a078c16782cd15721eac05d8bb283c704ec4e281c104761dac0d885ef0c2e260c3578b011486078c4b4827d138a0b443e686170276070411d876b0bde1abc5218b0104ea06c412b89291d9631fa13ecec9118216fc13e83f707f231fa13ec993027608ec3b58521115e09d47598b5d1d82095c43f856884af23044c188af027629ac6c0850f049e145c11e8599069d078e09d89c5038208ec3b585ef0c2e1abc5218b0104d609dc13a842f06a6271413e8491054e095c22381e2885f18844e28025130606c42ec89c5145a0b4416989291c1a3b2c3d587ad06260f5c45f842e8bb323043e68983115e29ac6c0850f0a2e17641a785630b322c744cc8bc28c4318841fb83f90f5a093c11e462191820f041a98eb3179e0aa41ec4617827627140e0861707ee0fe463f442b938a10ac74b461786a62aea309c2d9183917de4558c8e8beb22ac4188e78876f26241db442f915e2c7421782f08ad3240c48081a31d350d8605b8568834715540d141d58eb21da44e941d383aa074c4e2836109d633a401e83f7179205f474145ef839e27fa2edc8b30b26145435345cd8b1e1ed21dbc7a3115221ba1dacde5076a0edc4e8427d9d9609f22dccaf703d5068657b81a08a3b36a428e45a39a06270c41387868b3f26b461089db1a2e12d46e384ad0b0b228c22d44cf899e277229bc4cf1b75148e5de89dc8a3b2ef46dd44f59aa2273a276c7471365130e3a389b08017002c4d844b59bf226aa221cdf90885116e6fc864a885337ec4d543d39bf6192a1c3c08f070d0e664ce89c6829f053c3d7437794520e621b8c8c70a450dae0a5845a866f130c4e3407180d601bc038432f86e2271212dc15104b5003e00787268307060c4df404585b201120dcc6210a39026e0dc809a861f0cdc4e2430791b22712094c1c502510b2e10c832e85130b2c31f422f89da137a10cc10f0e7507f63ae857b022907a62c28536834312d460641958cf627320c8c1a115a9063646386d082df00f421c8333061d04ee0208b4b00820cc409d8275177104ee02088ab02de063409d41758f2634f20b7c5950721045628785e7043102ce1e08cd28083168c4e2804107de271c46389651d55010602081e9008202cc4ce83688167168c4e2875d06ee16542f788af17ce00ac2b1862902e901fe457802a80f724547744041938a271c2d1804114ae0f9c1bb83f707f2231c2ca875d01661eb408288af00fe34ec5f3861d0bb6145c2b18a9703c20d4c0c88497038201ec34489c707ee0fe43d6875d07ce189435488c706a60f0408a849712ea10a463281c1027a12043d584eb131600cc7018307057605ba0c8c6250b220452059c75d0b2a27144e385a30082295c1f386a906ee231c4df8105115e3b1430580b3138a271c2d183f907ee37aa059cd3b0eaa2c8c09185db0b3e145c2f580b303f905be21d88e2822b189439f89c70872299c41982a90daa058c42f819080ff0fdc03f40b3923a13d431288e5106624546fb8e0280ff374c1e980b280f714142dc8a0b111e262c08a4041938a16542d189c706ee0fdc1fc875d087201043d682531bde210c0ca8a0b020a22bc03f822f048e05c40b78ce913e61f3427584e10a2e01ec1a7800506d501063ae89c50b2a168c4e3837707ee0fe446389bf008225b44b88353115e3b14015822f111e262c6f585db0186368203fc49b1b5901063ae89c50b2a168c4e3837707ee0fe4457802b0bde2f9c2b1822f02ea17d44e285a3138e26fc3a083e7118e0ddc2ca85cd020a22bc015875d0bde05d45ee8b750e8e2d5c087874b136233bc5a28b6d0e7623342fb8a9f1a0610e457b87091bf6023c7158c9b1626) (ReplayFast.packedGroup 6 0x1cfe4c589830c0d1c4e6a4868f04b2244c389429791520a5a12ccd0304b21c4c41386a48d57340c43c86aa8e77023c39f468595ee2bd439d8c3c8c9b1ac40d0874b15ee19321b6c68513810c2e1b6830a8aaf17942ab420b82a6082a39fc9bf0afa39ba209c41305f5114e681845283f707ec33f473b84de382a355c79d104e151a2fac68f0d5505960d081648a0f308426c89db0852141c25643f197e60fc22dcc4cb059613fc6668c5a8a0f345c38d83d2868f27045f88af7068d05e60b681790be9097e1df825f104105360a681510a0d07fe35885b903fd06ae0e6866d0355110e6e484428e57372443447279b8e110a38dcdc71d011c666d58db68cf733e43c544299b9e10a225acdcf096913d633d84f48e27398c4e5425984b2272a355c2591399086610c88cc8c9b356446645478a8e1e3a1fdcef1137d001e00383fa8bd31aa435545a7836a1932258c5a7096111ce2f484728b7b11242de433d90960cf22d3c1a10b4d1c1626685a28e0731cc1b985a28d5f2f6c4548d15110107e61088ebd026207e21f8c6af05e1013e1f7804e83d334540f44299801e112c20e83f105310ed615183b485ef315c02742b9985227045ab86b117e216e4618836b096100b64e2886716f600b20d0c1a103fd013e1668e8a805b0b3422483d11e06255c5ff82ed009e00b417b82b88bdf1a4427d898e85330a64007449b8182126a2bcc867059a11246b5843f98ae08321f9c1331b4d0e7e3ea8a65073d0a9615281ca87c70f8c0a1c3f30285108e4e2844b08620f7c2f7842287cb19040608e488287050c0de8d7c87c72ffc24d82ec8533172c2f34133887e2d34515824d140a02c41f28133054e127c1fa8c6b0af20b9c1f182988e03271422583df08391bc64df8b3b112e3afa2f7c3e50bdd1b9e4c486888b17019c2c546b593822fc435a46df938e230461746d59a921a3c56d44a193821d6c28984a0829f23044ce85090d5a053c2b646c996ae26fc5b68b450e791b065f885e9138112c657b84b08d6b2bdc3f5424b9a92092a113c22713891abe31986e68d5b271c356892a8c2f185c4e346ad952612f229fc53f05e11a0e4e389650d051a2e31c89270d151aae4c486390eb61bfa1c9cd490d1e0e4a351c4d3184119d66028af10cea395a339c9e10ce5134e34784d28d3f00ac546469b924a1d8a34cc71315e51a264838d7a8c9f1d6c31c89271cad1936126833112e5192e04780aa85032f7410c8c290502031231fc8ab157916f649484510ee514fe2e185bd0a7d18f62c28b428c6b240448181d5164509861308745182517a61b5884a8bcf2ffc5874299893e0bb41fa82990691178609781bd131916d670585b50ed639921bec57b06f9174e2f38df286fb1d742f0421797da0b2a0a3c4af036a09bc0a382170d590a76172829481572f8c4df80ab16ca0a742e2408b86a6022c1d3837c8b8f0d4c1a445b7818219022d7c6bf13821d6c2e9459f8172130a0a4c14b0292161c486457790ce2cb22abc5570c7914de4e0869f1bbd14a60da82710a7511ce5ab8529137d0dae5ab8861137d0bce61481ff18622fbc4e08bdd046211ca11cc1b50a6d003e17989c70382003c4df89c5047223547268e408473003c17989c7047227044df8a03143a0daa2b3c7df0a2609a229bc24d12e514be3a98370847326fc00789c10472197432f87330f7914a65b68b4506790eb66818c7319e20eb46a18cdd096e0d12179c00f137e01f417944ff98b621ec25c44d59382141c250c52f0c05114e26a8d3c882b27042888e4f07ab270449386390b610bce00789c1137e20ec179824d001e20ec5018c1303862a2a179ce41115e15f472683b6818f20ec0638e40858b18e412a40939382249c04942558bf61c5a101c9c10c5e2b62063c4ff1a29003e4e280c7137e095406389c70382003c4e082030e5e1ccc394860b13da181c26888c7131618d212ac9c7038212544e083531482167a101c0c7138e070424a800f138226fc2c4860b13da181c433835309a2231c4c58c4f0eb615bc18889270c721e7c5f987e91cae124401a850c818f271400789bf133a1afc4e0875b0dee093421c80c7137e003c4e086bf0eb626742c484d1040626fc00789c10dee10e45bd886709a2267412682550f961f2431f861684ab270400784d1133a095432e865f0ada185a12ac00f137e270437b8589133a1afc3ad84d10aee10e45bd8867049a1cdc2db8d9904aa14dc2b64255801e267430b420380ee144c28d84530bd617a410187cb0f9234ec4f48c1b153618cc3a4890b0b8d080e457899d0b12221445c85af0589031e1fe8e1f124e230431c89830f4a105406388fb1d6e0274484864b0382095405582f310ce000c34d82031cad0bce2958349176e0b0449682a31de60b241a0856707aa128417987ff0a51159e4e0875b133a16244428567100e2a72325c9c107fa1e7c4c188c1124e1afc4ce86170a12214c0a786028b8f33542e381808c7f1afc429856d153614da30bc8c1171d15de4df800f13821bdc21c8b7b10ce1afc4ce8589049a159c233874d0a6e003c42886028a6f0c64319872b16660bb2229c97f0ed910ce6d58536812f093424f84330156025a007c9c5001e27044df8453124e15dc0078a03138d15de28d825b06d722bc2be851b124e271c31c84110eca2d544f68b2f1e0e))) (q (ReplayFast.packedGroup 6 0x9441954193892a0d4c24384a50916271456b81291b5e304c1288ecb088e0fb407383cd0772044477985c68053271431d8639131a14940144183933a26fc2c48467030615b206ac059035a271406a83f707f237aa0c2c1850326075c50040d5835a271402c8a03008202641a98495090e129469482d104be0d4c24a8deb049a04ac06a41d787723bca0dcc9c5140618e44df8589087208841a98495133a027412687b7176e171c29584c51d521e945d782c108e2189c75841ad8e7e0d4c24a8059138a26fc4e081b9035a1bdc32a860b090a120c46381b28373016406141b393821d6c31c89271d52396c3cf86ba835b0d4c24a89c509a201ec43389c5138218e439f89bf124e2f1c754879f035a270431c8ea90f3e1c5c4df85df0236160c42984fb0a220f5413087670eae2acc23385c113260b120d6c60b189e030420a86411b021dac37983d51b9a203400740c39382271450186390e7e249c0d688c707de23cc3cf86bb0366271450189c1124e0fbc31c88c711e61e7c35d87a50eb60d4c238809d072a030c45b8073005608e20d9c60b0186193a0d6c9c1124e1cfc24a89c5094632c42ff8483029a0b34460899d0b5e2a6c007885301f500ee01d81ad115905ae4e28439156902660d98059013205ac13a89c50872126c126846f017e1eac7288a6f083906ce5018058823726fc5e38639130618f204cc059023627141a984d100f6026208dca0300b1030e4e2843913821d6c49386390366124454d88ad062637c204cc9c10eb6287449386bb138a364c061800f0332327c6b5831f02361eac189809915360ca2061c9bf0b12270450e88970a9e1d0430482130a02180c17d883d0a8101ee46388c1157501663b189c5036236d403d873f0d1e0d4c24a8d3916ae1ac44df8b4516da0684322857d0efa369c6a488af00fe231c1fc830117e20dac32680590c16181c61e816501861a244df85d31b6a27145ab86b1168a2db40d086450efa369c49484511b261cc43a38c5b18ce13342d18cdd1ad20862061ccc3059a13ac6b48085030e0e24314802b18ce31cc26685a318b2141c56d84df05721c2466e40598ec627140d8807b0e7e01fc463868907f226fc2be88af0ba60d4c02c80c3115e12544df857d138a1f3427584190626021444f889307860dec31a82a90d9a299c49c893b1191030e2158cc31252113c22887531b2636846c080250fa61d1c3b58759099229646d782430a2a094417880e70d9a061c559873a80ff26fc2be88af0ba627140d8873f06a6107455d892908a223043a98d93004a1a246d08d810fa61d642648a590a2a0bc431b86cd15222acc3ff841880f701643b189c5036201fc46383f9037226fc2be88af0ba6225c2a689c506be20fc2758e41018624a43a98d8117d6364c4bd87ff05f6296403d87f4818726fc44b857d0a9a28e44e28957056a32d430687f50c3225ac4b782fb1a2a364c06181d6837301644df88970afa153445785d30ec605ac0d8807f118e09a46d7830d051610ac0dc8059137e225c2be854d115e174c3b181b100fe231c15a87f5087906e64df85d3138a24a422787531b02364c4c5897b05f612040dc87f5091e24544888bac851715344df87cd1d7e16ec145896b12de21646318bf71316030c6c0428b8a9a28e44df878d0c1a299c17d8915122221543448bf7130e37da061c923018509a64df898310762cf46c08ebf12362ad203fc059137e15f445785d300fe1254241416b943a26fc52b816a8433137c27a416b82d639da03fc9bf112e15f42a6883b167a3afc75940598ec626fc2be89c5044210e42da88c707de0a7445782690ec6271411089bf020a15f445785d31bb2340c2da829d07de36d44638b570d622d145b681a10e962f7410c84c115ee19143be8da71a920ebc170804118521e1427f84cd0b4601645f880c51c6a0a2c57b89bf168a2d5c43e807f18790a2e12c86ab15b6131c4ed8429095a0f4c38d8d171ad23082134c4950d1e181c170898b0eba1a246c8800518e2171a02cc8af137e15f43ae8b2306fa05ac7628a1d0ba618e472389270a3601dc1348dfd0e2e2d8434585eb00b225ec374828b0d2a0b7416d8c1a85c31d8c4e28221137e04142be88af0ba6376468185b5053a0fbc6da88c716ae1ac45a28b6d03421d2c5ee821909822bdc322877d1b4e3524633868500fe31cc66e8d69187a13342d18e3504b2141c56d86ab13d612541a9830117e10a764e283ef07f2231c21c89bf0afa260c23b88af09662ad43e684eb0832225c1e1829d052a0b844a845b58ec60afc24a84828967174c6d08d810eba16d215fc9bf138a12cc2be88af0ba610e470686271306230478282bf0d12360473385b48ec70d4c24a89c1138a13443b188c706031d944df857d115e249c1db83011b411d8e1a989c1137e15f423e88af076d1d5650e84a080ff09bc29d8cc900fd0f164e28447078a0fb23a9c9bf0ed2261c6d044f589ea2b6c28342c785220b1a3a7cc210e9b345c38d474990a6180a2b3c9c10eb6249c2b3443d85f6364c4948cc280170b7c00542e588d6002a16fc1ff0edd03564fa8d6302ce0b9c06a82df05ca10f477542e782be2d9417082e71445044e08983dc853b125404286b314560b7c14e470b98da30a44d1887108e5135e3c284d70e161dc23a3c57b1ccd006622a80191b05) (q (ReplayFast.packedGroup 6 0x13641d86f0809300a44e388c1130627140a089c1009a10c4093808b02261afc153849f10ce267402484eb0a122e3c60588d711b6214c3668ea106221f444998a0f0f4a3c3c5364113828200a4045804d13821a0c0c140ab893e00a44e388c1130626fc2848c0b1256235c46d8bb710a61b3442b8ea08117013401489c71182260c0a089c1137e02ac02086bf0eba022c4df80ab005201f44e3408b933a022c5c78d710cf102ae5ab8b6d028227044df8b4517e20dac32689c5009a10c401489c711821df44c1800b1a0635246338c730e0a05d469c868f054e127c62c8d690cc61a0c67782b90d4a137c36a8c2109b201246da868913b612d4256845b0e3636e45b58d4d08a63784385834480932704225814700920f7c18e8417026a0be2045c9bf0afa127c4e28431036a08840588b4d012e093409b808b14322edc344864a809b05044e0826f0052271c4608983137e013435f899d0b121d7c2848b8f12c2214c42880ab0e8a295c54481e90ada1cdc23d817f0ea21bb438b82550bf102ae01489c7009a27144c181130d7e063c460899d171e214c75b8c0b137e16240a089c1008206d411080b1087209340a181f505f22edc3598689000a0a8c04785bb0fa602ac3e68d151aaa04e431b87250c21063e4e3807d137d01360898141138235a46d38029031e34e46a48c6716ae2fc416f81ff0d0630a457787030d1e31644d68c73138e23043be89831a06050c75a8db50d12276c1a2804c831f27041378110822705044e0826f0052271c4608983138a26fc08986bf0eba0df42bd8509133a22bc6408497171e302c2e9885310a203c411080b10692001417d8689095e10dc158839e82271a3c5ab8b6d028227044df8b4517e20dac3268da70efa002c6818029138e35246338c730e0a1a0c0ba82b91a7238d438984df0daa131c6b48663184233bc29186a51d6a044a0bac9c712c623044c189bf0afa20ec28481850dc61bac28a8be682bf1df44ed8da71ad200a426f86d51842345c39384ad0e36116a03fc07f0bcd01366b4877d0052271c4df866319de12d467884ad1a8601320a0c175001e05040af89bf178e00a44e386530ada029437b898304ea23044e2849b0286053408d83ff0d1216147778e110a2213ec34889931db60b14168829f131e141441787f30ff20c2a0c4c9c71306230419b8409171106164e38a1d1899060e4e28867024e13ac21881b504ea0934296849b026e2ffc045893317c2341c1558a0e82bf05044938029138e26fc28d825b1d3a156c2ef4141938a05d40078029044202c40a082750222050c04e81750052271c007814104ea093406881750c7200a44e389831182003c0a081430e2e24241ff87a504ea2714088849b01620884295824d0872142424b8183037a2b9c1fa8b93053e1acc1a481dd05920bd40af418382820934609409d8052271c46083ff0f4a260c2958927137e26742c4809d0d7e302c75b839d029e2edc3e58eb08287219c4e28b7b07c5050631c8029138e260c5ab86b102ea30a405c8bdd021e2bbc00780b1138a0884295824d1182167c34789271a0635244df8b6d1d3a2d1428d857d115e1d9420882cb0ab6096c1db8b230ba616e447f8dd90e0a1e943cc8257030630f43648e151c6a09640a089c502862dec4df857d115e174c74e85630822146c05882210a56093421c89270052271c0a583110f960bb41fa808506ee031c20c86b3081e0f0c24b8b3918d60b9c09c8d7882830bc42e181d10a12319c4b189a30d561b541f98d69135a00a44e3898311821df46a485c30a12258c69c8d6908a605020c1c5710dd612bc6058b2482eb00a434141419842353406acb6b0a3a0352094c0290d05011e4ed8046822712d4256845b0e36345c28e8db516d6051c0ba4111938e20ec12680d11515011e25a8c21008e12b206ac4cf01871c6c393827c814b1d9c29040998e823152045c35106aa05041fa407f938a005c772400992fa0022021c9df0085016625d83ac809b116c36a874e808f1d3422d40438e32110c256845b0e561df46e24029938a010c1f38047009a016401489c500861ae441d89bf138a0f9c6678e4080533b24014807e80b307240e2872c809b1764023c043008e07240e2872c808f01340218137138a10c40c783e71c1a124c35c804706a60a9c12f8d1d07c227f446084890116262c25282bf11f60f140dc863b0309011e02189bf112e011c764404d8382271402183531382124c35c83e101862304180404790763afc4df4043838201644e2804707f2010c43384ea808706b44e2804707ee01641fc85e701aa26fc3a285890132010c30384a506a60c3424a89c510ce2e0c2158c4f04a2092460a804d179a039c1e683b9030e0e0c04782ef02263bfa021c9c507ee0fe42f389bf0856162413a875f0dee11c43a28a57118e1cfc1a9849510ce2ffc5c187ab008609441248311009a2f34109856d014a3274227896101ce061c5d7808f0f661032023c0d5035a026402c8d290053271416982d1145a12542418193137e1afc20e875f14ae23042ff84a30e7e0d4c43384eb0252075c104863b138a04a424a8483137e09d437b8353091600a42928247030e00ac04788b703060f0c5db8047022206240ce83ec84131c5c1098003168601cc10487511566060a109c6b3176e023c0c141d7877e) (ReplayFast.packedGroup 6 0x1c6a08dcc9f0235045e27581168253271c6e18e331855046e08d807f087200f451389c71382280c20e8e5915fa24a42cc87650a36080c093c51b115e1f3410788190f320d3a08dc07f0bb102d605a828c822704e465f41119d3e1f0a07ccabb0382078a06fc653159a13da060c0c1138903564578ca0818f271c24a81c1148103160e1872f0951030e453845c8033054c10585f5003103062248ae481571d942fb40198d460062052cd490d1e31ba04fcc21003326b400c405996e6016204ec9170ca6195c58f409782a6151a045c52b056d01fe09d868280b32db41d9818b0679015e4e389650dbd006e0da80070b4e006a02ac24d103a14ea026c5f5135a378435180188077340c229887909a617d401d404b800e271401280670a66162a024c007137e03e41c84047920e015a021c00711521e8c4e48e05038d0106681845310f2134c2fa8506807726b4023403187ce30aa016c2cd089210fa014c12b13e9006e1268c128033345c29180c2801726fc2ea816b1b41001e01480070036010400c89c70016271435f8983133a1ab44288853137e03c411080b1026602aa003c029138e006c0058007138a00c44e08927005a15e401d402d93821d6c493851315be0c1c26a401b800e002c3638007005a002c4e2801b10ce10c41668029138e0c1c02185b71351010e4e0876b07aa20341fe402d8016001c4e2801b10ce270449382a7086200a44e38b4d0aee24cc2f08e450c762304484840b130623ea00dc5d90016001c4e28a7d08622d3457389bf0afa22bc4e08029138e0edc34180968017001c01489c7138a26fc460800b003600b44ce804304ea260c35f8b8f0fc2304475b885310a203c44e282210162050c1a4839b0e2d010e4e2800b005a00a44e3801b000e27044938579007604a475a809d138a26fc33187a8807727044e388c10b5e260c35f865f029d00b600d8029138e01f44df401b8016271401d800708a2006c439848d04ea015411f8029138e260c43383d111820b3458780c100b21c5c484812d1572027c2f383f50566012c1d38cd080372714003800b007609d402a823f003600a44e38983118226fc4938653014a2f1c2b68189132600b412a856f029a20343fd85ef023500ee00d8029138e260c0058007118226fc4e08639014a00b438b856f029a203440088090bbe0f5438e87571565006e4e28007059a10e400d84510841006e5ee8b5717de08c44e08639124e319c358800700521a0c61480b9021e2bbc63983730016006c69c8d6b138a271c4c18d6910ce1a3c460877d1b4e244c6a4852905ee30f41798db51c4223ec142890918b204b44d68e431bae276c1d989a30cf6350c36a8c211a2e1c9c256871b08b5006e4e38963118209344c185090386304a00cc9c700fa26fa005c00b138a001c22880f68017270428d89270052271c46089c5000e0b344df89830bb218e43b2857d115e3a740058b230ac6112447f879904ae0064207820c8017249c53588af137e15f428d87a70246002a00cc24d138a10e44e083230c5e080c340850d02ce00ec01a812b0a560fd4514400b97a618bc3ea40078036001c01489c70d7e05044e08041118227144df899d19022e3c429885101e2088405881330155001e4e2801b086200a44e388c1130605044e082a7093e001c433801900fe04bc1f585e10016101a00cc1411382006c2118006801724244984007805205044e0801b009a34e46a48b5717e2002c0ff82df00920d0c6338c730e0a1a3c62c8683185230f43be8d03138e26fc5b6836b168a15f445784b10ba6137c36a80070e0236d46b48663184233bc26c86a513b612d4256845b0e3636e45b580191a99001e69c8c2917e227046818029138a2d5c5ee822102662bdc1a38dd91b6a001c2298d69049619cc1c9843309b2010a00cc45300323782026c9c50862271c4608983137e225c41d81850e02013413a8110809b26fc2c388af1d7e14542e98ab51b0a296200dc029138e23044df801b133a2e3c429885101e2013202cc9c516f62d6c176404d8052271c00d86bf13062304026818f133a3adc60889bf138a16246b4868f1a72012461e8b5702822fc40ff89c1008230a45658da705be0d0c0058d4917ba0884058843915ee050c11886b506922edc35984ff1b6a1a24002808f0e0a31644d6815f1c2a31443e981e50b89006e6d38b5702822fc40ff82df00920d0c61e8029138e1df40058d49137e319c6398d690e0a1a0c6148acb011634e43478c59135a006c02681410286270200dcdb513b612d4256845b0e36345c6108adb09be337463680588033115400d801901bd022e01489c71182260c4df89630a121b0c063404d9b4e2d5c0a08bf103fe0b7c0248343187a00a44e388c10efa002c4e08d49138a26fc5b6836b168a059402680410af630a419e84b90e0a267464088af171e34e42e9885310a21a3c0788c5917ba08840628af71bb2137c43e86d508a6131c6a683931ad20352026cda70052319c0268b5702822fc400581ff05be01241a18c730e0a340c4df8b4500521a0c15c8e350e2634e426f86d5098e0dac5b68c3d18520cf4347877d138e35246b48663184233bc29186a5096a12b422d871b0a3a2dac6a684531bc200644d1404d937e15f445785d3138e23044c188971076061475f851514b21794026816b1b01)))) (q (q (ReplayFast.packedGroup 6 0x32c28481b9059a0a6c127808d085603446d7895704ee10d40738385093206b20dbc311130606e40db80bb0f5a0a7c61383f507822cb40658289118e2dec16689c119da071472e8def007a10e40f6813906722f2c2c8852b09ba0cec481890110ca0c840cf85a5132e264c3f88535146907164e0865703d906e61e081c3038206f457383f5053e0a2406588c70a1106de3d68047138a093c42183c1011a2e1424e8499051206dc0d689c10cae07b20dbc047049e02347568983170a125c46380d10a1106b62cc83c104d609dc19a81ad059a10aa0d6c8af01ce27441e583dd0a2a042a054c0a91a6d01864608060814f27a442986ac80c327144ce806113821afc4c18eb7035a26744c186bf1d6e01844e0875b011a011c127850b170a3a3c0da885110a62a6c053856d062206da0d6c9bf000e012437b82cd108e093421c8d6304f6107a060cc570181029e4c18633035a36ca051c0a7014607c20dbc08d170a142c5738c110fb2149a0cdc047009101860cd88c10092001c2b089c5059a11444df857b0eba1afc4c1899d036e3204414819d0382361c22f829b049a358c32d86d10cb219545468873109a11dc067800711521b9c3d18bdb1312271422889bf0b12158427e8223075209945da82fb1b020e1c402806083371afc023808d0eba26741278983033a066c0578b85026207c40538225168e08d44dc41ad8272183a0cec8c11d6d066e10a81b503ed02be05480ae832f02dc11e4193816e106a0a7c0150eba053a0c7c04715da0a84573418b85e22c74657418989e2014c5738bfd05f1061602381bd0c35060e3d680e4815f02bc0f8417f8f8220ec44a8e2c82eb198c3e088b90b2a0d5c2a5828282e706d459a416796da30a426b8cdd16e6059625b8e8882bf06f465c415d9dea13aa087c10f1596011c614411989da130c3848c29017100de01b811882ab10e401e815c822f097401e84391dea2e2c08b88ac82a70b3426f411197ba04420a7c24f001a01e404085631135051e00389890f4626fc2c488490d7a04762af8387069a1eea021c0070f461ddc0b5804317d5015e00388b30f4626fc2bd88310b02033c65384fd09f2145402b40fb800e211c4c089bf0aea157c047886b07520dfa04cc589137d015e52386e6809326fc2be8007028e015c04c8147124e001c14b88a90f4627144df814f038202640038331009211bc08e827101f5053e5018e0b0aae1dac5a7820f1c8e11d43e48afd0aba14ba02bc9c700ae001c04c82970d1a1f2471e41478d06270400388a9137e09340e080491c16280c59f876b0d4e158428a898917ca29cc318863704ae34545ed864705e101260e08007066211bc13a8048828726fc52b81e88283090c2b08c828133001c4e289bf059a1a0c04c81c10282013c5018cdf0a7615fc3b5847515fa33a446385bd0c7e04ec4c58981165d050608289c0816b350c6f080b48133050c4e28439137e16240a08683059a001c22280990d0611140a189c5087226fc2c482cd000e051c5388d1f1546006c54088ab0cee15842e74147828e050a04cc9e50ba218e44c486a90eb6026437d8d1f15461e843704147828226fc3a085891c2d050e08289c082831a0c00389bf0282050c5018cdf1c1615fc3b5863e82870414003814102aa05dc0b985e9138105063418141140605043418105088a271416680070e5e1ccc3948afd019a006c463871082831a0c0828445138227141668007137e15f456e81cf15fa033402a88c71ada1dac23a813b131624fc5974049800e22ac0d880488277154c00341358ed609c45a340c38186192205ac5f509a602d2094c22f1a5a350a093c3171132119a089c9c5083a255c16987aa81f7270430489270c721d6c354819b026a0a5c45485d10f4626243f78bdb05e234540e387910dfd02d64d68c2113b6345c21480b481bb22a4418877a816b1c6c1e984ac80ff00f42e4403180622712023c9c500fe270402380b5133a065c21c811304a6210c01e8983024e0a6c1e0859501ba1d0470b865f0ada03ea093c9c5008e02d403f84390226260c4ce836901f600943a44113816a011c03f89c10a72044c274411d8b2a163208dc8af1382146c6fa8b4f0f322c7408d402d805a271206ec161059a19c406e40b5808e02d40948682816b271421c803d04a601fc4e080b5016e02ec2cc80bd0a3622bc0938e4d18ae10744948aff023a0ab409d4127816a02dc2cc89c5008e01fc4e08683024e3abc57e413b93821d941a7862d0b6234ac3404137912a13ca093c92711821d944c18689024d02d602380b50d0504a64e28eaf193d046e28b8093069d02d64e28eaf1cb1011e4e28047138e0fbc1a984a7071d011e305807f1382046c4e28137059a271c3b085a90c7202d408d807f138204a431c85a9138a04dc16687610caa139c0238a3905f627b446380cd06da0af43348402816b094c01e8c9f019a1f5c1fb83f90a6e02d41b8879f094104de4e28137138e1254604413780fe2704493811b0d2e146c3b083c10b52159c2ec86390d0237bc129803d01121c3209ac8a91382249c37e85d113ca18e447a8d150c06156468584128253271c4e283e7025104ce4e08e1e8237046c4e2411199ba085c0888cdc8107020c1eb80eb01c9044626b8111059504be1d583968237271c08d83f707f21eb466f412d8efa) (q (ReplayFast.packedGroup 6 0x58c1b280e1173e01bc0c14075892a02341ec837f023e01d40d2420d8386260c356420b823e0f62086c9d1077a0d04086420992ba271a103c847138d080e24a835306fd04760de89c7092a0fe41a9847c81cf260c073411b8176012a080c4510d6e1b441fb8c7e81d3093c1b040e78b8612f2065c3cb079d02ae4df8573000d00ee0cd8c2916da06ac5658af702cd00ae2be80aa8023004400a802b138e1eac00b83588057005c0008015151e00ac4df80071ca22cec5bc88c113020fdc08089290076019c23287a30b8618dc28482f11c22125c08e403b933a09344c088c1151e2c0c0e1853b03d2304c3b58a5c805700ac00b80151ca100ae00088c707ee03a4080802b1306005c1e080cb0a12031407385c2805703a43e283f7133a094c54780170f8222bc01588751b2e06d44e0803b02da046a01dc24f03d212a401d8888805722bc07487c50f8204041fb88c704c602341298a8f002e260c101859902fe00ac58b83810bb2032c1d283a11d32142410e80d08407260c07487c50f82004400a8c57115e0d2c08083f7118e2a3c00080c50a12324c0658073162e18dc58e411b94ee046a015c03b0b3200aa0fac77119ba059439e41f1801a0054725404d8f3a36d43be804c807702344e387ad03e2369c05d889d16b2267463380bd112a2a141e383f51ca202dc5b68bdd065a011c61486b101722bbc3818d0318e635a405d80bd1a72023462b80e91b6a0e043be83a30752115c6f684cb0502137c71a803b013e38f41a341f187d2127c06b8b0481f30f0c05d8439007a06b427583050f5a03a420f402b805622241ab8a8f01f2271a0f7c5990b2a08f20f4c5990e6a08f20f0c76b0ad229b207dc5990b2a08f2071c9c50096134470f81051381017e1888067189d012e4e2800b01c600bc02583f707f237aa025c6270226001c23189bf0afa1e8c454805f11120f0c24a89ed09a20d4c07d804a811f22a45fd8d1519162f642af808f10d60ea40c3411392521072071c031001632942ec4031938a002c023824f0a1602dc0468495007a0f0404481090b9233ea005c9c509a2042c12781c1001622bc4e280250062044c4c181cf01c6024c28a85c303c1038e4e2810b038222bc0e7800b1182260c0718025147236043668929163a07a428a880305e21dd45a480bd0f5610720f4c8af0bae156c17883110a91078641686150f71073e3b5875d047500c6071800b138a009408581c11382146c493816d0062073c1018dee839f042c0e0824f1382146c0b6809301c60bec00589c1124e23046c94093915e18743d38599047900c64e089270a36230445780930e862c7408d87a70f9a28e417d879914d600c42d589350576299a0b6c76b0ec208ea0abc9c1124e176431c87650a6e37ba071c10b03820494287816d02ae042c12788af0ba629642f981e1039e00ac04680e2839f22bc28b89c5021607045a480bd0f56189a092c5990b2a2d22089c24f0d3e27fa085c00b138a26fc003802f0afa009446087a300ce26040d88113138a00bc00583f909d6042a089c41d12522a4447e81130afa22bc2e94113947218dc29f410b937e001c0d889810f4623042be88af0216224c44f816b0c6a23f2085c0070f46211c46089bf0afa22bc20c860500ae382a03ec0070f4623044df857d115e01f460c8e0b00af1dac353812310063302020c171019e27240bc8d7e80172714020800b0a36066c24a81c1138a1d9428984d11c3e0d4c49380071576313c12d8c7907ee0fe418882f1027231fc5f982e8808300bc2b3835301f100be024800e801727142688057187a00bc6338bf1033612540e08c29138a0d4c55d8665189e01ec1fb83f91b4e31fc0e786c105a6001c0cd8c2916da19b405c81ab15de31cc681836b137e2d145ab84b11c6a22bc2e9877d1b6a1c0c6b487a30ac2262437380c71a72137c02089a318a605ac36d800a818f262441881710f2d015e24a8c08805f125402b8353181227140cd84950382313c1888abb118e12044c580c70cca266c39489950e5e22bc01585950ad21c5c31b810b000e31e4046824f027207dc092802f118e1c5c31b89c503de0bc4149879f11c6103421d8112805f0f040174125811a0c442ca88af078200bc2ad82f1143a1e241ec402f958228ec44d802f0451042e45787a3040e158441288fd09fa28ec48e82c3058d015e1a989c503d21f3421588af005616540cd8495038212046278057011a093c5dc83c1079227cc01981f704ee147c07281250215015e3e6871f0f921f2c24a800700ae07c40a381e283e3125460441e9892a07044e288b906a6031c2408abb0cca313c4c588c7062207a44578595110a0f0c1a98ed50056066c24a81c1138a31e4046824f07b204e47568c93055207945918da111c624a421d811283d3001c2e688451812078a0f2c37f00a601d45a9405996da0162088cbef17ba36240e689c118520bcc10d811083473b9c45381a283c726242998baa83bb3424271843b06dd075e51c8afb05f618bc32841d1800e26fc28a8b0a839f15f44df40978ed61ca42984019812e006204fcd490daa1a3c62c809e838f2bbc38141c5938e258c4208c408373271c35f89831076267435641b79a2a046a0d6c4391de9039e05d83110f5a0a7c61389c7036e0c441fa87ad053e02ec6138289118e11444e389830782) (ReplayFast.packedGroup 6 0x17ec2ee876b1c15009600481b10062002c01280670d9a339a027c0311156211c004804f137e15f444581b1110e224c44f80610626019c3d18d150c6a18dc36740618062002442388ab009e0414085404f83822d2409280bb1102002c3e68100808b082c1bf403180620414004403190ce012a004c045049a070426880fb1182000c4e0863901ea125475181391a822bb430f89830eca002401880b7017a02ec3d687ab0096257c38a8ce1055223ec3f288dd127a25845a386f30e1e030a018c1c10c4200c42374045805e013a015cb8503c9000e04b800701c601142558083012e23040038981108e070418980bf00d20194031802b138209bc09f8003005604144e04003804a019c178863708ca044c236807d176a1acc1d480030f461c5c74a8a388057011405f8083012e230400388ab130226fc2be8557005623043178b98805700ac09d40458382188404b80071156211c4df857d133a18141a9806d07863bcc2ff849501361eac025804500c20d2204bc5ff07ee0fe43d6809700622ee207ac047009103ce11987228157245c2d2408387de06ec251406b937e3064003405394ee06da018c1c1046e08b40358275015600bc1e0803100d609d44e0822d015600bc02380f5078203cc046850b092a08dc37b818900a62892018c031007a020a055c06b04ea03d424a822d046e07040278047078203cc1e0803d01062b3a027c007009e04ca035c595133a1dac03582cd0156011c07a808d045a142c24a8237133a05d41a987a90d6501ae07a822d046e1dac07b826f01fa066c24a81c10a160f0402582950c520d6c151806b1176053a07ec00702160744012831303c502ae45789bf000e2304055863f024626043d1880514721c8447e40f79382252c2b18629009503d64ce896313061afc46085be81e70d7433e40cb886a03ca04bc24f0d95024e07285ed01b501d60df81bd011a093c1e084eb1dba2b9c3d68dd312ee13c4019851f115e15f407285ed14b1006e01e843902d1003e00789c5003606b43498af71381006e04989c7003627144ce809709d62bdc00d800f138a024c4e3899d13821a4c03a8439018a19bc583862b167603f43b58929130618e433a8e60812f003c00981f08127003c00d81c10126004c05d808119762c6c1af85fd1cfa07c404b85630e5e28ec57b81a5000a006c399800f138a093c0e081e9180627042b386390f2a0b3409080cd102207ea049c00f138a006c0e0804b059a024c3d583f707f226dc1678c7f0a3e1ccc0668b40812727141668afc80eb003c21c8ef5003602ec3d6815d002101be4eb89c68043211c4c989970da613f2007c049138a2bdc00782cd0042231c57e4021980a300c57b89c10092003c00389890c72271416680cd035e06a407b8b3b089a17c46eb825f02ed006e00d806f00422712037c9bf16de001a010c01b15ee2704349802100de012c00981f1062610e401e836f1daa27043e687c91a2a33a449486bb05d101be4e3807515ee2704349801b0e0e2bc4065806f016e367a037c24d02da146c049803d03e601bc17d40cb938e006c0658963130612f2065c9c71076006a03ac01b0382271c41d81168043006c01081c1138e20ec08b40218042006c57b89c10d2609340f782cd00ea00f40f9811f03ba375c199889908cd01d603a8af713821a4c1268af1180a300c350869d003603d421380cb03de0b34066811f035a01543b58e2f07ee2e444b5896f0c721a6c0d18bd0819720dc65d87ab1c5d01d600d80f50f9d008600d80f515ee2704023824d180620ec418883d10720d5c4e380750c72056c57b89c1138e12ac31c80550ed603d40d48c05180606bc5788ef90042001438686f30196123c241812f0d32058a065c0550ed6271c25582af061a011c12680cb1cea0eac16085630dea08a46a0415b834a375c58d89051576231c1fc8469192a257c5f1815b12ad01d650d89c1138e0c3402a838f0902231c1fb83f9091e2e4403a8a9b036504be4e3804707ee0fe42348b9118022fcc0408311189d03d64c1898b165d01d66028c03035e06a40658ef71df209cc3ed812f01e901be460896303b9006e57b89c100de001c024800f030201bc4e2804915ee003c166800713821c1c5788981118218e40c18af71382006c0e186bf000e26fc1268c1300e9060e17d8a390f36033447f41819312271416689c7019a013c003863915221e8a0bbca91192a1e9448483b4823f231c57e40758ab205dc38387d31d25006e003898100922bdc4e0824d180a300c0ce8075036a0d9c00d870c80eb2bdc55b89c0803706d400389bf049a006c07d80550ed618fa037c075138e047c0e18983033a02340378ef91dee1aca08fc11f1389058e31c87650aaa1bd2004c9250011047e08f849715ee270477c8ef70a5601d44e3804715da2304037808d049a2bc40b18af713821a4c126811f03ce2e920b1c9f502720f041c082a911c228e41908cd2823f3be477b806f011a1aca03ac06f008e09340e083c100e901be1a9835100de271c1ab8117149a3232037c7ad07ea2bdc4e0869306ae271408f808d022e0d44037816306ae0d8c0c287ad0c2e045c3104163938e2cac44e85ad0c4101be02383c100dd047e4e388c1130624aa08bc1c1041a271a070c9e9030101be0d6803d0872271c046824d06ae0d541fa820d022e))) (q (q (ReplayFast.packedGroup 6 0x34e44e280ff1b4e35a40ad86b3187a021435a815f134636d443c80b4802726fc011801d001a125406d8a5706a6051c68a8013108a2edc6d14013801a125406d8353028e295c6488142801b0054009800d01b6010446380cf0ac21b9c063404182260054009800d0082036a00ac9c5002e27041f7844b0839004e0218017194a2702006c0db000e0a6c4e280171382004c00680510095004e06d89c5000e06cc1fc88c7002e27040e0824f0536091c3b581250f56138418980150ac6366c06d89c5002e27046528013143a2f9c39787330a2a0bc40dd804f18f9036e00b89c101b62714228819881b7012c1ad8085092a070406d8133000e010c1c58bb4821721dc00340ff825e271206dc1c101b503761988c6681a70e2c099409b859a097401e81f91db1005e04d80171c3d026e0e089c507de04fa00bc15b002d01566148acb01ba135c6288c531df22bc4114403f85ae004200bc03f138a042c00b81c10136015408d87330e5e1d6c4cd89950c72001c1e482cd01b233a408f80cd007a37bc0828011085a113472d86870cfe034c4bd869d0d42147c4e98bc9064a0d7c07f89d08237001c4e28cdf017602f43d581b282171d944e280070216337c05d80bd0f5606ca085c0170e5e195401f89c501360b340e0811b02b60d4c085807b1316033472d411b938a366c04d40db82362d2204dc00701b6046c66f403f938a0fbc25383530135005e00b89c5000e337c05e81d30365005e01f89c5002e036a0afc439051e13ac197403f807e036e003804b001a0d7c65d8543002900fe0b1803f0caa1d6c06d84e702bd049e333812682bf271400381c1049e18e407a815b06a635040d2873f00f604e40af8cf3120a238c64a8b7682c7366c4e2415f82c6075a093c0cd06d900fe01f815f0c721d6c4938595020a049c60f415f938a001c0af826706a6023424a81c1026612940038bb5007a1acc0d3850c82bf03d412e81c102bd0586003808d007a254411086b2807f001c12e86390eb62714493849506a600fc49386390f3e3c1c0e08132807f05d42ce865f0f96366428c803f03f610e40b0417597e605d431c865d118a184409c81a482eb0bc4189804a824f2714166865f0cba0cfc21c8957145e049a096c51d0c4a04b40ba40db825e2712013c02701b5065633680b915de016c0b281a080b301644d14171836a2cfa0afc4950a89020604683c101c9004e02181c102361884021804b0102004c006811b0382093c237876b02be32ec021415f8eaa3b54270827704d61f3473e80ff1d32158c1de803d1135048e6d38c21098e36d46d3877d03cd041e69c868f0329040e127815e81bb385400783b28127024c08140d984ba04ac5d2405795c216cc06c4043800e1e8c4e289bf115220c444b8043038210e45018cdf0a7616643b5806b1d7e18fc0918afd1676047c55a837100ae18c401787f71a65010e021802f1382111470f4043937e225c06e87cd0e3e041c4df889701ba1f340b885810085079e4ed874d02e900ae015837a832f093c0cb41e5892a171a03cc0490531005605d801500f100a60de80470051078e00981f08303093c023850a82eb06040ba84b483c309d40f04189808e0622004c03d0011031e45480c682cf07fc0b341dd8caa0fc202cc05908e5030606089c481c305dc07089c682bb28b40ae418b9a2a062a0e8c17710d9064e1278192833b12540ce89c6806f00dc4df41bb918a35da08ec24f1085000e001811c82bf011c0af41b780920ae20d9c00313d906be0018aba835b011c60041a9808e3ad20d2c04718f1058e34c8162805309340144181830212b2028c05113e5068e5f8819b185211aa023c0470091060e0248c2916ae1ac405c418188b6000c1e940a7814e271a055c0ab138d039e07389c682f323044e341779306271a05ac003016905d6001842882d314fc4e3414d829a271a0adc0030c15053e18489c68283237c4e3413f800611fa09dc597138d04ce0018480814302844e340d181a2271a078c0f1138d04be00189b480cf019c4e341219d42271a085c0030c0d040625f89c681ff000c18640fd9a62271a07dc663138d03de32989c681e731dc4e340e38006313a061cb43138d02fe27789c68137000c1c740998d9a271a04bc5c3138d023e42889c681070b544e3407f90a6271a03ec937138d01b636189c680d31b144e340659076271a031c8c1138d01864b089c68063232c4e34025932e271a010c993138d002e2aa80f30df1000e00189c4801315945e440038062000c005875d0d7e260c00489bf000e02647008287088203fc53488470f36023a00bc2270c450026004819b011a005c24a800b0042267412783c106a63b4c568802510a6214403081c101e22e1414d81e480c3088403f404f82723972012c009000600c400589830d7e1d744578025133a221c45c87cd0e3e22d44608ba705d615a436687390a1e200c6c040258aaa297c37c40218b2a002a00bcc81001707040108007092a002c0c28c7e8017002401881c10042001c5a480bb017a002c3d5801717e90086018804f128e000c004819b038200940e784ef024a17dc4558983049e050452f82fb0ac21774148823b04ee211c6d781790f3613f40468d4107520b0c115820300420c9c1dd402580120184082802480c3013c01889bf0afa265c4c988ab0ac2) (ReplayFast.packedGroup 6 0xf0407a84e4801f00941ab805100ae001461e80471852003c00d8bef00a22f745ba81eb1596009402480390daa27043478d391a92001c6338d6906ae2db40278d8918b20ecc02a805d00de02f405d80710102029403d8b5900be00b42294081804a011c028835700de01c46d3801b009200e436a8d691842352469c868f17de30f4614800f17ba2dd40f58acb009e316426c812c80e3001405e89c5093e394c0c780c880df014402e807b0c0101760028025138a02340038357049e0f0406c803d023a37bc5d281ed01020174359852b03be21945c8405180361762027c005000e319c0238c2905ca0f6c0078787050a33bc03d8050807300941ab803900ae001401c80b70782006c4e0808d008a012c1278acd00de013c5e383fb0315015e00280b7078202344e2824f007a042408e8089016500e60028047004a006c5f789c11a72001c6338c29001e30f45b681cd1596015c5ee806f0072013c6778bc700a2072a02bc01b16da07345f789c1004a34e40038c67008e30a40078c3d1b120ecc02a8129019e19ec5ac805e80a32d640b340398cae014200dc039026200144e280470072015c0e1808d049e02a400d4057800a00e40418025008e02340068357049e036c0158ae7033a2e1201cc005000e00e40e180e901ea0f04046804b00822c74026800d115e1f2c28a888514b216cc570845880730094006835701b600ac0ce8005004a001c0418ae701d2093c1ab8047011a01c401c823d000a22bc07a83c1011a0034022824f0b321eb418c804f1a2a1454442805714b1020e0028007017a093c11e80050622036c0068045004a012c0268031138a0d5c03a405f800a268c0b2899e8063017c75b402b800a02341e0819d1db9001e003802b0062036c06180450096020c0a586028107001401880070106036c0618045005627040258a9b008e093c3ad89c501c2029c027849703ba36c431981390df61bcc23080870e1a0552041c047006200ac4e0800701b6030c022804b1536020c018800701b6030c022802b0096052c3014083814e013c00280db1b623adc64b405180de013a015c00501e20f040cd808d0062036c00380c3009601141ab8083138a067401081611dba295c0288311049e021414d8ae7005503d600283c106ae009477940f3800a001c120402d805a048a078c0030371027e001809e814f000c05340ab800602aa070c00301c1037e00180df138d039e00181c481c7000c07340dd800605e206dc00302ed034e0018135138d0346001817f138d00660018018813b000c04e89c6819f000c15289c6818f000c36f40c380061ab2039c00300e6271a05fc0030292271a05ac003029902c6001814e8143000c46089c68133000c09d409780060282047c00301a1021600180f08107000c5a5407f8006276203ec00301f901ee00180fa80f3000c646406f800603da036c00301e501ae001819e80d3000c0374067800623244e340658006030a031c0031605018600180be80bf000c766405180060742027c0031df9013600180968097000c04740498006081a022c00300fd010e001807c8083000c0364031800615aa017c00300d1009600180648047000c10440218006018a00fc003006100760018c42802f000c4a9401580060092009c003004100360018a8f138d001e0018398800b000c00389bf138a081c2be88ab169600143e682cd05a20504035802f1c7a33bc3d184fd0752003413a83e4801b000c0318007138a0b3400686e71b6a340c5a58c67009230a40c18b5717e207fc5778c7319e2071c69c89bf040e178c44983c3010600846b4877d036e18d435281010132044c00983eb1b4e00640268345008e1c2a009c003000e271403382d309d60fd41898c6b05520482002cb3b02d6000c00388ab040e140c03180050a1226fc70f89c10f4615f45a5853d004a00840e181e10a750036001800716962714166802f00ce26fc10385e311260f0c041802105a6140c03c844b0e02172c31a841d09d60fd4009831318d6125c154827f02410016001800700ce26fc2be820700c6003459d8e1f020227244e088d30c6e001436e8168800b000c0038503040e26fc2be88ab0f460014356802500c2082403189c5020207845f589c91202174c08a850f03aa1f8441585aa8027271462b83f51d4900364948b78800b000c003806700d201b403e86ae800700341a98003092a00140e480850025001600180db000a295c00a8bdb06220d4c4e287ab035d0056006835301b6001452b8003092a271400a80170006005400680db0b361af42af8387030d005e4548d150ef60f0c1018c6b010a1e2417888650622379c02f401586a6000c24a838b038204ca002c9c5002e27041108005002a0034002801f03c9005605882f88027034c0c34003800e0f040e0800d000e023424a835306fe3b4c00280db138a005c4e0813307120604001829b027a22ec071804b12be3072002c0150026070400380dd002e2704002827508dd001600b89c1002a036c00388a9036226fc002874706a601ec3734015801a023424a866a8027003424a8013000e0d4c15182048027004c006808d092a0d4c1e0804480272d5c0098bdd01b626fc002835303fa1cc400b8bf1046207fc07a8c2913822bdc26b81a315de31cc0828d031c6a0dcc142801d1b821154011800d092a)) (q (ReplayFast.packedGroup 6 0x140008007008e06d4127808d048a08040fb849700f1000e002800101b6001c0018025011a01140258357036a093c3e58d15009a0c64018802b035a1eb4100824480071f2c3e480db009100064e28003001e036c00088af11021f2c3e4804d018500060028009000e000400581c30072003c05080db002e125c03a83c1011a000c12788af07ea02f401989b701261902005c005000e078c00084eb002231fa000c0050012000400580a100260054677824f063206f42e580d9039e006c048807d0031006e0028009000e06f411d841d02f635f200cc005001e036c00b802f0efa36d46d38003000e319c6b480471852006c5b6866d017230f445786890ad2345438b8a67111218e437286d710ba2fc45f3872318a634e40d585150b66016c565804d16b231cc0278cdd0f220c0c00c8b8100b1002e0028009000e10c400581bd07d636f411d817b0849002e002800703c630b41f487ad18fe00743204001808600840008005000e078c01a803f030a0bb2000c0051ad2009c007801b000604dc020800718ce011c6148c3d16da01ec5ac819518e619b408c84cd03c600840008285020e1f044578b17011a007c0028007001e000c279802100860234127802d0086006c0048003001e004c00a84f311221584058800b000a002412780528017031c01187c101b61dac641800b1b9601841488191123a274a016c641048602f457380d70021007e36a837902460b8c17e830e8003001400d807b16b2000c00787c1115e2c5c0468009000e319c61e801f00762f745f88b2b030a1d9428d851305da000406f4021800a010c0138041008e0024001800718ce30f400d8b6d0cda04640078c29049e125c09b807b16b2065463984cd00aa001461e801b16da19b408c8047185201ec5ac8195000e319c63984cd001e000c09b8d39092e009c6d38041001235a412780db0042001424b80510012001c0f18c57018206f454140219b6a008404c877d002e070c047804d039e176c0168285013d01562d1810700aa02c402980c680ab35a424b800f01b61b5409180550386008400b4055800a0024225800703c6093c03480bd18ae1072029c08f0bb60132028c0050012114400380bd05b2268402a4043801e000c4a488ae804f001404680430006003c09b807b09e60f0c5988005000e093c20082a1080a107c72587ad004d010e0818004806b001400480bd006a184a020c005008e0024001800718ce006c5b6800f185230f445787c1026e01ec2798d3916b206546398041020a0022020c4df0fce00ec5f8851b0a2d00b6002800f0006006c457894909e60f0c03d8b59011a00240038c67187a00ec5f8851b0a26007c5ee803f1656037c23c8e4b0256154405a401f800a001c633801b16da011c6148c3d021e07d2001c005000e1664127823d000a06f40e1857d0b26163c2cc8009001e036c4e2801f000623044e3401f802e125c00f807509e20fd200ec005037a27140df84eb00121b64616817d136e24ca004c005000e01040f1801b13821d940048513138a036c31c805302ae03640ae8b3b002231fc0e180728013001402089c5059a001c016801d007a3b645bc803f03c60c542268009042200a200ec00500820144021802f038600744e282cd1382001c43b8639007e31fc06c805d01390146002801d1a72011c04689c5059a244c5f78c3d1852006c5b681cd1596001c633866d01720d0c639804f138235a400780db00a227141668b3a80a336d43be8021156e005c08584970cd6369c04f8d4300a203347104051800a001c63380471852006c5b6866d017207341a18c73187a2b2c7218ded19ba033c26d867a803b00140288041138a0b344e08047007e037402b801d0c72070c3d68aed01b202ac02ec661024d014600289c5059a011c13187c516f20dd402b844d0386026a020c005001e036c061802f0082045c1278047115e345403388d1111616642c98b1d078601440708001092e02345c2866b0311015e00780db00c5015600780db031a005a01cc00f01b6018a00dc005016e006c01c8497001e031403c40398036125c00780db0042005a00dc005000e011c00d8055049e02345c280ad038602bc05180050036270405b8131160e056411280d28037006c00780db0072070c0314039800a001c18d401d800a0074007824f01b6005c01c806a80ab001405b82750c81014600e800f00fe0544071401f801e036c00e80e7003e005a024c04d0185006e00d804900a20bfc02a8005078202dc007824f1de6025c1a88ae700d201e202ac0050782093c04680b709ca006c02882ff001e025404b837903b201a403c4051800a014412783c1011a02dc07280eb01de022427288bd003601244e2805500ae0174168801080bb0014024800715ce065a02bc00f01b6030c05f8041005e190a02ac005000e0e34573819680a300141e0824f011a02dc04484e50092001c1228ae707463ae2024c005000e0f0404689c5016e093c4db803301ca03b4320401b800a0f0404689c5016e003c127800700361394151866b07463ae404b849d09320124320826d021a1ec41698ae700d201e2024c005016e09e43204039838601a2016c005138a093c065401b800a0f0401e8192801f00140238c29049e30f40038c67011a006c5f7846b001e31cc577805b039a0ec46368b6d016e) (ReplayFast.packedGroup 4 0x50002000c02381b5049e0234697400380061f343e0800500020f044e28007036a12a429d81ed087200f41318273043e00a2001c001000a001c001824f036a271411e800901a205c40068e2d138205b407c851b07a90026000800500060034003824f036a08f4716800f02e22704079816d115e07bc5be85b316b2391c2b183c3017a35a40f1800900020014003824f000605c44e0804701e6146c5b68c6707aa0442004c005000234e46a4868f000e319c0238c29049e000c0b88bef08d603cc5b681ab15de31cc1b9828518b202344e281a9006e00240058001000a34e40038c67008e30a4127800302e22fbc23580f316da06ac5778c73138a137c0a9816e80171b5409184af0015003e0008005000e093c0018171138206d407981ef158d0026002800105f22b842d04003800a000400389910012166406d800f0eca10bc03b80d50dde000c0028001049e365a001c0110002001c001800e8023019449381da801f0014000824f1b2e2702001c4af000200140038009000616644e28991115e22143b280770b66146c0368a99078202ec05e800b800a0004046824f0352051401b808a8013000400280071322036c023808d036a093c12281730ed608044e081f7092e002402280e10b26391c375819c8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00800800000800000800000000400000004a020000820240000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00800800000800000800000000400000004a020000820240000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00800800000800000800000000400000004a020000820240000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 45, 53, 59, 77, 85, 87, 90, 122, 159, 183, 207, 219, 229, 231, 234] 0x4a00800800000800000800000000400000004a020000820240000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
