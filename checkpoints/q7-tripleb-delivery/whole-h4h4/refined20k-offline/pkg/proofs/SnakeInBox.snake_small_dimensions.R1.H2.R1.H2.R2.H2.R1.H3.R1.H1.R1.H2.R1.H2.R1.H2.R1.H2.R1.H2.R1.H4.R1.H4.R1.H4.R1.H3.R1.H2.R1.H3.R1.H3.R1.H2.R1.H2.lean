import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16c6d129c)) (leaf 0x16a2b4528a3)) (.fork (leaf 0x19e1bc2780f) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1822e45a899)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da39452865)) (.fork (leaf 0x19e27c4788b) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1622bc56891)) (.fork (leaf 0xee15c29817) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12789e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62744d88b) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1857032aa)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xe616c2b853) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be3646b8c7)) (.fork (leaf 0xea1cc2a835) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1b432863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1aa2744a815) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1722dc53897)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x14622c41803) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de344678c7)) (.fork (leaf 0x1d61ec35863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c460881)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 53 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 60 7 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1776e75cc)) (leaf 0x1d22c454889)) (.fork (leaf 0xc214427811) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61ec3b873) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619c32863) (leaf 0xce595242))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16625449883) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1762d459893)) (.fork (leaf 0xc21642b849) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a23346284d)) (.fork (leaf 0xe21a432829) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1161f7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2bd)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1aa1742a845) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc39857) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023045f8a1)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b22644b889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1742d855) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13a2444688b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844f89d) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(start h 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1508f0)) (leaf 0x16e2bc53827)) (.fork (leaf 0xa213c26849) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c434851) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d638c5586b)) (.fork (leaf 0x1a224447889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e22c457891)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1151c7)) (.fork (leaf 0x1d21a433865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17627c4d81b) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x18bf102ae)) (leaf 0x1da2f45682d)) (.fork (leaf 0xea1742a853) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be35c63857)) (.fork (leaf 0x1ea1d432855) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219422825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xba56d236))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15226444809) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21b43582d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e6f52a6)) (leaf 0x1762b45588b)) (.fork (leaf 0xae15429813) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3544a855)) (.fork (leaf 0x1e61cc29833) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe619431823) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21642a849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3746689d)) (.fork (leaf 0x2022043f861) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c631c61883)) (.fork (leaf 0xd219c23827) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e2744d893) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742a81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1a233464851)) (.fork (leaf 0xfe1bc35867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x10e1a1) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 58 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16f6d729e)) (leaf 0x15e2a4538a3)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b635469893)) (.fork (leaf 0x1021c43786d) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x17e2f45d83b)) (.fork (leaf 0xbe16c2781f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15e27c4780f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e22c4578a9)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1887092ac)) (leaf 0x17a2c45682d)) (.fork (leaf 0xe615c29813) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1d432855) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1822fc5b89f)) (.fork (leaf 0xea1b434865) (leaf 0x124898))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x16e2cc53837)) (.fork (leaf 0xf616c2984b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x18628c41803) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1be3446788f)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x87)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 54 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 61 6 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17aeee2a4)) (leaf 0x15e2b45588b)) (.fork (leaf 0x1a214427811) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61ec39853) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe61ac32863) (leaf 0x122894))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1a626c49883) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b21642b849) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021fc3783f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3346288d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ba2f44e895) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de2bc5382f)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc33857) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x202304588a1)) (.fork (leaf 0xee1bc34867) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722844c889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1722dc5a899)) (.fork (leaf 0xfa1742d81d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d639471863)) (.fork (leaf 0x19a2b44688b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc35867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12222408809)) (.fork (leaf 0x14227448821) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 57 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 87 [83, 119, 23] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x151872)) (leaf 0x1622a453889)) (.fork (leaf 0x1a21442784d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1762cc5583b)) (.fork (leaf 0x1021842c821) (leaf 0x121812))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a228448889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x16e2d4598a3)) (.fork (leaf 0xb215c2a849) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a232462889)) (.fork (leaf 0xf21a433849) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1422744d895) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2b5)) (leaf 0x17e2c4578ab)) (.fork (leaf 0x1aa1642a845) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ee35c63897)) (.fork (leaf 0xf21dc33857) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x114197) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc21742d855) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023846f8dd)) (.fork (leaf 0x13623445883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 2 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x181efc2a8)) (leaf 0x1d62bc558a3)) (.fork (leaf 0xb615429813) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d439865) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe619c31843) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2744c895) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb4561234))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1c237c6d89f)) (.fork (leaf 0x2022043e841) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xee1642b817) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021e43b859) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1aa334628c3)) (.fork (leaf 0xee1bc33827) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13e2744d81b) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f22e45b899)) (.fork (leaf 0xc217c2d81f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239462865)) (.fork (leaf 0x15e27c4888f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e234466851)) (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 59 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14f86e)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b6354698c3)) (.fork (leaf 0x10116f) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f22e45a899)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ca31452865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1622bc56831)) (.fork (leaf 0x1ae15c29817) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ca354668c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x15687c)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1a616c2b853) (leaf 0xda19426845))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d432835) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca1d432863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e2644b893) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17e2dc59897)) (.fork (leaf 0x1b617c2d84b) (leaf 0x11b806))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14624c41803) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x85)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1528f4)) (leaf 0x15e2b4558a3)) (.fork (leaf 0xe214427811) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x102131) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61dc39853) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0xce19431823) (leaf 0xcf597242))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1a625c49883) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21842c857) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d21a432849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x63e)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1aa15422815) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc33837) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023045e8b1)) (.fork (leaf 0xde1a433863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1722644a889) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742d84d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1d6394718c3)) (.fork (leaf 0x15a2744688b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x14620c11803)) (.fork (leaf 0x1822844e899) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(finish h)⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1736df2a0)) (leaf 0x1131a7)) (.fork (leaf 0xe21442784d) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c428831) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a224446889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e22c457831)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61cc3583b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a232463889)) (.fork (leaf 0xe21a433829) (leaf 0x128820))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x18ff1862e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1aa1742c855) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21dc39867) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x17e2dc5789f)) (.fork (leaf 0xda19422825) (leaf 0x12581a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023c4768b1)) (.fork (leaf 0x16e27c4b817) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x10d1df)) (.fork (leaf 0x1922a444809) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be33c4784f)) (.fork (leaf 0xda1ac3284d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x2102202402803004)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 6 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 63 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1548f8)) (leaf 0x1d62b45588b)) (.fork (leaf 0xb615429843) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21d439865) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1822f45689d)) (.fork (leaf 0xd619c31843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e62ec59893)) (.fork (leaf 0xf21642a849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x2022043e879) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b43582b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023fc778df)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xb215c29817) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23646a859)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19a324628c3)) (.fork (leaf 0xde19c31847) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfa1742681d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1da39471865)) (.fork (leaf 0x15e2444788b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1c234466851)) (.fork (leaf 0xde1ac3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xda1341680d)) (.fork (leaf 0x16629451883) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1706d929e)) (leaf 0x16e2bc548a7)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c437831) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfe17c2b84f) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da3ac5586b)) (.fork (leaf 0x12223c46889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822c457891)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xd219c32849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x15787e)) (leaf 0x1da2b45282d)) (.fork (leaf 0xe616c29813) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1d42a835) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xda1a432825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x114a27)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb956b236))) (.fork (.fork (leaf 0x104139) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15224444809) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1de3446788f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x5b036)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 54 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1538f6)) (leaf 0x1762b4558a3)) (.fork (leaf 0xae15429843) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea35462895)) (.fork (leaf 0x1e61cc31853) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619431823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13a2644a893) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b21e42c857) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043f87d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3746688d)) (.fork (leaf 0x1d61b435863) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2bc4782f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x18e31461883)) (.fork (leaf 0xde1a433827) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1b22e44c889) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21742681d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1a233c66851)) (.fork (leaf 0xe21bc3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e821) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 87 [95, 71, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x176ee65ca)) (leaf 0x1d22a453889)) (.fork (leaf 0xe214427849) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x12e25449883) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xb215c2a819) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x104a07) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b234464889)) (.fork (leaf 0x1d21e434867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2b9)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1aa1d42c855) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21dc2b837) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1422644b889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21742d81d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023846f8d1)) (.fork (leaf 0x15626c45883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21b43282d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4e891) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 56 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(start h 4 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1558fa)) (leaf 0x1d62ec578ab)) (.fork (leaf 0xe615429813) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1cc32855) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa2f45689d)) (.fork (leaf 0xea1b432863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b61742d853) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x20220430841) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023f460881)) (.fork (leaf 0x1be2844f897) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1622bc568a9)) (.fork (leaf 0xbe15c29847) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021e43a869) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b62744d893) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f22e45b839)) (.fork (leaf 0xc217c2b81f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3b472865)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7a0d40e815)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16ced229c)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ae35469893)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfe17c2d857) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea39462865)) (.fork (leaf 0x13e23c4580f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ca354648c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x185703604)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xb615c29813) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21d432855) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1822fc5d8af)) (.fork (leaf 0xea19431825) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13e2644b893) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee2e45b897)) (.fork (leaf 0xbe16c2581b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be36c6789f)) (.fork (leaf 0x18622c41803) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1a233c6388f)) (.fork (leaf 0xd618c2582b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 53 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 60 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x152874)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x1a21842884f) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e61dc39863) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1822f45d8ad)) (.fork (leaf 0xce19431843) (leaf 0xced96242))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13625c49883) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xc21642b819) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da374688cd)) (.fork (leaf 0xf21a432849) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17a2844e895) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2bf)) (leaf 0x1de2c45782f)) (.fork (leaf 0x1aa1742a815) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc33857) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1422644a889) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xba16c2a81d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2444688b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1942682d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4e821) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x172ede2a0)) (leaf 0x34c3985b0a814e28843026)) (.fork (leaf 0xc21442784d) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021c434831) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x17e2ec5989b)) (.fork (leaf 0xfe17c2b81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1622bc48831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19231c62889)) (.fork (leaf 0xe21a433849) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18c7112ae)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1aa15429845) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1ea1d432835) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xea1b432845) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1b616c2581b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x19226444809) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b435865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x73066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 55 5 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x154878)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x1a615c2a853) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1822f45a89d)) (.fork (leaf 0xe61ac33863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a2744a893) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642a819) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ba3344e85d)) (.fork (leaf 0x2022043f841) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61b43584b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xb215c29847) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc33837) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1bc33863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1822e45b839)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2744680d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1c234466891)) (.fork (leaf 0xde1ac3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x13a2340e80d)) (.fork (leaf 0x14e29451883) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x16fed829e)) (leaf 0x16e2a4538a3)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b635469853)) (.fork (leaf 0x1021c437869) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x17a2ec598ab)) (.fork (leaf 0xfe17c2d81f) (leaf 0x120810))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1622bc54831)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a433865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x188f0a2ac)) (leaf 0x1da2c45682d)) (.fork (leaf 0xe616c29843) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1b235c63857)) (.fork (leaf 0xfa1d432835) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1822fc5789f)) (.fork (leaf 0xda1a432845) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1b616c2984b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1be35c6789f)) (.fork (leaf 0x13224444809) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1be3446784f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x4f01e)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 61 7 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x153876)) (leaf 0x1d62bc568ab)) (.fork (leaf 0xb615c2a853) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61ec39833) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619431843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1762dc59893)) (.fork (leaf 0xf21642b819) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3346284d)) (.fork (leaf 0xf61b435863) (leaf 0x129822))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2744681d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de2fc5788f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc33837) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1a433847) (leaf 0x12681c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e638c69873)) (.fork (leaf 0x1b22844c889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21742a81d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e6394718c3)) (.fork (leaf 0x15a2744888d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc3584f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e821) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 87 [95, 71, 119] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x176ee62a2)) (leaf 0x1722a453889)) (.fork (leaf 0xc214427849) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61d439853) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1762cc4d83b)) (.fork (leaf 0x10218428821) (leaf 0x121892))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a22c448889) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x16e2d459893)) (.fork (leaf 0xf21642b855) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x102a03) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b232462889)) (.fork (leaf 0xf21a433829) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422744d81d) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2b7)) (leaf 0x1622bc5388f)) (.fork (leaf 0xea1642a815) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee35c63857)) (.fork (leaf 0xf21dc33837) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3d479873)) (.fork (leaf 0x13225c4a889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc21742d84d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023846f8d9)) (.fork (leaf 0x13623c45883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4e899) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15587a)) (leaf 0x1762bc5588b)) (.fork (leaf 0xe615429843) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe619c31823) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea2f45a835)) (.fork (leaf 0xf61742d853) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2022043c861) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4d897) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021e43b839) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ca334628c3)) (.fork (leaf 0xde19c23827) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1762744d893) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1722dc4c839)) (.fork (leaf 0xc217c2b84f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x19e27c4888f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1a233448851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xde13c1780f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14f8ee)) (leaf 0x16a2b4548a5)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x108a0f) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822c4578a9)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1aa33462845)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17627c4d893) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1568fc)) (leaf 0x17a2b45582d)) (.fork (leaf 0xe615c29843) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d42a835) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1822fc5b8af)) (.fork (leaf 0xca18c22825) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac5786f)) (.fork (leaf 0x16e27c4c897) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17e2dc59837)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1be36c4f85f)) (.fork (leaf 0x18624c41803) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61ac3182b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a6ed2a4)) (leaf 0x1762bc568ab)) (.fork (leaf 0x1a21c42884f) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x104131) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61ec39863) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1c619c32863) (leaf 0x122814))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16626c49883) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e62d459893)) (.fork (leaf 0xf21642b849) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a432829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x13a2544681d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de2bc5388f)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23646b8d5)) (.fork (leaf 0xee1cc2b837) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023045c8b1)) (.fork (leaf 0xd219c31827) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b22644a889) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba16c2681d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1d6394718a3)) (.fork (leaf 0x19a2744688b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c2344678cd)) (.fork (leaf 0x1da1b42682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x18620c21803)) (.fork (leaf 0x1422744c821) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 57 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 87 [83, 71, 119] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x173ee02a0)) (leaf 0x1161a7)) (.fork (leaf 0xa213c26811) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1762cc5589b)) (.fork (leaf 0x1021842c851) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16228448889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xc21642b855) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b232463889)) (.fork (leaf 0x1d21c434867) (leaf 0x1288a0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2b3)) (leaf 0x1622bc558a7)) (.fork (leaf 0xb215422815) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1be35c4b857)) (.fork (leaf 0xf21dc39837) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12589a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x116a2b)) (.fork (leaf 0x11e23445883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de33c4784f)) (.fork (leaf 0xda1ac3282d) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x610a212422843084)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 55 7 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(start h 1 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1816fb2a8)) (leaf 0x1762bc558a3)) (.fork (leaf 0xe616c2a853) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21d439835) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619c31823) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xf21642a819) (leaf 0x11a804))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x2022043e861) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xbe1642b817) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b23544c859)) (.fork (leaf 0x106a0b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1aa324628c3)) (.fork (leaf 0xde19c31827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1722dc54839)) (.fork (leaf 0xc217c2d857) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ca38c62865)) (.fork (leaf 0x19e2444788b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc35867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c62cc51883) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 59 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x150870)) (leaf 0x16e2bc538a3)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e635469893)) (.fork (leaf 0x1021c436869) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17a2ec5583b)) (.fork (leaf 0xbe15c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14224447889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822c457831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xd219c32829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1578fe)) (leaf 0x17a2b44682d)) (.fork (leaf 0xba15429845) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xea1942a835) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xea1a432845) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x10613f) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b616c2981b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x105139) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19224444809) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x6704e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17def42a6)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xe615c2a853) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61cc31833) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe619431843) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16a2644a893) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642b819) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba3546685d)) (.fork (leaf 0x2022043f879) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3746684d)) (.fork (leaf 0xf61b43584b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de2bc4782f)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c23646a859)) (.fork (leaf 0xee19c2b837) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1a631c61883)) (.fork (leaf 0xee1a433827) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba1542681d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x19222424809)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 58 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 87 [71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1776e72a2)) (leaf 0x1722c454889)) (.fork (leaf 0x1a214427849) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61d439863) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619c32863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13625449883) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21642b855) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021f43d875) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da344668c5)) (.fork (leaf 0xe21a432849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x13a26c4681d) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2bb)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1aa1642a815) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1dc39867) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023045f8b1)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722644b889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xba16c2a84d) (leaf 0x11d88a))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023846f8a1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43284d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844f89d) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x184f022aa)) (leaf 0x1d62bc5588b)) (.fork (leaf 0xb615c29843) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc32835) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x17a2b44e83d)) (.fork (leaf 0xda19431845) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23bc758af)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1722dc59897)) (.fork (leaf 0x1b61742d84b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x12622c41803) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be344678c7)) (.fork (leaf 0xf61ac3184b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e470881)) (.fork (leaf 0x1be2844f88f) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822c4578ad)) (.fork (leaf 0xae14c23817) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e43a859) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12781e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762744d88b) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc217c2781f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da39462865)) (.fork (leaf 0x15e27c4788b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 60 6 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10a6598882b083f2d1458b4419867a0c2220bc97913650eee55187830f5d0ed61dd83b5050910562ac8561017a163414544138bea17dc438440d979a2e6c46b440b914a10265c58b70880f0c5411a8304880b08a41844403861230ec18143e987d225aa1f6c49d09320a2a1f4c90107cb23fc1f1c9eb13ca0a421f0c5210c650f7e55a8abd17bd0f7609a813705150f6e5e682a7184e0a8a1ebc439086a0a121eac411082e0a2a1d8d05520c90c361868eca875f0c3476443ad861a3b1a1d5c30d1d890b361668de287530b346f043a7859a377a1d2c2cd1bb90e8e1668dda85a70b4c6ea43a185a6374a1cfc2d31ba10e661698dce87130b4c6e642db85b636da1c3c2db1b690e1616d8db287070b6c6d8438185b636ba1bac00b1b4d0dae18b8d5086cf0c5c6a74365862e35321b1c3171a950d860cd8d2e85d70bac68f435f85d6347217bc2f71a210cae17b8d0e85ab340419582d519e50d761958cee86b32f244c743579792204a1aacbcb016e0d4e287812686a3284c55d8a84869f21ec63b8878869b110c1424339852e1cdc504872a865304ac5e5430d9d7e000476040319796049c018812c85d32bbc578828885c7349c694809c81771d5405d8bcc85b736ac14c8dac85a737246e5818990222f340c48bd2859f36e46108dba836f37940db8de6859b375c1548dd88237365c6ca8c191ad5044e6bf81131b01002e0058d911afe3604165800b05ba0c5c6c8811b1a8235446b1800b062e066c6c8811b1b2635dc6bc8d6b1abe353c19c8d3e8597355460a8d56823736046bf8d37181234e2005c34d02360c5c6a982dd1a8a0c3469a82eb1a4a0b3c16682d305b60b8c165800b20c6418465a400b8016330a165c2cb19a10b8e1718cda85b70b6c67442d385a633e2166c2cd1a110b3e1748d1682370c5c16e819b05d60bdc6b38d691aaa355c6a88d411a8634dc69c8d311a3e344408d82d5059e33c46798ced19c2067466f411b9a0233ec67e811b06510d3618b82dd033635ec6be8d6b0662358c6a88d43067334bc6938c011a510cc66b58d551822355a195c32b19ba0a4c66f432b859e3382194c7c317950c5e6a3829b1a910b760cd830d1a65066e18b832905ba0b541678d031a0a33f46788cf319da33840cd8cde86530bdc689431785d63482186c30d05ee0ba468a430d85d6348a17bcd0b00063432175cd19052e346a174c2cd05ba341a166c2d3059a33da169c2db05a6339a16dc2e305b63362171c2e305d2418482f8cb285d3002c66042e38596333a16ec2cd05aa33d2166c2d3059a3392169c2db05a6335a16dc2db05ba417c82e8cb085bb002c65f42db8596333216ac2cd059e338a166c2d3059a3352169c2d305aa417482d8cae85ab002c65e42d38596332a167c2cd19a60b3c169905920ae32aa169c00b19710b3e1658cc6859b0b34167905b20b232b2167c00b19750b3666482cb978e3312005cbc3196d00260048c6b00150b260048c6900150afe0048c6700150aee0048c6500150ae60048c5f0015001e0048c41001500160028bef000d0aa60028bed000d0a6e0028beb000d000e0028be9000d00060008be700050a660008be500050a5e0008be300050a4e0008be100050a465e48bc517b50a2e5e38bc317b10a265e28bc917ad0a165e18bc717a90a0e0058bbf00110a065d7800a84ff2ea4005427796aa002a137cadf0015099e56c800a84c72664003425b932a001a126c993000d090e4b78002847325a4005422f92ca002a113c821000d089640e80068447206c00342119032001a0ffc7f5000507f63f9800283f31da400341f58ec6001a0f7c75d000d079e3ad800683cb1ca400141d18e4a000a0e7c7230005073638d800683971c6400341c98e2e001a0e3c715000d06f6388800683431c3c003419f8db6000a0cec6d90005066e36b80028333001c36a8004832f001c3698004832b001c36880048327001c36780048323001c3668004831f001c3658004831b000c36480008317000c363800082f7000c362800082cf000c361800082bf000c360800082bb000c35f800082b7002435c800a82b30024359800a827b0024358800a824b1aa4004411f8d46002208cc67d0011045633c8008821b1834004410b8c160022084c6090011041628d80088207146400441018762001207fc3ad000903561d5800481a70e9c00240d1874a0012067c3a3000903361cf800481970d8c00040c986be0002063c35d000103161a980088187068400240c1833e001205fc19d000902f60cd8004814f066400240a3832e0012050c1950009027e0c9800481370644002408b831e0012041c15f000102060ad800080ff0354002407d81a6001203dc0d1000901e6067800480ef0334002407581960012038c0c9000901be063800480db0314002406b81860012034c07d0001019e03b800080cb01c4002406380de0012030c06d0009017e035800480bb01a4002404b80ce0012023c065000900fe031800480630184002402f80be0012016c031000100ae0178000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xa643fc42a185422f32151c2a317990a7e14f8bcc86b7001c1ad42a5854a2f3238fc2c917611c760048bb8825304a45e54127824e2f2a38dc7d317951c6614b872a8def1f5c5e546ab8f9a2f2a2ccc7d51795164e3e88bca870b002435543658b2616645ee42f7979a239c23140e1870a03846cf811b1b2a365c6d087e3179636046c28d6f05ee355407c8d56859735543c98d5681c31bdc1b28d811afe0b2c1b28d7f0dee038417b8d711ab20d8c34182e306be0cac357835d19d62fcc67642cb9ad635bc16582f681c335540708d568e2f08a438ac33706151c4e54e8783150d1c461e483cf05091c3e07a80f105091c365e5834500aa049a384ce17110a3862296c52d05091c0e00486910d5504b60968bca8dbf0a4c38286de8d5f1abc67f436586ca3622257c4af20511be625790268def0d946c542e385c634aa341c6831a751bae5e680b7068a0a7236ecb21164e11e236dc271184609d236cc5fb0bda2f7236bc173018609ca36ac297087219f2369ce6911da39aa368caa3150d1b3e37989b88d9b00c414546cb9126087c14886c9800a0a2a363cea506763a8a362ce771cf239a47358e5d187a3952361cf2f13da3cc2360c8d717991afe1cd85868cbf0f8c32f82908d7b03dc34b830a8d772e145bf8bde8d7311e45ef8b7f16e51ade5a28b128d6b0df432785588d67299c5318bde8d630de42c6855c8c4f2f3405b85f98cde0a722c0c1b506260c1a1bacbcd0ea610321b3c5f9035617321a1c82f106a0a2219dc33b06862f344ad8bca86c30c6418042478492091c1424331836a0c0218bc843108a0a2216ec58117a50b6e2fe862685a70a4c36f42cf907e20e414442cd8b1611320cdca09140a0a22098cbcb0652301c09841138936125c5ee41119512327c542400b859e1ac416682d305d6371c16d836706c2002c0cd82dd062e369c6ca8da91aaa0cc40888d571b2e1e6469441119a5e350c0898d571aaa365c6ca8d371a7204443dd8bca8227354469f8d4f1aca35dc0898d8c86c30d846af8375023635ca1b3c37502360d9c6bb8d8f001636a2358c1b71be10b3e7018e010d620b3c6f946b185d6370c1d083a9070f06dc6f742eb870e1ac41b28d8f05d60d9c6bc46b19b4a0d946c48d7f1b02368c6cb8c1b1b290d961758d751ae60cc417bc2d51ab50bae16a83611ac10b561b286b10d660bac17b86af05a91ace1718d2c8d631a0c69e46af99f61c2c67e46ad9d62001c75946a99dd6001477646a78d4e2f2c7d685151f551a9e7d58ad11f591a967fd8b331ff91a8e82282c9208d0dae8268009209d0d9e1b08d6506d61a0c16e8d4086c30d9c35182e306c11a8e3418d3e8d3f3b7c5e9839d1db90a7614e8bcc8d3b10ec542469b8a3e1052341cd37017234e2340cd951b2e1fa43f382908cff3ca479e8f3f1e5e3cc47918c551e3119f604880848cf72dd45bb8a1b08ed19e63788677954626ca33ac52b06e6158a339cb89113a2dd2330c39307920da232fc97f13750dc600083bd06e20da232ec7730dca1b7a32dca0f0e6a1caa32bc81715ae26420fccbcd17961d1c3e781f911b9073643a8211039a0a4232ac6391202114231dc22117b90846438821110e918e6481890507c518de5e5895510e211f44068747052117fe5e6866f0bfe2f342fb8635815e0a2a2ffcbcd02fe17fa318c21f03a918b65b78ca116e90d3621f834c854f0a9c5e6462b962a323c58e462997961e3c4a887cc819f1224067848e8c4f0e6c2be4623836a176c0ec461d95ca2b9c144461b97961f440f786178fba0a4230acc0304e5184e156816f04e918460c2829c8c1f08b4042460d8bae14ac2ac460b8a46156c304c58d0b1e0a2a303c0e301ce0a122e8c5d10bb22f72302c9f113f60a420f7cbcb0fa207bc3e646038c7a14a431945ff855a0a922fbc29d0546027c2f7c2af051517ae0b8844c8bcf163c0b8855c8bcb163c0b8855e8bbf0cf40d384028b872f4c1c8858d0b7f161c61285808b5f2adc5608bde8b571fac3f68bde8b431cd43d7443b943a10ea2ceca1b150d165e3bb8a908aeb1df450e8a868a9b17cc2a6456787c626d22aace1d1c65154673482b31cd5153e5618a908a9b0e6c207454998ea1f5a097c12f179507f60fe8bcc88f32e5423c453d8e5a112a26dcaa309b5149e5e5833d02610aee80782bb2021118655184608a37079c0fa87d88a3330e418045179efe127c7c0451182622f2a095c95512b20ca205dcbcb180a04aa05cc0b901762f2a286cf531ecd141e4158b45162d13fe7da82b91f6d13d65a28b1e89ab40bc26a44ed97960cf409544e591c22f3226dc783151112ae255903889ab12ac81b44cf860630dc17f44c9939a26d2261c7710e5512fe2368c4708dd12f65a28b16897721fc4418bde89733f8c2c88fe4895f408c3289024895b278c63b89e0895740cc15f903488fb11f45e544a995461ddc5638a88894f2a8c23044a58d322a8c230448593462772241c8b511660a22239ca1908e511f63e68c830f9d11e65cc8bde88ef22c4457828883ff1df43d741fd83fe07f4470447590562c7a239ca170511118e5e688e1192a2362230c77708b72b0c5444455846a0c02228c9e713d22f7a227cb93172e2f7a226c55d188e157a1ddc92d0775112e50e88b10efa1caa223c583189a1612222ca1315762a3a21dca1b0511) (ReplayFast.packedGroup 6 0x2f7247fc8e9052123f619f8bdc91f30cdc5e548f59c8e3972479c8ef193a23d2377c6ef11e523d637e8b4513bd23ce59888f1936a325c4db48ef8dfa2d144ee48e18e6e1c6239ec73d147d237e5e58acb17961d4c38386aa838f1bb44da81c7039631e43da48dd8e661c6246dc2ff18560c12052c0a5025d1b8e37182d291b32f3440688e70ea9235e3788b39136523563a7871891a321041b04827925a209a375cbcd0cde061c37548cb979603dc19b8126838f072c0e387b091930a2444a82d2918f198c3388b6e918b15f4244818908c702e42314827904e247a42fc63d10bd22fe0ec8c1f03bd22f61bd849908e11f663a387db0fb122a637382d2912b20ec41b8288912306c4142488f817202dc355488d8a0a037c26b4883866a0c2a43fc9d913ba096c0e6487b8dd20b4a3b5c5250a460a12072c44301ca1daa437c83d168a2c4a434cbcd055e02bc150486592f61a82328c6510c7a2dca431cb8916e1187e30f885e8083082c020875690c3190442fc65116e114b6295852c906320c440f8095097d216e0ba85e306fa1ad4630855686df0dbc1b44859806e03a40d4872290a70e5c1b4485182e20772427c17501320c8425f883103b921364a78bcc906b0dcc1b44831840e082c1f6418183021472417c53b0a720a12416c5e302ea208e0ea8c2903ad20860ef881f840e082c145481d813211a240dc0f70a0a135a40cc83316622c522dfc5bf17a51dae05a808d0ed5205e190816903ad20565c38ae316e1204e3c3871890230f441e9828490172bac576828890032bac3ffc98b0d411fee7c585168ff32f4c2c586590b0d1fde5e9866f030a15f23facbd3051618240bc85828fe73d6c7ba47f19eb63dba3f7cf351e951fb67848f1e87333c24792435f86be0e623f5ce6f1d051b2e7378e888d5f0e8c72c46a39c86396234fce431cbd0e261c48e3281c7038c70746839bee383a32bc0e31c1114f66fb8e088a2b0ed43518e70876b0e8c34f8e5a87470e8c3418e4487470e2432b8e34871306dc1d18e1e836f038c1c48e0a81c70e040db8df88067003c006829300ae0ed40194085852e038c047823f0109130e44582170d9512be50c8733052e229c3a784c287d30a5c3a2853c85ab0b54357432b85aa361419585151b390e0616a838107d2361a15dc2bb095d1a9e35384ae8fbb3f847f547d79fbe3faa3eacfc71fa51f4e7e38fd08fa33e741d647cf9efa3e423e6cf7b1f211f1e7be8f8e8f8b3dec7c747c39ea63da23e0cf2b1e811efe7968f408f773cb47a147ad874e3c52186ce8f06191eae748830c8f4f399c73d47a39cca39ea3cece671cf91e6671d8e4e8df338f4728400b801638aa363c00b1c511abe6c2838085ab1abc16a8d5c8d5f35646b8436ba07a0daa1d4d03b06d50e8681e9040870f40ec82040e181c2384a1aec0e11c21002e070800b1c290bae1ae8dfa81c31abc1c383a9074203841758dc48d5f0d746ff46ad86ba37f21b5d03f06d512ae81884aa895f407c25746a9a0361be215dcff905751a9e7fb82ba875f3fd41d746a59fe60eba1d6cfa907590eae7d383aa89ff3e9427f86a71f5d13fe27f8fb8874f3b6c1d343a59db20e921cfced7073d0e667698398861b3a8418643839d3e0e0a1b1ce9d06c50d7e74c835e8d47395c34fce410d0738c432bce1b0747381c1c4c1b71be90e066cd832a836f14540db83a3071236f46cc8380836f06dc6f445159b060fa66ac8d6c85c733b417143b199d60b8a1b5c3b106d61a8c825436b86d6414a1d8c3b107d21a8c82443e986d6414215dc2bb201a1a9480142bb8576405a1d7c3af20161a9480043af857640521d6c3ad0d4e3eca1d6c4ff1f790eae1d586a71f610eae27f8fba874f0e9c1d5869f1dd10eae3548ef6874f3be478143a5874a0e9c34f8ee6874f1aa477a43a59df23c021cfc39f074a1a7c77243a58d523bca1cfcef91dfd0e661cc839f0d3e3b8a1cfc6a91de10e6677c8efc861b0c341cc86c71d5d0e663568ebc87070ebc1c186c71d590e0e3568eba86c70eb41b186c71d550d8e3568eb886bf0eac1af86c71d510d7e3568eb686bb0d741d380e11b820e7a1aec1b71bd90cae19583a507320e0c6df432b836e37aa171c3630d060b8c1af832b06ba1aba1accad10a2a2f2a1abc189073a0d5c32b8358800f001c1f445f78bee2f32307c2970162183a3b8c31302ea09ca398c1b506c11cae14b87310e551dbe14b808d01091db65e986630d7d1986000866082c30a64292816b02c1196e14b80d90162021230ac2970cb5184e156816f0c2a184a32ec2930cb918c602086308ed70a5c30745eb8b1e17aa3b4c2990376060c0b0400980122ee22d0c77b0b411d9e14b84c288970a5c2254765862a10123b1cb8915d62dc23b0cd970fc636523afc48f189a124233ec0ef052e02cc21882330cf91d762498c0709191d6e5438c87151d1d661808c2d0609068e154858f02fa081c0b881a28eaf076460e81da817702ec09740d78536035a2bec57d17a51d5646f8bcc8e83236c5e6473b91ba2f32396c8d917991ca6003896a8d4300044b942bf857e2eaa164c2c90d410da600083688a3b0a640b042b985721472393c2a910451c9614b80848e470a4c01943b3800a0eca2bfc57f17a5161e2c38bd28b0b16145e945838b062f4a039c2a90345000e00180728e43))) (q (q (ReplayFast.packedGroup 6 0x2e4e5518a86843b086410e811297232cc458f4b8f805e04c25c6c33b129a2f3405b829c87771bc41dd4b8380c2012c0ed4b6d82e2163c2b14b69812e11b25b3c32900da049a5b2cb5f0062033c14540bb979604b405d80ab00a21822279c4f3062a043c04c4b618f1223525afcbcb026a02b40964b5b8d3203ac4d24b59885603ac2808a0496ab385c70c8217043e0a2a5a9c50f16a302dc24446178fb6185a5a7c1d7014607625a6cbcb0b2631fc2cc4b4995462a225a3c26d014e09c25a0c18905b92cee3838592966f04e409d8bdc82cb05940bc851c86df10b41cb836e966b04041454b198baa1ad2525cfd70fae0ec42558fdb1fd21a9435484d514952c3e03d807504d5294e0ba8a4f807609860d981d684bb098412e855888cf0264233864f18ae11a2526c2a905211f461bf86a08d5b29343e844ff949a13fa28aca4f0d590d7e48c835e873f24641cf42e3949e0b8c28a8e88874b24641d247ad92321eb21aeca4f06b90bae52782ea81c70b8c52780e281c3293c07046af949e0b8c35743b5949e0b8c1da465785c6293c32b479985c6293c28a8e828713293c1718388836f293c17181b68703293c17183808237293c171811a8747293c17183a31cbd1be600587988d4f002c37c43b187621a9a15dc3b105750ebe1d883ae8d4b0ec435247d594a61f523e9ca530fa50eae52683aa875b29347cf83ac960f294c7e14ab194a63f12335cab10e3d0d2633585f10a160d24347838495ff1dec3bf82e895fb061428e4aed866e1d92574c5b516662c5a570c789143a2a1256fc285069a0e5c2444add92522aaa56dc28b0c120dec2ad4ad983ae01740ee41bb837606fc1424ad78b6a2ccc58b4ad5860e305c1844ad38ee620fc4544ad1838607141424acf90821ada564c5511ced2b1e5e5850f025a0ca4059805705092abe18c81b503ad2aae4a8883d123d0e761ce8bd295532834507828895432f2c06f812c905b010c190882c953f10ac1f684be953739a41638e6a877b0ef41e1828488cf02643278466952722b4540cb9b16dd29f618a875894f3138c25f4a779b2e1f8c6ca432b9eae145c1954a75979a19bc0c3829e94e7070419a830694e30cdc06e830494df2a743c08a8694db2b8c5bb4a6b863206d41844a6795762a42532ca99150d298e0ba8a62932f193c4cb4a638086178c0f04a6189561aa426a8a4a8e5b1cb464886c092072cc44814a5f8d2e18b252cc50108561222363cb291639002e52786c70016083c702400b86ba002a529cfbf15e63f02527cdb902ee36ea1d8cb45200d0b8e17186f3076129367d18ab31f41292e821836a94931e243a68718948f037419e891c948b03740d989f6948706d4520c5f30b9928f63c686ff10f528ee3848df294732f4c1cd8a378be615f251ac0370bae28ce0ba81d6945f2034445887883cb06cc4f941d183ca0744355404d809a00d439142db85b62f4a300c6010bea2c5a516c4eb09e22f72428c20710a128ae27b84d6945325d445e828a944f0d6455f8492944b1e3437f82d2944718042fa8b1c94430e4424c875c941701545e58ac2940b138c26b4a038736140424949fb979627e63c4878d051107a64f9803703d222fa4fbc05713e527d650989f093e700dc39149f197362dca4f7cb9b0ce2124a4f4cc790f611f863a688dc8e8f1f7c3f08bde8df72f2c3ed87470ded186e5e582910df6186a4f1cb450e0e0b3c43f49e197961f6c3a3871a93b717d42e6496b965225aa4ebc9b913761bcc59981d68ecf1d343b349cf966211d24e6cb1116dd27160e089c3867a133a4e0cb33136926f6499893b08a126c61b98394935f2d1438389d884c726d413189b290131bcc0d987228ffb0a2416788090ff90e561ca8368935b00ec39149ab97961d4c23e49a98c12111a043c0a9010d269618c81b50605268e060828a934321f4406834e922b0f8c48a498187c60a444c089ba933b06241a74913922626ea332c6650c65266e05880848b9f173c5ee499990fa0a424cbc09912c526567ec8fe693272f4c0be858f088d264673488f71cd5263e32482c886573d7c16acf731f0d046e16a811b065526361e183bd124d26267868f22930f069c4b9498388a223c24bbcb1116e125d604a849d097d083e70b820f1c3125ce145881f007a22fa479c9eb11e525c614982848ffb0ba43fe496f97a60b74625858492db0ba45b8496b9666256a4b4c6710cc62dca4b3ce3f1c8d0bde17b8bcc92cb00dc45f496382ea09b24b0c63f0c651bbe4f586ee92bf07b445f494595de251247dce6911f639aa4adc1750abd088e39d82230d8125665988b1492a70e5c2be42f7901a0bda4a2c9790d4125061978341120124fe5e986590b160b7215acbd3053e16142c586090b120ad45ee4939879a0f1c142492f847a08fc142492b865e0c0a493c23104660a12491c9dd193a277a490c6fb13b9247618c81a70605141e59885069237385c4458e1892333b341bf8ece9203162c48048e5863a0c445ee41cd91ca07322dfc5bf17a52456148865f12fe244e63889b8921f0d6428289dd121b1c1c5e5490b8e420a222dfc3970b7d23ae4758bca8ffb0a243fe872091d70cf409341cd91d62f7a0decf771f15021e04387248327064c0c781bd0399241e02c88588217042c5ee490587c60a444c489e292070d0c58a49018b12) (ReplayFast.packedGroup 6 0x1bfc4854ce18e0e25441084cdf8aa239ca46fc8df12aa2f2a151c093021d0a765e683370546027c14e480b97a6202c2f98a378142161a366c6cd0a791d3e3a786aa904b0cdc14e480b946e2f4a401c15f02f62094401880f1015337603d82a299b702ac2fb4baf97a6061c5d74cd985620aac5ee42ad95321d6a150cbcd055a05fc1504cd796462cfc58f48a5914a229c14446059e5e1814798487d900e239c43e872699ab1e041744cd396662c52668c8f911b5333e2198b6e999b194c31e8b74999702dc2828488993f2b8c64f47d59d2a0c9474940e18faa03846198e0c81c303847124c339c2e38646198e0499933d1c7a2843292171dfc454480b9016242a38bc31301ee06d438b46198ca618645ba422b845614dc57e4cc7986a09aa662c0450642077a661c9b718de26ea426c33b0616133c114884c983b135c27484dd17b90e2e1c5836881b706e406d478b8f0e1e2c144420d841a08245ee40798e6a1c62035c28b0bde025c60e807900d6035a646cb1d191a2c4a660c69903820c2a65fcbcb0a0a00c216dcbd305b617f41cd8c610afd32f66f986831c42388c1078e050a792ef607583190a331464181419b83362ef265dc313124e0c024bcc97903361a8265cc79308762a1265bc2cf10e1220e1148882996b0cec19a873a99671dd448f4cb1968a11d2657c3150c0e0c0262cc43306b231645f246f7979625243ef86f6995b0c540758300995725ec46b4ca18a6a14dc4fd49ab97962b2c4d54c0384e6300c13a4c9f940e1e9a64ec0f71389326e3298ab088df11bc6018470992f0d6455f83ed0ebd32467f7851f17a530f61808c13060d1e9e5c38ab08f3b1e9c3ce8e691cd6398472a8c3d1ca5323e5c982fe991710cc2158a848f632a645038a9083eb1ec40fa87ae990f09045384c4d8022005c1a683930a021222558cb71192a2dda48cc7870f160ba23e9c16d0ed11b365e58d7f0596046a15ac2b5179913fe5e5834d0a0a033c366405d8aba07740eb805d0c110eb61d684fe873f0eb43e9436386c60e7a1aec35d1c491f560708e2689ff2ac43ea43a789fe3e0c7cb43a5874a24641d38f1697a30e947894b07874a3c4227fc4ff160d0eae7cd83aa93f703ec626477981f21de45e5479381f21e4c5e5479181f21e445e540ed975603b4181833d13f52f0657787d096c31c44142852d17a12b763ba8adc94c71a6418a80eb0382220a51ec9fd0e6e2d824d8c3c7086a26c240ec64f103900265a18008905320a451e49f78642298a06dc0db13ed243e280890e91a320f44684a1786fe2bec0ba86530ab1200650b8800877f148c1cb8834835301540d4436f877e14d41b7465d8dfe197250aca1516c10a9650d82a48cc31ba45e0452b8a5610b41b9866083cb039c0f243718a4610fc1cb83708d0714543414c858e6a1d442254a8b953a1ddc5454c838856280a1edc3db179931fe19d83370e5b1cb45e64c7d979604bc609812898f72cc41314c798aea0ba263bcb8b16e531d629a8537050931ce44a891e98e31bb44dc4c6d82ea09aa635c78318d32534456882698cf3e641d5440b95e2102a632c70710e1317e02c872298bb0ba45b74c5b8bba16242b04c5596621bc44d94c5394022e2c628c89d13e1313e3b589b10509313607e8284989703ac0874805900a1c82569c6ff15a5312637f88a8988726bc4c589e287b70cdc1ed46658676236a298c2410cc914be29785310509149e5e580550a4d310628484d6987f03ec3924c3781de03cc1424bf7979604b45fb812e985b187431546ad8d5a1f4a0d4c0db035227ca5fcc1b7071215541078e0484e32f2c0968bf90a2101ae035806f04e130ae7c38c25960e3e5427f4c219796016c276407980f201fc1384c1d80ea01ec13845f7804200645e683370bed26663d98c6d0f69220644089989837253c48f4c199b2e36540a18a77179530565618a849823274c78c44279e5e315479844238846109c5ee4c0f9586303638389dc98132f2c56186aa980f2b0c602ca9d152130065998b1c97eb077c5fa81dc8e831cec644874097ff2f4c2c7817f12dd1e163c28d57023636046bf8a7701ba35ac1c04bfd97960cdc0964bd78efa1ccc44d8bd697f706bc0d9828497e70b3c5894151920205440aa860880ef09b403b827297df2f3472986d31cba39ca5f6c0fb10212fae5b3881e97d32b0c5e54b938f0a2e4a1a8c351190a11125f3c03d041607825f2ca8f190a2a124aec2e90d4100264ae80088bdf0ab42f746418c8218ca5f1c57d01a216125f0c0eb14f92f6e43e880d10f12f665088a1505112f5e50a87510e311a6e0e2800d078a00e45e443658c9e0dec34d4139827204ec1b283dc8b9f174c2e746c59cf21b147298e5c8ccf16741444603885e199c3014bd594262afc5424bd1872610b441a4bcf81e61c8a532ca0714c92f2614286070e452f1e38288290dcb1b941694bc586b22b0c0184bc3932223ec1484bc190521b7a5dfca07177b2a74543465d90521972308cbcd0cde18425ddc0ef177302cc3924bb781b2036c1424bb595623f325d9c37705152ec6621846c975f2f4c2fa857c975b2f4c2fa858497571e5c3ca828897530dec5d14ba7873a1d725d2c48f189212325d1c47117fe11aa575c37b051521960b6826c854b2bac43242a1979a0a9460282a097430c841364b9f8f06)) (q (ReplayFast.packedGroup 6 0x3d3a6cccd4f1c71364e6a78e369b2333247a84c3f8152022461f48698aba21a402e4d8f82ea16dc2d48d8f0ab2193a6c7cb4b15c62ca441e8b1e9b1b194c31f8b7090d315b44344d8b863e08240ee4d89907a2ca457184f48e372ab437987ae8cab05d431f85628a93152438d445187c6248a1f2c65507ca1142391c0490e4523fe47388fe806700ec0194d8782d614726c2c1750c7e15626c1cacb135d04663c1891e82171574085855902321572530cd55057629826becaf313b62f4a6bdc5511ca535e673a8e3f0d4535de2178cce9aeb281c40a4baf8cde2eba6b9c70703de21fa6b8cac3151135be3838b4510e91b2e36583629ad3010c6b44d6d86b22afc2454d6982d6359e2f181d69acb05b46734d6396522b8c58a4d6196e632a46674d5f872e12326aecbcb15862cea080c10101860a2a6adc0c1017a077a6acc1ef1a09058e0bc81630a3931de5038c769aaf05d467344279e32109a6aacbd3205619c481646a79a9e38e435346c59cc61b126a9cbcb0c122d9c27c850b1201225644a8951123d1ede3d98c6f0f6d354616382c3051506060b581809a9f38b411b8e2e95932f3472a8e6115913536382892298471584611855c9a971c3c5e54d498d2e2dda6a3cbb51fb522460dc889084eb184c13a4d458fd60d7a042c0b5086202126a1c337186e236a6a0c781178d09d62f7828b012e09d2605c4911816124a69bc0f916aa30645fc4bd9866e03dc46d46a189de34da1c0c28917b21a820dbc0f9179635fc53b81b6854f17bc15342cb870203e66aa8d57059603e45e54cdf9c92397466f4825816e209269fcb071e4d284650886a092b7175c4ad43818702046c53b8d809a7b193c2eb817519de14b42af4d3b93f6140467e4d39862608d41984d3786fa119a63cca6f18f1098601b82609a6b00f401f81d49a6319bc4b48477179934b605c80b708962f32686c70517d13236145837b08292d463378b5097d31e0445448bb95d60fb445d828a96a70e6c3378b52800f001c6868793109e287421d82cf0e0a22a25bfc49d015a1d7a45dc609076518c6318828a90c302dc62b484f8f262a8c5c98a9101ee2fa23dcc3631ce63a1a140c007168a18ac6468b1317e6210441f8d3105022f4c5e68477143a1ee43a68bcb01ee2e4a3dcc79311ba231c0ba88610f710a060038bf30efa2d14589883f000e34c45e6847717e628744208c8d10de18ac5e988c710c20a040ba87b88fc310b414247b986262ccc56c81dd0fc20c4c1ac8ac317961ee405c8719013a09ac05f8d29154633ca3dccac317960d643dc8aa319e51f865518a908f730c4c599875f1a5202fc135845716523182140ca1d0626231c59987e10e6623745e580b902ea2b640eb81dd05020c4c11a842f1a66100c61e8a8506820cbc34283590ebe34a410a811285032dc45b7840905022dfc45d8b891732233c4698c6106fe2a8c3798d2d15222a1c67987b90f5e2724228823909c6213c4394d33846a1a5c61e4d31800e2fcc50e8d3117962b0c68a4d31800e2fcc50e8d310f2603dc5518a869a6321bc19b8b45162621042024c5798ae1222003c00714362f94577862b168a32345678bd31a622ca4599837f18c134c60c58167143625744df8b2916662a8c6964d2f8bd634a262bcc570915101618984049a5b0c4c0ba8c6106fa275a695c07b0515345e68b8b6e984b0fb4145839109150cae1958c249a530fb4510848f015a0a2a693c3371a4308a456a4d1d80c631f2649c1710b1e155a4dec16b0ab1001e5e980070d2e148467447e5901a222c439400795de18ac0c58acf168a323468e8aa317a62ca45e58b33143600040b3800706fe2bbc3158b33165231845e9400792ba0e744c5850508561f942158bcb0a0a0e743158b29165a03dc5a28c8d1666324c5d3848900e2332c24b80b3179a2ac444e8b7f16de2e6469082850626001c1f6817515b11f96189864f02ea318456c81dd06f626f405f83ed0fca0a2a4dec27304d608dc22b88c7174d1f960378490800f0aa40b88b4f03ba00ec10b89d707c626f422889470fca001a690cbcb001e05ac2928d0f1a42113456c831b12820ca401f802f03b51f560c2816086c71f541b1435f8faa0d7a1c1c7d507051eae3ea87aa861b1f541864d259796141421580b70ebe348e01883ec98c3193c0ba855718c21562690cd0f050a05ac5c14d1f92722f22689cb9b113a2dba649c8c71926344a68eca1b1586345268dc76b12d5346626384cd0911345e6498b768e8f2dec3a34c078eee301a68ac77715462a42689c6710cc62dda688c611047a2f32687c28502d6343a526ca4d0515343e3b58609089934360bd8af117e5342e5a282cf163d342604d808b03b9341e19a82fe91bf03dc3bc88de81432f4c1cd876d014215f2682cac310fd340e551857519aa2a1a5fec0b717f92fce5a28bf280e3124c03884889a03198c3388b7499ff0d34142881110a533f626f842b09ad33ee02c880899f30c4c4414cf788760a645b04cf5955a1bc43d74cf3885610cc5434409940e1022678cbcb00b623aa677c1750626249c048826c95cf1dd4494891e900b06340bd8707196d11265738804847708ec22480b30edd33b60b9858f0abd259e73b86c50da6259a675cbcb00b604c2674c63f0cc6110411a863299cf193c1364ce596662bd4579855899c7) (ReplayFast.packedGroup 6 0x377464f8bd31bb6047c5a58de5182e1a2c26384d110a602245e98853193e05d4189857b16962ccc58b8b1d15de20fc16784770b6d15ee69b8de1156221045fd8af115de0a5c4fc8c4905d102265e5808902ea2f4c0d980351bc6156c3274089994e15ec42081af05ca2fec5748bbb016637242f3808909fd37966ee817517a6376c6f28b4b1666340c58e4de59a6e340c5584a4b976a292a698c5691a62194c2ad457b82ea0c4c5e98b4b021237841848b33065e2c5c58e883f05d20a5c14281c90af215ec24981129bc715ac2b4858f166937860ba855d15b237242f3856b1669377e2f18a4e9bbb2f4c6ed8b4b0d7a1a5c68146bd8d8e1af458e4ddb96962bcc2908c9f163a05d45998dca9baf06cc0d7834d1bae2fea6ecce8b0705373e3ea89fa994f08c4493834d10a515960ba8b711b1a369c2b2855697eb2b8c140456d9c42364a085cb17194e2c4a062c5e302ea15742b6856b0ab2192c2f38a5306e2249c6e4831315aa2b645fa8dcf024a2cd406284f70215375e1de88529bab372c6d34dd39ad637cc2aa80f912361a026e8c1af0fa9373e1b8834d1b9b249c0e44dcb95e6159455886530aad37262b9856918451e9e57187a69b8f14846c24dc58986386244dc7371135370e79c8d9a9b832e2c4538b708e8b1e4c532472b8e8a1caa6dfc06f00fe2e926deca990eb536ee02280431365066e3be819a9137226c5244aed81ba2bb2208c411076536e6059848888272ab420945a58b4a3f925dcc70f177136de2aa8e489b6b2c4c672cce5162d36ce3638b1d166615626d8c95118c936be11487709b5b15543514dab885618d61f68634821b3ce46cd8f5e8213042408681dc9b530c4c0d38bf4978714740028bc29af339246bc4a538626294a6d2c03b03ad35e67298bef1cba35e231ac493091e0e3431a4d8f9d0e0d8a6bac5551c92397259ac49300e22cd214ec0b70539298663387d7176a3f6c7f486a514c105360a68bdc8e1b02dc386405f8416017c3ab43938c962f72158c2290c8a0ac43b8436987260da26a8c0a9092134ce5998b1c8d7b2ccc6c245a7862608d435e45a58b4a169c145422f845e1eca4e1c0f71385104e1f1841299ff1bb44da4cb7862634ca5edcf611ee6145c7c34bcf8f1e2b0c4b04b7d815a2fda3c5c78b05121c04169463990662e421f2c63907c91b8e37a86e292c32a64548474f979625843838acb0e9d2bf627482c894e71fb43f749e181d603743c98c151795260e055828a894702b40a084a301ad20964128bcc92db2df45b94721901e1c8249ec94d123d23be59b81308cab381432a4893846e22b418983008327064c47744499072203c22446bd867a1af232ac6570ca91ffe4be87fe91170ebc530484981fa249a3b3c22914e5197e5948b1e8cab155451d80f88c37278430d45bd8b5e2a422dbc7350ecd08ae4458893052105a60b4822a8a3b39a46a88e6a839305a428e41a18342072443a41438b6e16a42de85b91b1e19546d38143153a281c32f8143140e2a743bc8a868cbf197c63c8b708cbf08dc1898300828716a42db8da70caa32dc11b8a0702861cd4119823115fa0a4c1748b70882723c4376865e828736945e58cb7046e19542d485b71b4e104c2dc8a070b7a363c5e783250a322f342828303067a0cec4bb8b4b02ea08cc1188afd052621242db86550b72104c2de8d8f179e0c9428c8bcd196e08cc2d48da70b7636945e58a07046e08c457e829302ea33fc2828b73172a2e6438581e51012050c598893d126a260a424c8751092075c51a80250287281c2db85a90b7a2f4c5568bcb1aea25b4621805d0e4602e40a1812e979f363c32a85a90b6e369c2098cb71b4a16ec2dc8bcb140e08dc5b989770b7a2d2c11984cf045208c464e833b179a2bf41498bdb0526281c3858bcf03ca25b438d4bdb90e2234c6214a2f945e2f6c0ee496d8efa25b267fc23712ee16dc2d485bb0b7a16e45a58233099e08c464e833b15fa26b467f870b10e9369e0ba8d369b4b32dc32a85b70b5205d41198229046234dc5e68a0715fa3694149873505d22ac26d2c655196e08dc2d485b702ea34dc1148bcd046208cc57e876705260ba45584cff862605d4529803b110a078265bc4131b1e16f42dc83130601310e225896c92c31c1c56581ef1885104e07e80fb0b6e104c1188afc882716a42db81751a6e363c07b8bcb01fa03ec32a85bd0b722d2c2c0833b17a617d43838413141e283465b818912c12bf667f8bd2882703dc5e587070b6e16f46d2816115fa06245e6841316222ac26d2c0fd01f616dc67f496182c233fa391c9990f6a1bcc0eb46559b1e16e469c8655153a281c3bc8a868cab2f4c11a8654806b00d43914655888216dc2d485b90caa15a44b04da3907e34326d0c7810dce1eba6cfc7011151367644d87669aab0cb4181492b861e24aa354c7051151135635484d49a9f05ac4fd4a8d8eee2afc5464a8b93fa2afc5454d378ca62e1c2ac4cc98cde2f4a5fccd4f1a6d03e66a780f917f1292e6aa8a4a8fdf33243f742e381f2353c17147c399921f0a286ccc90a19038e07c80e28d5f03e46a786ae876b03e46a783b48caf03e432b479981f2353c3cc438981f2353c1c4411b81f2046a2aacd4f0aa90e8e6a780f907451be66a786f88017353c0058e3b1ca112ae6aa84aa89ab355426a4d9b9992)))) (q (q (ReplayFast.packedGroup 6 0x17dc1714c138e0e07ba5f7c70512152f6e109828a8a9f1e3c2a743ab9f0e0eaa434c0dd10d12ef619a8d2095cb2f6c1d54a69979625445618d589323037c620473d836a2ef232dcbd11e4d0916122865a8dfb2f3440688e713211b1e534873c89cb0f8c48286fd12450bbe0a186c68393320427241b1836207220a4ce53179a38fc7028df31ad60b2c29e814882d306c40b4414985de1a8c0a44307836a34e4609830681b32f2c06c8de887530c4c5724387870e0ea2572cc370e2906860d082909323139464088d891132fbc6c74887910e22245ef41499a8a264454d8dc51b2e36543408149000a14723ffcae50ffd21a618c81a710d137c608d853c9bdf3c9c6f6cf3d1b311b1e5a58ae30d8d26ae5e5870712aa26aa2d3c1a70b4d37ae78283988d7b16e435e4de9816604ba477ce3f1c8e1a7c4774945931625126f3cf791f15086e70b821b1c310e661cc8dc30d850d7e71f83b51a8a35ec1af4dc59be635141af88fb1b3f371470b46bd97a61a5c5a585211a061af26c8cbfb080533be70b822b1c3125e600a800d19dd25760c689789007059c0c5895c833705740cd47738ee6367a3e9c18d115e200a3d5c52504621f4a34dc011001e1a6a1d2c7ab07490c3618683a48f5b1eac3d644ab861a1eb21d0c4ab07410e1e25583868f8736443e14de59b223d926cccd911ec50d761ae8d9881c303846cc43839d1a0e0a6c9ce231b2519c63388bd29a770edc69d47fd914a1ff24ffca07180d1ffe4ff87fe975f2ebc5e947978a421e5a671c83b19c51c5e34c87169bc71274337842b0a0202bc1cd849486cb008400e83649b3b147c0d585d713b5298e1148a628c3f2bcc30f489b9412226a224c899089135e63998d9c8477036411d49b18a4626c2223c44717a525165068944877f10b41df436386c635e2080c07f020100ce0d9803299f30c5c58b4aa197962cdc550460f8122183a3ccc1a719f10d7e3cc835e8b4b16947f14a618d5a3e2c5304d33929a225c48f4cdf9ce61b2a1b1cd3319bd0b8e17183629a430c4c6904de18efa1e041444ddd95762f92183c313046a0c1a6edc06f04d5374e1148bd892c718fc4b1452f8a5e36125f8c5550d3d165e55f859685ab0b541d541db83ba2fc40ed4cbd997a364a6e7c3dd17ed37265fd87149ad30c640d78d68927b20f449e4d338bee39ca683cd33156124ee0d38dcf1a0d19ae596893b0cd536e618c81a70b8625ca6d9c3910515366e56189ae99d30f8c60747ef92aa1fba64dcd970292365260fcd0305012fe657186c6979f31e4140491785d20a020cdc17b033515862b08c1f0ab500ce079803290d30cf41854181834a06023f6c0b907ba04b20a6c97f13ca26e20a5cd95029605323cac69717162dc22fbc6d31ca915765fd830085df35ac6f98dd30aaa00145fc42a18c0e0d82044cd9b0f2a0bbc3ca8bd31b3602242ae8bcd0cde0a846cd8bce85432f2c1508bcd179602dc17c81af05ce06cc2fb84fe8f2b02245e6822917a6366c3f68089179a05d45a5879516262bcc337831310d22ccc58b47978d2e33a23cac83d1b3515967918dc28abb2d2c062855d0f2a1e5c2b2883d193515961748b13163a245c59985649b372d2c6cd8db317a62b5c5898ae318c136ce5e980891b362d2c6d98af3162536ce5e68229062619bc5a58b1315c605d44348b33162d366e0448bcd10820c4c6cd8d271796301a6cdc2ad0e8a34c65e58ca7866e101264dc10b162e2ccc6e34c49924e0c2a044cb4b011205d46da864e811320f40444c4382ea17843258558963719142c5855a949701541a648ef9af21544739480591de2f2a3f6cb4b15c620f458946a7806e0a1230ec6f303bd157659480c50f2a1e5c30e8b1c818b2a64543408996962f4c04480c510821a9c3f6880519d206bc0d9834d02ea21045a58ad71626157469b8dc915de36cc2b58bcb0a0a122405c8da310a611dc39a8c42900b21045a58d0316251fbe40788048fdb2d2c062884115e62c4a3f5c5051b711a9e5948ae31635042656189f90f61040e21581130ebd031608186c31e322f4c62480890626376c18082351bc205d46ee8233018a3c1425c8fc92032133c10085191ca639fc6f982eb01c236643538b4b180e326c5e58d8115de141408d8cbd0a7a368c4298d931a620fa439a8d2d1c9a1e74730830d12ce1eb474587c107062c1c7938f3d1b221f0c084817504b2156c2b58c56821338fc7238e5d0212104c5998c6082133dac7f7891b1322155473986a31d0e1fac1b1835f1e1a1fb41cc87ef1e72366c7b28bdb1eee1f3c3fd839f0756292a081cbd30112377462483131bb60c0411982311272329c6f08235099e05d41498501073604240928b4b19362bbc6d982e91a622f2c39a8d2d1256015c630812f09161784081894117ba19142ad4de181120c4c6ed8301046a327a6eec0890626376c180823518922d2c0ba8d031935359e0218d669bb702246248b4b02ea1d1407b8bcb17a636cc6748c9a9baf203443944938856044c249420184023812624cbd31892148464f4c4982ea14846244dcb82a60542522c3cd148936ce5698d3395de11dc2db82e89937326c6d94c4996962bcc6998dca818b375c062485385d215ee1678b12823f084c5ee408997a6376c6ee81750112133408f84cd16962ccc6818b1c823f34dc6818ab08113) (q (ReplayFast.packedGroup 6 0x6145a583f912de2c5c5898b3316622bbc5d5816b19f225442cb8b351276338c2414cf9979602dc4654ccb92720f343fb876b17a51b7e41e8bd31ac621bc5a28aef15e22c5c5d586df14262aec5518a908dbf2ccc5d5866f0dbe0e746cd8bcb066e2f2c3378e6d1a5d24ee48f832517f62b6236fc489199602e45e58951181100362658297001a20f45e9866f0dbe00342658bd30cde02d426284d3073624ec73784889277132c2628e7117a60e6c5e9866f17fe02d471883ec8dbf21bc5a28aef15e20ba467c8bab0dbe1c144d389df181e35341ce8ccb1795003605a84c509a2132c2698e7b12760054006892f09a2004c1ce8e731b36350c5e5493b97a619bc244893b1af6165c5e58051119535ee05a84c5099639cc5e9866f1c622ffc1f6493b9cf20054006892f168a2c4c6bd88db12762bbc5788bcb067627e43a74e7b89a2134c5798281168a2c4c73cc015001a210472c8597179539ce1cd8bd29ce32bcc4374e6f816a165c5e58337197d39b65e580b7197d26660ba85e30d691d1e3ed89988b332e043a341e797961f6c0f385989ccf0dfc4d94b91968a2e42306c64f06e61832627c2e917a60a4c6274e6586fe1582445cfe72032222a731cbd30b0e309c2c1473d8d321cf272fc4e109b20832480c4e109b22402663c37b0ac12da60ba864f198e355a157c2af16d1396e28f828b0c120dec57e4dcb9796185c14887490b31268e56c89a299430df440e415183821a6465089da829f05446e5814f0c1122a65e5850900b62d9a3bfc77f11521b9c2644e118a3e240422646878d0e0b22637c51f0d320f2c7084451968a1142234c4e3011e11a25b4c09704d5191e63789b6896f191c25b8b6892170c5c4854e59866e24bc17f4cc196ea19cc3298c8c86b70c546604333866604fc1ad42b787ba0adc59b4c29864205d45198c2903a9395e04b849d08d939560478bba854f0a9c5e64245811e09124acc83312b1394611483130c25393e1ac850515113916594862a946f28dc2be4a49916229225d0cbcb027613f4096441597a62e84145437985160de420a4e4385d22cc4658448f86b22aec24743bb813a02641dd4bad97a60a2c3048bac9c3b281c1bd8e1c976f2f2c5db828500aa04c25d9caa507da2b2423880971765336620d8cd89c8313f45ee4e3d940e1c4a6accbcb026a3562392c0b30e4938ee2eb84149c7311845e5460d82ea18325d8cb29136501b603e806d091d226644c872095932ec423549679c8e2b2473189669b230c646c84e37803e006405683ed091d21ee14489f910f538d621683970eb938ce24e80ad026a035a604c707181138c633784949c5f2ccc59881dc9c5b1404715c39b00e10b0632282c0874734043f5436385961454706856d1c920e8c1b182e28a6b2f4c1cb8535175d33c61cb8b509143228438c4c719796142407b8cf08c5302e405b86288bef27ac63843b5876a17da5becbcb026a2df2714c08d087d142e28584f90419389e28f860912b529ce7828a729c4b10ec5b8409181221c923e4c0b90f92049a636c9290c9e025c1928c6c9c470c940ba81d69c4322b45b74e1f886610ac3ad45979546284c2cb4e1d886612645d14e1b87da2e8a70ac09b017e0a7a51ac3211469263e2f0898e9c271a2c3498bdc9af70cdc49788da94e3099412b8c3c857f1aec15f414597961824480804f0666051419446cb862a08a453842e385961454706856d0a7a15544778e3f076a0b8c6bd86ca9c23175c5214e0f9122176c2e64ba18c120e3c2c3463982e6163c2ad45f985d218e21d0cbcd030e17e2193c5d30d0e0c9c1d0443f82ea2e82161c173058609aa1b4c43f06d1382e28687c49c131cd44cc434b86960e12703c5ef0842336247ec32d11f932ce3a98bcc94c324b46594345868a2f323e7c1c10d32173233fcf0d0cfe3ca46cc87bb1eee1f0c3e78a60817b02f413542c1858209aa701c28b07aa2656029840e858b2f4c7eb84b913290afe15f8bde85830b14160828a81432f4c33180a09c0304ec15c4bad82fa2eb26ffc17d0409034e06680d3081d37f65e9817d0b1e25ba6fdc50109ad37e673983829bef2bcc5894cf995de33e26f7cb071bdd37563f1810e9b6b1d4c39d4cc1924e33026d3c01b003200744b94d399e7a1f0a1afc35f0d5e1b4c6a2491d81d62472672c5d7173b0c4c5ce4c7999ca2c4a4c2c98513652bd657a89b286d30f1c1b44c6381ba2692539cf190d8629ca5cec17503b92c7647d8aaf9536367a109c21300e52a2e5e5878f0e0e29a24eec7050dbe269c4ee44dd89ba240238ec5d702ea2aba044ca0701122f4a35ec94d107a3612177cabd173a255c38e40898d7a2f340448b4b190a28fc59982ef18c11af635e8089179a34e463188df0d3206d444985d71b4e27d235ecbd30d7a1e0c53246bd9696022458e8d390d7a2a2c5e5863f046a0c4c0ba8c3d108236d258ecb4b179a050c64f817518f237545998d03163931e654e8c79156137d65998a3f963a2c5c41f82e8893f28fc215849e94670c84519408982860222657c927195d37a61898927187924364868c089b8b2f2c6c0814895fb175c0ba864f0ac5192e059875e893f127c3af43a18c962bf21b5c3a106d5361649481189ab302b40974d3985de14a42eb8d84990313745154c41979a253444b86fc8297052c6cb45f78d96) (ReplayFast.packedGroup 6 0x972208c8ad16e90dde1f6837708211da65948b1e8e3f184456f46418cc61902237c42b09be11ba33fca090b6d0816029820b0409029e05380bf03b90976494825c8ccf336c5e646199576136a2c9c023003e05bc40f8da885e7194c03b42d7964e24c45538b810e3d03ee5448ca3150d019e3858592805b00b407d8bd30a46149461b89fb11662f2c30c80fb11460bcc16b80671aad18663b5829319722b0a300c17515b1168621d884e8aab14046d542f98ce2186207dc2f901fa00b407d876b17a50be601682f9179603cc077876b17a5134e4198a6085f300b457982f905e61e4416b8bd30a3e2a8c2ba859d062e2c545998791194a2aac6ab889700ce009c3b5441782ea359a1f0c929143a1ccc45087bd15090f663838a6885fb2ab420b425d8e721eda065c43b173d00b60168a1909a60be4179879105ae2a8c2ce8575062e32946ab864f0776025c3b8817504ba168456c85d7162a2bc4333402d979628642698bd305fa0bcc5c98433005a0f8431e402d9432134c06e8b930f222d2465184331ed60d645518d6b0f0a1454070800b1f262f4c17c82f305ae40645df859d0aea0c5c5bf80cb1c7e355c3278e4b07761e746f98cbd0ee205d44b3825d07b20b5c17c8a1909a61e4406582f31aae0eec0ba864f0ee209745e98b931692328c219835916fe2a8c2ce8575062e03bc01687690c020a144c980c70aaa082c67280068aab05d4327860b1cb6358a1ecce050a7a168446e8ad90aaa0f642eb88ef1e0a2c541c187ad15e219fc3338d808cff37cc5e984b91fae237464d8ad905c60f642eb8bd11e0a3fbc6b1867e8b6718f41f045a182ea193c5518bd30c1233842d08d630b7616cc6598e5a8b43331c01185a0996734244d4467f9f9219fa065cbd31432134c5c987911692328c219835901de00b417c82f3125232cc14280cb16a21af45e64cb38faa24f45e64a1994322f2c4278a1b143a2f4c1df8c3705323a5a50cc83d08c20be41798bd3077e27ec74f8d87031225446594773908a1dca46aca1911a93a8e57882e908e62352333caa315a6199a12ec0970c9e2ccc5988b2913460dec12e4ea19aae193c0ba809715b23a0a74fc16b0ed22f4a74ec37306d133d621588bc99c3178c1be8d570c9e05d404b86090ac51c6e38d8cf503ad32ce3838cb28c3b194c4b445a180ee09cc2b0828b06fe02fc30e89b28b3701dc4d145958b420ba209cc1390b2a166c59b41a199c2068274dc0b9016e3a665e589510f1e243274bc83b051132661cd8bd283df32644da41cb83de164c0e5829092a7254c5e94e958cde2b7a6d2c5db0a5a05d46d2467f9eae145c33f4e9393f22a224d6c5c305151db65e985f30a661db21f0c66307c10c1e34a8306837306e41e289ac9d23060c22343a1866a0e82747c9271959306e4568c1a9d1b286c50e834316290c7658a8ae105d10b2618e82c887030a244c583809a2b2b0c68a4e8b867625341814e898fa60a22743c42f16e12eae5d5828a9d0b0f4c01a4e838bd6331a027cbd30a3e17d44c9804f17953a0659181cc809f170c5d683dd009e04c273ec651072227ba707c3c11c1d39ee1e981a88f9f0f043e74e798a261c0a624c31318910d9e38883669ce70a142968d8699672d14438492193d624824d4cbd30a3e26a21b0cbfb06c11aae5e5833b066a32cc3554e718856395a71bc2371c6d100618a892706110ff620083fd024d39be5bd8b749cb310ac5024e378c5e2dba365c6cb185e2bb2339cae30ce5331e1458609198d352e37983e713710cce008800f0e161c1c6a589ac857b0af4199495985d22562719caef05d21c044854e3195861ec24ddc5d70bd5265e34789968c8f191c4dd49978a060e123a1c321132d081e0b8820703b51cbe39787430e311fde5e9839b0fed2e9600f801908660fb45d24e2399da311431c493d915a24f2618c03b169d275e2a888fb179918fe31f82350ee123e6385870711f2049a1dac32512520c021aec35d1c2e03841758df3186238621adc0eb06b50b8e1da82e2875308a41d449139226275a3c5c91313ad0e2618b878a86c70e241b14cf9845a33e2652c8a315b9242e0ae890a97df284c2198e36912f24b4711483b90762fba35ec8970d791d065ba8ca516e110f63a08bcc848b10f41224d7b812a38ca524ca1d149107265e681c90ea91f2619d87c8920f0f3448340db879e036a335cb850cd525760b3895c9007286c4014c09812e2b2246ec01d00322d5240bc023003e2d523d9c043102d11be1bb849908dd1c8e50e88dc8e1b1ecc19287228dab16fc14246298e1a2f2a0c2cbd30cde170a006c4d3001a0f441e9892f030a30243838ac30c52338c14c86d51021338e6718a5c9a9b0fb46054c09801a134c5e583d307a224bc2688c09036a0032604c3130e29061600683d307a224bc2688d4d001a0f2c6cd8777001a2f4c33784d309a20f4c1e884c5099606d41ce8ac30e0e24bc72c82ff067606146044d4d97b22f2a67cc0b50da9268e2af89a303b9332e35d8b7297570e442c3400d801a2eac0068af11586368c52e4bab8b2e0a023dec7bd0f6d297621d8d14911f0f1c1e6892f078e24e45fd87d48dbf2cc44158b1687f32b8c7224185911e2974244400d89a200345e5822917b10036738883d001a131426584d317a619bc36f83c717fe0e6c49c8ccb0532))) (q (q (ReplayFast.packedGroup 6 0x143c430416d850a1dac0b686b48df3381437c4a8d9bda2c7c213c4271e451806189860087932f2c05b803086172f2c02b8354816b06d4189830a812302d4218809085ff0cec4a882fe834b2f4c1cd85f30792147c66c81a50c122a346378460951b2f2c2878051016e34723fbc1c500990f265e9851f073606942f98cd90c121fdc1e48711079602d46c98a8d06b23932546cbd30cde0e6c2f9851f0fee33640d2860907920f2c38880b51b2602d45518a8c9c9b1ddc5518a88951b315c5098a8c9b272f2c2878337186e00c26b6c051081d180e1208602986b36dc51d8682834b02bc5e9866f0736378c61a8bd31bc6147c337839b05ba00641f680af1ada06945f24c359796143c1a88c568a531a5429485cc98670ba443746458c9e10b41b98ba30c720fb21c9c6450725212656a8849099d308e28f8c228dd72ac45b882370dd529d65e680b70dd630d453a42cb859615b46c98c330a790de62f2837899ff2fc43dc88370aa233fa725c4e310393926107856c9c0f2ae454a8a909bcb069c5de4d99885628a266ccbd30be6398a212ccd9084a17ba66cccd91c0d0d4e02d83529b1f2aec27240798efa01e267fce531b5926d63788aa3136931162158a9f117a01d41454bd18abe31142ad4b059d8e2f4a580cb01160a26ca1eccbcb0f1e0f6208dc11b0ada364c6198df08df33b2c7068d930e1237cc6f8430d8df20c32071cecb01c52c7e79f8d98960f3cfc6f247c39e7e1f0a564cf3d1bc91eee5e887ba91432f44794489f960e1eea1c1ce75070520de73a8d8e86bb0d74726400b86ba002a070c0e11c95201e0708e4c8d3f038400540f981f21a7a351c0f90d451a0e07c8e4885970b2c34145158596145208dc11b0d051f560ca88068ebb302c3ae446b959211aa3c3c77719fd0f8644f883687872fec3ea41f195e22c7a0acc159114107b60f881ec86c71e1c1f0433387860cca171c36305c5334e2eb8cd28fb31ddc3ec4e7994263a9272ac3cb1d6d0f6e5e680b707b538de5098ea68bf70edc2fd4cb38d3232ca035c01f00d51cbe3c4872e994310ac65045b3885e16ca5dcc3411cf11aae19e86aa974b10c472a41a594262e920b0c1a502c1183e078860e8a9315245e548ab81e60f140e280348b6f110c5dc438d941e16da1bbc38d06ed204e3a688ab102503d607a8e8492172bcc71b485582ce242a1ecc3d91795201e440880710a93b5654a8a889da710ec68a4ed1954610ec3ad4e9f968a303a186c79d061939de18c8e9e861b39dc1864ecf90562cc458a4ecd907a2aaa765c11b0a293b261748b149d8f061c16d4ec5979a394c3698aa6812b04d404a810e8bd317a42234455862611520b0c18302c13b0e551878301f5183e21c860e9d83175c44885cc9ce706246c346c99832326c36486809c371d2c52b8904975312645d44ce78c1a28d41424cbd912239ca650c4e319792d965e68bcb016e0cdc14e8b64947b229451e4c498f1e38c25edc42f1c352e3e17484088c071a543014ae797a614d45ed4ab38132339a4dccbcb015a01b45fb499180962e3a319c6950a6618ca2fdc4e713210e162fd8384921b13bc6504837906e2b9a1bacbcd12aa203c1ba468797961e243a6890c8c470c4c31145b7916216da235c46d08d62acc1bf89b88c9b0cf462443238c9a0c8c27086869bf700b46fd4ebd8a661a5475e4bb9802a004c5dc46778de619da75fc3d1077d0b765e9817f0b1e0b723eac92f0faa0a1275ec2350c813aee34c8cac94732f4c63a8a389d732e6c23b8b6e9d6f1a645ac49e993d21ed247bcbcb0a0a04b2159c8f705662f32320c42f0c813ad620e8cd89d67069c4e14eb1826e00f40874eaf8536389a756c37f136536d65cd8db49afb06ac2eb8d7c86b70cf41ad4eab850a0a5c04682e91b1a10fa754c1a7083125b65ca896c993b1a6464e42a3826a0a8a512c83f14491f664aa87d89d4f10cc24c8c0a9d4b10cc248849c9d3f06d428c475d89221d7405c86710d811f663838ac30fb11c2670287091a9939de4b38dd88e271a6450387128c432ca44bd89b2844f19c43108b6e844b089c11288768abb0c4c2ae45e98bd217c45ee45e78a3e179a730cac315c1382655185748e5f28743974d4b86fe352a6d5c16f014e09ca035c019004201aa0ecc02f007e0762604c3ed18120a2a32ac6550d45359e18b8b129a3b34742074d618c2a0a2258fc839163d2d4e0cc819504551efe509843316a51eee3dd87bf084e3c9a59dcb3b179531ce55187830b3a15d463948218642147401e88208a7b0b2c29e4cff8e0e255456187d910fd301660c8c9b1303052c2ee8e828d9f0f8c67f898083df07bc3674beb9b362d1412d8c0e904339a454d824b104127f64fe8c0483db07b45f54d4d9c1a15b2670ca9d0efa382214ec29d1799336e05c874d0ea22f2c2878c56997b003444646258ce210cc3128d6086ef008c00e8376842f208c0ea82171add32ce0da80f711261c5c5e64ca388c2360226ec4e909b92ff65e5850517f931ee1cb82dc97b705a414248cd90ea233443b4bc38de231ea593cb45162d1cb6407872c95572d140854aa79cc239da534c1410966035a530cc9b178528663bc8b9319462d2243ec80d10f9159678c86c30ac923be5a28c649143126410e8bda89f713ec24b8c0a8f7b10cc2178d608f2310ac6a647858c2e) (ReplayFast.packedGroup 6 0x6fc3228d2501d6069c1e983d1197519163228af305011916692891d0f1a03ac5e98319034e369c1fc86451241150e2a18d988f1b34945238bcb02722f3444e895f11362e3c3c68e3092bf257c5be41bf9a4a291c5e58139113a0c640d38b9b0ea62d244fa81bf196a2bbc57888b901da3a8a4afcd251319248618c81a7197600dc4af43879fae2f4c7e484b9070d0ebe5658920858b2f2c06e83dd1cc50aee7e58fe9058a0aec1d784d506d50e2e748837b011e0e2a5bec4e31662119c1bf867896932e6c4174a85979614145be4a7d872222ea1bbcbd3073617f44c98e030b1a0dda4c6c0eb131a29f24fec42b12e926b63be89fc92931e044fe4009972e0022462cb310c5521ee1888d54905f284c68b47dd97962e2c4c98bd3170614145e68b7d113a25a44d647018ce22312355c7c5172118be7b98de70a770eac1cf83868a730e7c3ee42a189aa0daa09cc13905421a5c561840285432f4c69281a70d5618bc29d853905411aae5e982350c8116fe56187770c35152e4a487288833037420c44b58a962f6a203cfef0d49100e3bb8b48877b1e34542423b868621ea0f9c3430e0221ea0dfcacb0f1a1c0435541bb89ce0ef426b41399a4a2f2c19e80dd02720c542014139979606ec11d81bf0d0a1a345e98663105e04e20ddcd2517960cf406e840682732f4c5e5833d01ba06ec1cb85bf03e604e20fbc6c31a7107ce0f981f70af912c625884b517b92e463568b9086f3178c1bc4d259bf614d2665c81f1bfe0a2a5dac44f19952a4e5798521152528a64c98a289337145c3e38de7073e266a3eec7d70fb9038e10780e2972306f44cd4a099e321b0c3e0499b8fae319c3eec3b11a8e0dac7f487dc8fef1ab463383878fae351c1d88fe9070e1f7635284d4874f3e1c1d347cd976a1f723d1cf770f991a7e34f87a28017002c3d1479d8d3e1e723eac00b0f390ec680c83b08577406415d44d5a0321352133ca8504ce2a1a38cc09d0e311c0e3bb8bbe801f003c6e6466d83321f521a3c66d068d17c62f887028e471df439145d98bae3b62212c82b17210f8675a842482b725441f0415982b60562278c68909e108b61e787f680f3282403c4091845a024207cc68301f10c8e2ec83228e5f229c397468385961a0a21cc4391335265e28f85f5132d2e36043828497072f2c05b8185171915b65e985fd1705038e071856c99170dec2f745139e0a144a490c9211209301e56589d88d9f2a8c3674139827204c20c0c23d0a4a0602376c6ed1dc921b601b8d5a8a6b21b429a851f17a505065518a8902822f141f64baf8d46337a314c055037114d66c485348ba72b0c3d8845b191625d229ac53510da3bac0d28ac30e0e2ebc1ce8b4513b1168e5038c0689e3174c32484f1059114d6775886d17a614d42fa89930bae0cd40168d250b460d6426d45a38cde2f2c19a8629079234bc21883c28b3f168c068859f1c8238da381c6690e053bb61f483e28ab70dfc2ad4eeb979a1e0c4948d3286a702cc1a94c73929a31ca123c2470b65265e2ea87ce868f0d1c4cb4def872238da22dcaa509c6116a67ecf051e321b0c6f74b0788360a2a289cf0d0ac90d2e289834a94eb05ac4084345868a29d2298c775032a14c2213cf6b084d04461ac850102211fee28083b719f9109e3fd84271eed2b267b587c50a2d109e5648427160d3ba62a980888fd3365c3f48d949dcf30041034ee38bba2cda25ec83d097939260a281308cb73c6432d8e489b2702e452c44378d2e10da5c6cbcb01be364a436cca510da2e3450e885518652e36451883d1b0a2f4c771866f179602dc2a78c57072e061c0168b8d0c5224ba748cbd30a4a3a42772c7e913d134ce41e8d329dc71af45e64e8788663a1a372c6e505d13b863f5876a9dab10ac2828d289cd720c445f4ab995723b52436c8a310da24a441e81189cd339ac1598e689cfb10ac24c8e7d19e939263618dec9c1b10ec54344378a4210da5f8cbf10aa137f61bf88bf1c5e36ea3c2ce0d1c9114c60cb878481e32f2c284893901e237f221bc4370c7a14c276fc37f06fa191a6e1cdc3160d37f603481269bf71e0c76e4c4590662cc458b4b839bfa1052582cf0d1519051e5e9866f160905165e58609028e0512546c8a115192cf65c18c44964b2cf45928b1693931a646fd454f86b214145f244fd8782137c40d425d8fce0972247c9c9151105062478b4882532f2c056814109fa04a20eacaa30876153a017c1d5005e012c5e580b718f93b765098a6683ab0754030803f179602dc63e4edb88ca31e22e3caf31082171c58941d583be07542eb8b4510823b665998b169daf0a144488a349d8f2ccc2eb862a986b381437c865718693ade5038b788aa315443dc4cdd97962f340558cdc9d4f33b4646449587da10ac24a4ea58bae081a742cbd30bea26a2029c8431629000e1058053000539d67628e3f12cd2f9e0d58be699bb33741384e6397960cf46754e2b8eee2f526e7c60905160e447314d93979614146e74d1d84922b424edc1c113b5299e5518a668fc310c43f040bd818602f24c1c6a31b5a30646cf43d7861230bc182438b850a0f5c1c542a7979a260c1534cd98bae2b623b0cbcb1afe1d8461a40418356176c0204b1f8cc638aa259c20d1cbe12cc236486197a6163c430470985961c246f9486182fe15fa35ac39b0cde)) (q (ReplayFast.packedGroup 6 0x247c49d8bfb112e331c7508a2f0de60a6c04b8c6d161e0b8449383e3020201bc0128d4b08d614443d484331025013e327897917a612e47eb8b451f9239fc02781850d2e38241a88376809f3d5c71f8d6b0302391c2838e051be614f40df85131ebe3c147868f190a2a03844b38dd91a7e2f34361879d0f5a1f0428682c515e2368c21d82e91a2a1df46e28edd14e63dac56484270fe61fc428b839f15ca013a1f8c229168a3d5c3618f191e0a35ac28a8e3f01c21e740c089670f5a1f04286864f1c8e38142838df302ea394418989791b5e14f403b83f5107a37dc2ec8c7906e60dec1f843f59cfe37645e984b91fae3d5c67e8e7f0a0e0c4c0ba8b451fde193c7e4838b074e2bcc5788adb11ba33fc2898f5f07ea3e4c2638da30876345401743f5933610dc1f743f197f6268a1f7cb6b1a050e9e0ba8b13180221046308ad919150e2e18981750452193c28c855d10820dcc63c43779b46245a027c3a71a8e013a162cb45162620e441f820188762a0414041bf9ca639745e687b9163a33fa0c2c23508aa157442081b315ae0dcc29741818a2a1c22088cf571412044209cca7d051503b650d8762815f284c68940a994262e6c5b94087973602a2027cfe91f963f641004003809e127400180af010a2f4c337818101da04e40ab80e708c22f2c09a8526809f000c0428bd30cde060418c81a7010e2bcc0c2881f037e000c5e983350cde2d1407685451796037402786de837f369c45f8609006e1b52043cd2500062f4c3378181030e0cd418c81a7084a369c74280870a46181c3b24157850a1f846af413994263772088c65b0a1a1aaa076c0031a4a069c5de40a994022dca043cb451dce36e202cc13b1795000e0548bd302722f340018c53113a016416d817d08122bcc5778af10b860b1444d89f9171e0444381829317a60b6c0be8af30b860b141cd8183069a01c46dc81f280b304e45e68003113a19c463b404797960cf4454400381522f4c2fe8139179a22746928319034e0e6c001804715e62b8c5778af113261fe402c8319034e00746d38545058901661f6805900420b144fc85d280b31824145856d198e22ec748841b083a19c4329864907de0fc41fa88fd0ca227d41df81e50866181c14283770921011e00180a917a60e6c5e68139169203b41df804702ae10cc50d81bf004212744ba82c5154a2b0c7498299010e01641ff8d510509021e054800302ae10cc0df897501da2f4c1df804700420b1422d879314362b0c5528e93053207941428927010d0dde0348308837f055c02380a917a62f3444e8319034e06fc2128da6837f10cc1cd83ed11760a2c1f88e1d13de33320abc04717a603b45e68003015222740d389e110be231c16d818302ae007423082c482af055c01084610589055e1cd88bb05160fd45d489f30fc1011e09c8bcd1692011a076c139179a2d2400180a917a60e6c18c81a707ee0fec1f78047084a369c45d8021058a174c3c984611ab1011e5e9801b003e05f47428280800702a45e985fd179a227418c81a701d6138c4838c6f0a0227f400180ed15e62bbc578899306ee011c50e8a7b150610ec0ab8b3106861ba416984c9162d055e6d389870c120e2c54f40478a020e6c2fe8e7d008e265414540ed81522f4c6378bcd02722d24140400389c627f40548bd3073617f45e68d250632069c1f781bf09a2291c48e8bcb067615245798aef15e2264c07688bb1b4e00f4001815709da07ca2a4cc6f050113b63a68548837f13440df42018f9a222a054c139179a227427680a90812281c54c8af315de2bc44f081091a062f345e98b8b113a25a42e181a70632369c54287dd1b72207c04481711bf902a609c8f57179a1b4c72984ed1be60bac34f8fd717a6168c78c8d251cfe12e436183bf0d9a3c1425587c10a1a08047c980a9179a04e444e8ae310c62ca450e8a1b1a1502a67e480a9040204e45e68b491426340a054c207100e3b146ec8cfd0d563fbc3d58607034e0c646d38ea5146a396c76b89270fc202a43b742079946046a100cbd30b4604e45e6854104022bcc5a4828084032f3427681390b46081c7e48d2517a615047f784e313fa03ac7ab86c31e321b4c7298df305d61a7c73f86cd1e0a12ac3e0850d0a2e069c18c8da709723f5c1078201179a13b42d1820717a634940d383191b4e138c4fe8609085603ac36683bf113a2e6c509865119ea36645148e830ac239ac15481a316962ccc1bf8045006e23b44db89eb1c3632d420042019ed61f141408af10402046c4908d808403201c7628dd919fa06f41cf87d707620dac26a86a51fd2351c1d58f731ebe144c4448db702ea193c1008ada9243368c769420789c6069c18c8da7040e2482366c82d09db13b441584251c12343417445459cc207ca276c5a317a6150428341bf9a4a06fc48e40479cfa0a2c03180471a2a13b22a0c6991b3908065e981a70346264c1278ad51d52080436642078a8a15041038d988b47168c2e4898d170626345e681391692284c6814b8385022bc4681843b107e34325becca31be1263626885a2895f12bc4afcad305d124865e9813915c619cc5948a230ce227f44c98db88d573dac28b86aa8f1b328c7654645973611cc68b45a39a4a291c5e585a31586100a0f9caef15e207cc17445a38c8a34945238bcb0b451916692891d179a) (ReplayFast.packedGroup 6 0x126024836f023a2f3475e804f193e0124327885a809309f402781b5140e012419b884f080901260278049179a3af464f427d809e27fc5e54049809e281c13e8049058a213c22d42c588c22f2c19b82290b01012613e84611796147c327804f140e2ab41628c2f088a213c2a7860d062626ec0ba85d718c2114c2328b7f1aae331c16f8927132201240f0806102610b1613e8461179618340da83131bd230f4079823707e909f602783490d32013c07b83fb099e0cec19b8bcd04fa0b121a4c9ff179509f66a08aad0dde390c1f4827c85773f2425c82ba85f7147c32786571832326c2eb8ea685c7321450089451b460b661748eb8858b03dc65982c484fb20ac4d08914821735ac0858dac84a7120c413424b9586338a115c70f1cd908066798e4f0ebd0276215869909f9013e04e804f1b1106e661b8140824738fc6b581811c8e39740918195032e275c0dc41239c7e06047238e5d1c0a14f46cf8983024506e63408bae82470b8c5308cde8217246c3518983032e1a0206bce3f1c0a337c55782e280ef06d4189864f0bae36ac03b409d809e035c085809d17a5042e5fa810b04022f3204ec04f013a035c5e581b906a22f341b7816904561ddc60a84330246193c4bc422b84521a644fd834884030bec16c41b9809e035c5e5877715860d440da822b19c9048e2ed81b50626193c1be8da50c022bf45b6858d18110476189811c81af035c5e9411d84520cdc0b48c3707ad035e027809d01ae04741a88bf506de176c0918a53124d048e027835101ae027408e8bf50b82176c327837d16da01de0da831302ea180403b8e5a823b09f415740d7813a013c1008bf506a22f4c18981b5187a08c411b85db06de37a461b81b9115630c452784cf022e047409183ed0496094c3af80d70c4a3092100c10b04022f3217dcbcb0eee0abc17d869915550b665e5877702162f3415782fb155606d416c427d8d3209f2100c22917b20aba085ca1302162e6c4d58a13168a2b8c15788df07522c4c4208839107e32dc449820082172e6c4d58ae3055e042c1d4c30719662dba054ca131d7211dc65480a886a32d145718b2b08e90d2667c855c84572f2c38389550df62d144d78c0d04b6186c1158dd685f72104690833b0e9d03e60df82fb17e228ec07c42d9862626ac5e685191a421de419d874e84fb2d145fc410b8d2e2b8c5cd810b107220fc2398d4916de3ae4458880115f630b2085cb45021503f66b98bca81eb350474440d195862d146d187ef14b90276027809d168a2fe204ec64f02ea0c4c4bc85d7036a027466c80f5045236bc15580d104ea11841bd8bcb066e30f41eb86890d2203cc427852d0b3e158a07ac04f15460c4c2eb8175036a02740eb86f301fa03d434c8e09168a197c31082ce81eb2f3418985d702ea06d404e81d70de62a8c02781ef13ca33945a2827d168a02740278aa30626175c0ba81b503ae1bcc07e8307187a08dc07a8b4515c6197a13ecbcb0e0e25543f285be82231a0435140fd95ee2bd207acb2903e220fc5d88b031c49027655183130c9e013c3788d41013a2a8c46b8b0315ee2be43788b011672098c6558d41062605d423b87d301ea10ec14486cf11021df44068727056618fc1358b7511861c6204ecbcd16d2027407e8699094a116c1a8884f17961de4219843b1c9e0a6461b8cf117a503f611481b506262d1428c8581187a1de419d8bcb02221ebc38388471a09034634c81b50bae193c4bc831302ea08a46d78d210a3209f413a80fd06f614b465e8563086a0f44068883483cf1f6c3db411197961c1c3bb8ac303cd03d63e980f4819720ec065404f809e04444568bcd116622d441d8c330f0607545518bcb1c1a2f4c055c34901550446327811110b62f4a088c04f02220ea41f88bcd116222bc1bb8b45147e2ccc5e98c6106fe368c1748380822335ac28a8e3f01c206044b38e7f1bb20c3402782370c9e3f247238e0505b21a541d48699185e3e4c1a8817506261dc42eb845b00ee02446f98cd9014e14f471385a5051606fc7ea837b022232442ac42d987ee0b6401343f7809e08dc198c31306610eee6d18e428753001c16c8026809f013c003804f05b2009a17dc551037d009e32785d702ea18340da831312f218040eb80270a5a34f449385590dae01dc57541e79796079c3a342d99a822d1459881f10b41013e027864f10b62f4a157ca131bb903d61f48288812335047048e42809f0fdc0278bd301220b6422d40918c1a024444881690c1a11541d48e3881570c8c2eb836502d218340ba864f0c1e224414280f51c4e17bc0558097055e0c7c5348e1085b3147c2eb822905f60b646ab83bb1d41116e2528c2f1a61115630684550a3e175c11481b506261c5c05a8ea117960cec26944558c9e08a44bc855c886f1f64674441d954633cc0a043ff90762d142fc877b104d0eae3e383aa87f719f475f8ad087570e7c1d5838687ef013c5e983f58bae31841bf82c5166219e2162c64f0a3e256c2eb836512f20c4c3068175036a075c75089a3124e0a6c04b8b0f0052009413582c700de01fc16284a505be1442162c51f179a3a2c76085690ad60b145a28bcd11e62aec0e4880d12090b1662b8c590919013e1f88bd3179a2d14327850702ea0c4c4bc804f107a20ec4a6886f1bee2c5c2ec8c7918662bfc4b585e506e6))))) (q (q (q (ReplayFast.packedGroup 6 0x32c5e58bd30472147c551822304521ad419b87bf18de2cc4378864f1d86323c2da817516323ab42ac4223809e032c5e982391796032c027822f0386071411142398a3e17cc327807712f2183476082310e2108be5e68c6b1796032c5e9851f009e17cc04883cb01ee17342678341065e0f2c28f85f3073610ac40d87f909b2173a111c67d16c107de0ba859a8337281c0cd8a6f05d1035e7b58f5f084e0d22065c0cb01ae165c5e54185915e0dd206bcbd301ae148411a864081af032c5098bd3030a035c5cd804f1546193c4bc81f71726340c76180fb16de1e0411b8477000215720fbc64f12f2042c551831302ea284c5cd80f713622fec4498e8b13ea2dbc579822f04fe07dc65d8293079a015c40482e9006a1df41f487510e32088c13583e3058e270474141f79546284c3c1893d01f207dc548422f95e62fec5cd81c90e7606243a8800f12e20ba20fbc92512620f7a0c2c0cb03ee032c06b8bd3030a013a0fbc5971795061619b8a13045205d418985970a1e193c728806b18060a1c0c2802d152600c456d41859ba6061206bc0cb14262f3406b82290b2e2f2c6e98337030b2e4c46d40d797a6032c06b804e82932f3419b8229003e00843338c27054d035e5e685971d862f2c4d8860f005a035a091cb330c55042e327885a81f320f45918b3f162d035e11482e681970a0457889210a0e0a045788bd30216013c5e586b5179a048c0658e7f1f2635ac28a8e3f01c206044b3879d1b02394c1d583a50cfa193c7ab84b91fae001c5a28fef1f92035c0a4885b0f763c3c6f5850d11422a340c280f8824735ac28a8e3f01c206044b3879d009e2f2c1408bd302161ad45e68d811ca60eac1d2867d0c9e145c7ab8af115e6001c5a28f6b1fde1e5c3fd8e9d1e0a141c6d18aa3113e035c21d82e90a1a05d41898bfb1e1a2c143be81bd152207dc4e58f730f163d7c1bf8deb18f2371441e8e7e8217013c1408bd315de001c5a28a9d058a281c3cb810b024635044158b2505d211dc593877d19c225b45978a9104de16f44ea8ac10976251c43a4123809e001c1408bd3058a1e5c0858123140e2a745e58aef168a05d4189822f10822c241678c3d1d161df41f48a911396275413b88f108261bcc40681df16a621ca117c04f05022f4c1628797140e2a745778b45164e34345918b2d05d211dc3be873512da2a442de89d5128e21d411c822e84ef178c1c54123940e2a745a2883d0f062c9c54889d5129a22b449e887512da249449882770b5d042e5e5850f07362f34114866f16a20cdc05b844306161c7a06bce3f1b02394c7028d6b1be614f41f38bcb0302391c72e8bcd19be042c47d87e901ad042e71f8df31c0a35ac29e810b0302391c72e8cdf1536048a1f3cdad1476042a1d5ce3f1ad606047238e5d0a2a03844b38df9070609f432a42e786263722170c505093d03e67b584270f461fda027c049009e0eac1f88049107a2d14545804f00920eac07c82e1071a0fd2170c04f00920eac07c83e71c7a2f4c2828aff18d220f45a285d9115a253448f832515e600b41fb870b0e0a0ba430a80b9024e0b841738ea087e322b45718b871d6e2e544a68ae3107a2a7416b84f502322c8449283f087ef012441e8b45129a21d40278e3d17a61e5c57f88ad123e24c44928b1704ee0fd4507896d0e5616bc43f43f595e22bbc74b43e7907a2d1457f85d902ea22b44a6891f064a2bc471e8b0b036a28bc35482e915521cac209809c81f3012443783ab0092013c4568e3d17a61e5c3168b95129a20f45a283f5064a2494488892d126205d42ec81b503ae1bcc07c83f70e0a0fec50383e687f721e440788d31ac10fde456894d107a2d14438880f11a6185446443f580920eac4a688ad107a046207cc1d719b2147c5068d8d01f215621d5c3ab179627fc02743ab979a012441e804f1c7a0eac57187170d6d0eae5e68049107a2d140278e3d075620ec43782e915fe2f4c39a83f5107a0c4c5a285d9179a38f40ba89090e3606cc3078c6106e60f0a1fac229179a19bc07b8bcd0a0a02dc1fa882484572f3405b861104550fd60c488f910e10fc63c18a070b790f9e54e84f504ee16f21d5cbcd0092013c38b8e3c84a72bbc57f8bc704a50ea65e582911b961d243bc866508f90e2e118823306e2294c14243499ee614ea186cb2b19610b8e4258b16858b2a7450382af179d09f63f48a6083ef3f241d5414d97960cdc07b8e6c81f30dfc37981750bae2d1455683e7136605342fb8b0d161628bc6c68eaf05210126027804901f22fd455d87ff155626b416740f981f22f4a0dfc779182e2efa07cc049009e281c1628d6b0a2a38fc070818112ce39fc6ec8f190c9e01240fb804f13fe2f2c283885b1e0a34fc1868a090d8634e47028df30a7a360425c8fc9168a3fbc72386970d161a4c0df80f9179a37147eb8f0d0a260b8c5398f6b159209f2162c2af183d09f62138ae50a7106fe0ba83130c9e349c5b488411db503e673f8e3f19fe06fc07c8e171c320ac4110814a83ef2f4c0278a07153a27fc5e581f70ef203dc54341f78092013c4ff864f1f922d147f78d6b0a2a38fc07081811cfe0c344b38dd914123c647238e050a0e37cc42d8979071614f47828bcd037e37140c28d3f03ee144c7868a7305c6109c7b58ac915ca0e7c1c3404997a6013c02489ff1795) (q (ReplayFast.packedGroup 6 0x27fc5e980270f560014230864f12f201ac252842b00e2129408840718562134426083bf1cae0a140df829316663b4c41c8ec880d7009c00284610c9e25e45e9820f1eae35ac28a8e3f00d63c1473f84ab0f5629dc25c8fc901c23acc0388d7f1fde038c72389671bb2227c28681c1000a02aa0e0cf6b0f2e145c21587c5022237cc0db8cff1e1a22841588fd701ae159449c8c4f050104465518ac30eee2a4415881f304e502ae3bb8edc80e3069c3d5854107a20c7a025cbcb0a0a26e403883970e1d00be02588be800b0444002802f0382009c5e98bcb015638f4282842b16fe06fc59984bc8223009c5e98bcb000a00bc05581110a0e10ac2828b7f037e2ccc25e41bf834e0c4c428860115d6318209fc64f025318047414111804e2f4c0178005062600b40d381110252220a088cf051ad6145471f806b01c2001401781bf1be60b2c4b387ad173e286c7048fd709b63e4c09f8f5717a602ac7f784b91f92044444f850d0d5633f44e989d510aa214a0dfcb9f1436382418b8aa3037e256209fc005004e2f4c5e5802f0b4e05d426d8b9f1c122a8c3c18a1b16d6359c40c826d0626271c09f8dc683832ab4378892d106620642ca81bf988a2cc43bf413f9a96208a094c313034e0bd40948b45188904a60948af310dd04a67508b33097902ae0028dfa805f00140178713004e2f4c0178bcb000a38f40d58d9d07a20f4c15e402f8c9e2f4c013851f000a2f2c0ba81ab0bae26ec4ad802f01560c8c5e68505027e04a402fc5890c9e362c48081131c222cf413a805f057100be2eb8365035605d430c84db15461e0c1ac834519e62dfc456881f005e31ca09fc5f50d1e19a41a54129915a25341ff4005800a009c5e5833d17a604a409f81bf01ee141475986930d1613341408da315e60ba439a8d2d11ee049c3af820303f601f40a28446837f04a41628004827f00140138bd317960abc4a283450f2e280455d8c8512920b62094cbcb004e00145568129140e04fc2a781bf0d121a445e9851f067a1eac327867d02ea175c4ad860d0ab20a14229805516fe392209fc0271796001464e8745138904a664e8444800b193c0138bcb17a61eac0fb8129027e19f400280f70a0a10ac5bf8175034e0c4c28384c109a222f41df881f050a0a9c71780350cee18241bf827d0501001609f81291fde3f5c7ab8e7f004e2f2c5e984b91f923e4c0028313000e177a002c0050a0e37ca09fc1f7055e1a5c5e580f7004e2f4c1a28271046e2e6c5098edd16de1e043be82e8825307dc0138bcb067a2f4c3d5851f0bea070434886890cfa264c2e485b1077e0d9461b8285006a01541458131025204fc0ba8e1083ef009c5e58eb3066a3fbc7eb8f57004e2f2c19e8e7f17a612e47e48f93055e2a8c7048349000a37cc0d382ab099e1de40fb859d091e0d0c37240059ad6145471f806b1e0a12ac5e580e10596259c6ec889f0a1a1aac5828cfd000a1ad47294349846a16ca19acbd3004e1eac5e589c50c1a30da18fc3d317da32ea158ca1d1a29046e08d82b11ca218045ce86931cbe09d215ec0f70c990826104831f05790c96427827085cf2f3419a85fe85572cc44da42a78626069c0ef4185830a2f3213ecaf30ac109d6215864f1cae33d4145427396623a3208dc02d0f31044671f8d810236391c7298e5d179a35ac28a80e112ce2f2c6fc838304fa1a8a002ce3f1b02046c7238e5d179635ac08887b9106e001428e8c9b0d4509c61898ea88223046c7238d6b1cba1ee441b8e69022109b65518cd30b3a382418b41f795461674704890281df2f2c19e80ef06a5032e1748781177d01ae070879c805f0c9449681dc804f009c017804f17a6032c1368271182e1a2c349831302ea08a432789b103ee25e40358c03111e0f0c15583e1009a09d4304838f06f6155c1d985dd096109c656984a91da22a8c2cb8af10eb6048c189843307363184605845716d107de32789b103ed09b65e6802f01a107de4bc8bfa805f2f2c5e9804f005e1ad41538aad004e2d140658271182e2f345e5804f005e143c5e9839b03ee0c4c0ba84cd140e0a046d18af315de0ba423b87350efa34b43d88d190922272c4b4865304da210417282ed15d200c413981010abd09b65e582e90e6a34b45798c170a1e0c4c0ba826d05be09dc093878b00ae0dfc1b4892684db0c4c0ba826d08bd0a9e06582710d261a2c5e581f7009e00bc2878027062605d45e9864f1362042c4bc842b16fe2fec143c42b154613041408da319ea2bcc57882e90876268c3be8b330bba2a444e589c11dbe1bcc23881df02b2044a138c02f004e38245a282811b462bbc429402f804e07dc189817517962f4c02782af0a1209c41148b45005e05d43278613180601ac1d38af3198d09fe14b8a3e84e32f4c01380cb055e1a5c5e68b451426368c76e877d05b228fc4c58b33178231820a4c149051508e65038d0283ef10a4013cbd301961a64617851f1546009c11c86f115462f4c0fb423982ea175c18986010eb63934219864f13763a9c64b80971bb507de2eb810b18c20dfc59889b2804f032c5e9851f009e08e42eb8c2f004e07da11ccb31019616c43788aa317a6042c7568c6084471e0436841f7862605d4327855906f6268c0fb8097161e0b7c135806f04e1032e02780cb034a088c5e680d0845f14ac1234223809e) (ReplayFast.packedGroup 6 0x1b41ce89df05160aa4776829c83cf012c0e98461001a1ddc5e983bf1a2a286c1588ac3154637444fd80d1036a12942a081e705fe278a0f3c6990bae06d439c87db03ce1c346a783b483a7012c5e986b5034a2f2c06841619c122a8c3bb8ad30b3a0ba42bd8b44820b09f4289404b80e2012c0828bd302c236047eb8e7f1e0a394c6b58515179a1b4c34f84ab0d863c643e085d71ed6368c28b81d31eae14343e281ef009604140b08bcb0d3203dc19841ef9f26382404882e91be6083c1658fc903ee201c3568ec51bb233f40de8c671a8e0af4195851311121a0c60c81be83a722745038197109e1a641984161979a25543ec8b4519d20bdc3a68da3124206343fe410580e2071c0258bcd113a2a8c5e9839b0a3e17cc63787f91f26382403c8d81032e07dc2958bcb0a1e147c2eb81b502c20cf402d80ef06ce30dc1848ceb0be21c445b08689061e153467d8c5f084604140e981ef1c2107de28b8f6b1eae39fc7828e531ad614545e686d30d3e12ac0c088071d8a376444f850d0f8a3f243568e0517a6147c7eb85d7036a2a8c6d18e431be614f408d88891e1a2c140de8c671a8e0af4195839902ea0c4c630813f03ae0a6c60c8d4b06be246c1f141c7979a22745c4844915c6071c3c08e24832f066c20440799c1219ac5e6889d15461ddc4aa8ad309522ae4726875b0b3a3b441748ac508660b3c02ac80f19ae07343808754809739fc7828e531ad614545e686d30d3e12ac7b580711fde0fe47e481f31be60b2c4038ec51bb2227c5e98fd700f212e478c86c31b46001c14080d11a7e2bc41748bcb1a7210ec70483e90a9e065c0388bcd00f203445e58da305022bc421d854f05d21ccc69683e91c121b0c73f8f051ca635ac28a86d30d3e12ac0f98df30596201c7628dd9113e3c6469f8d391b022bcc0038bd309723f5c1fc8fc91fde22747b58aa317160b844b4837f12fe022467781f717962bcc5e98161067a01544c9804b09fd07de702853d0236222478685131592109c1cf87d707620dac26a86a51fd2351c5728a7306be306464d86810c120aa45d541979eae145c2158cfd0f8a2dfc0de8d9f073e1f5c1d8836b09aa1a947f48d4703563d7c28988891b6e09c429e407980f2143c73f8f051ca635ac28a8bcd0da61a7c255807103e637cc16588071d8a376444f83f91f923fbc44e8f6b17a63f5c0cb8bd3179a22740b080d101c638241bb419789720e6c1378e051eae14f428b850d01a21f146c0811b1b46001c140888915e62bc41748f0d160a10ec704872307d206f44d8842b19b60e7c5bf86710cd219643eb8d9f0ca20ec41b584d50d4a3fa46a381ab1ebe0e641af8c9b032e1a2c0fb41f3954624dc378882b16622f0c18d866d0f0207ca137c39b0cd62274551873f140e2e2c63b840912d2340c13780f7052e34b46268d190ab909be5c786e70f0236843da8961126609bc23c8b23167e28fa143cad3063d038e077842b18e224e405c82810e46313a068c28115e2248203ccbcd1796034473f8d6b1afe2f2c53b807115a60c6c6f9868311120fe47e48fef1e0a394c28a8bcd0da61a7c25580e3100e3b146ec889f13fe3d5c286831717a62f2c4ff8079034e0fe40ba83130c9e2b543ac833f09821a2c7388286862f3e4c18b431f913a19fc5c7431b954624dc3788ecf012e0ba217dcfd717a63dac73f8fc91a8e0af4195851311120bec6db4317960a0b1a115cbd30cde2f2c19b8cdd17a626c411582d506aa0a74183c3f302710b6644e8b9b0ea6255432287411072203c44c88b711c50b565e58509073619bc0a680b710c21252166c5dd02250b1e5e98fd709721aaa15ecbd31fae12e43eb82ba855726c41e141b99546393c67980b7066e19bc6888cf1053a06e213ec683111109ce6d1820e84e309c4702426d968a07c449042538ef21ddc66841c7979a2a8c3358b2915c619cc0e3820f172a2e643738ad3107e098c4f48bcb0ed20b4c66b88ff0b56143c385886b10ce118c63e420f913a2e242248e2484072a2470f8a2683ff2dd474389ee83f710c432541f78cfa15720fac11b111107ce0fa81c70521079e39c81e68383138418d898e80e301c40e081f31252228c5cf8b6b10de31cc3018bcc83e707040f981c1154611141f7828083e711841838bca832f30644c0418f831e065c1d441d5979a1d2c474843c83831e5c5e941ab9ed6145c16a411b9ad6060461a8db71b2e365460c87e71b3d04464518929154616741b18894812f1ccc0ff4079936205844fd407180a601c403c407f908a2c5203cc05300f22b8c722407997a614cc32040718d2a0fe2035c4a10765017e18981751bbe0dc413b834d187e0a12025cbcb0a0a012c5258b6680ab2bbc5e5829300aa0ba423b88eb017201e2029c00502162f4a013c51f16310016002806b1892009c002806b00be10a4038846100a62ccc0d3811a80e301ac02f807115e621ba038c027000a11845e9806b034e0c4c02f842902ea193c0388b3312d6214456c858d04ea138403f4071800a01ac02f80538ee60ac40ea8e3300a5017e0358027000a11845e981750c9e147c2fa81ab0bae0c8c4ad89bb06ca01c46c5807f068e384427b805e80ff05d4166864f179a253c45683131346077404b826b00de0b1c03f80ab085612cc281875e815736d45e6407192a2094c212406b800a))) (q (q (ReplayFast.packedGroup 6 0x2bc41748de1052e1ccc6968201024e00c41fe849900ae1fd414240e39f2601c40f98fc91be6035c163853d1b0207d458240d780d20342030c147179a02040028c3b005a018407a81191795018673f8f051ca635ac28a802d179a1b4c34f84ab0102001461d82ed05a20bc416f80691fde3d5c5e980d717a617f4040800505e201a401682370d161a4c215850100c22dfc071806901a1038e61081451d22038a06bcf93154601c40f985751f9237cc16588071cea376444f850d058e2c1444480d700b6143c12c824f04ae068c08f807115462b4c70f82e916fe048c0df411f98422d9c01781bf15b62bcc09140f595a612bc16c406197960342017c061005d020600280f50482020401686bd179903d608f808100d200b45e9815b01ea1ad20adc081005a1af45e6411f810220f40168005046e2f2c4a88d848103001411a8080822b3a0c3048b331d5a1582040c081022a047c0998005010208fc08a811f17a6165c61c80f706160aaa099c02d14262f946818a55105d047e35a8bd2822b2f2c2cb8bcb00d20584002808117a60704280842b047a08fc49c8c3913620aac3378de3073627ec5fd804d18ae280c31a838509f61824146827b093605c40398215023d0206040811502332f340168b4917ae33540e941158102165c5e5408180d20204551857506ed035e6b582cb036e1d82040c0810a0210ac0e085171ed639fc7828e531ad614540168bcd0da61a7c25580691fde3d5c002823700e207cc7e48bd31fae37cc25c8b7f07360b2c4038e751bb2227c28687c501ae01a406840d79b020464702853d1b460a0408d8af305d222243998a1d07d2112c7868d2d1b3e336c45080d70732124433881150cd20d7c3288c0482332f4c07b81c1046e069c19e805b01c617f449580831d2208146a94081979601a40684079817231fa034c005046a001403c823d047e30e408c806901020bc4715815a810301e4002823d047e1c445e985d70a3e290a03cc11900d200b45e68a131a062d22034c1bd00d2143c2958aa3000a30e411e823f125e30dc388813302b501a6002802d023208ac17882df037a01e45e9851f0a1e071c4dd8069000a08dc08c81bd179a2f4c28f802d036a01e411582df05e2175c5518575038e17244dd80810736143c149803500ae0ba41f68b67049607fa040c2f505a236042878f9301222d84040844d03ba16340f681f680d301a469181fa8497194c663422b837a00b40da8bd30a3e175c5e6852b14820f3c35e8de880f300b45e985f30a3e0e6c03c41bd834a2f4c1cd851f0be604645e58079005904ce3bb813281530f3c054871083733dac28b81bc82b70c2c5b04133800a30e4185802d016e015c09988090fc627a208ccc6f17a503e619d832f02261d72054c083147100b60168d8900a500b6016805317ea014c054804f01f23274088caa316522b8c6d184f50aea20e4167843b054a25ec5f289bf0c8d03e60298bcb165209b2054c0a900a602d65518b291b462d140f88575087609bc14440a997a6014c637807195c63912016c053000a08dc11a8229179a2e6c5098006804b02a45b7400795c62dba002c071000e001405a892911462a8c3c180f5107a1af46528bd302322f340128bcb067619bc5cf8e4f005a0f245f7829d1bde0a2a07ac783154619ac451892914262a4455e8ab501f220f408c89431769009629a8ca5179614145e9883d179a02dc337886f1076141c5a28aff05d217646e880f7066e2ff41ed8825119623e414b8adf01ea01ec0c48877036600942618756816b00140298ae31c890016003822b000a1af41158005000e1e0c05a811117962f346fd81b917a502d6003822b000a1af4003822b000a1a640168bcd02b62f2c19b80b48457001c6c4415b82b6092a111cab90ed2335c5a184791cde2f7a0f3c7c50c5d03d6298825d025902a66548b72800f001c054822b009e11845e58325143a286c0298ae31652342a054c0f5045638ac5e581e7036a094c0038071045603d4509822300a602a41528a5117c9094e5e68a19194d03d600381e704a608ac551805317a609c47048077195603d2138cbcd0d6909be15289d117c9094e5e584610457001c029831303ce06d434c8c3d17962ca413641e7800e0fe402940b18d320cc2003c0070162079c76e8abb15461e043be8253088a1a641748bf30c5606344c5838103df267c25640b183de079c0038a1315462f4c2cb8a8717961424058822b052e229c39180b91196015c155422b80e22a8c00381ef03ce165c5e58a13150e03dc0a0822a81632a8c2cb8bcb14262a1c28482930dce20fc169870b119602c415541ef800e1df43c080711426079c3bb877902820ba4417822b14aa2f920f3c0071dba01c40038bcd17ae1e040a041d3979a2e6c44e8bd714262a8c3358b491a062bbc0a0850f152203dc16786e7157a2ad416986e30e16074c37e88e703cd074e0ea8bcd0522098c59181d283cf1f2421e41d3839a295c21e414185d22d22025c3911442316462b400780962f4c33781e7179602dc19b81d315463744003851f0282012c0e981e717a619bc00381b517960cdc3bc84048283393c679820119e2126c24b8d43186e1a6434483d702820c3c0bf858f0bd1001e5e580b7066e001c1408da3168a236c57882e9087638242a7814d11ee133468c80cf11f2) (ReplayFast.packedGroup 6 0x306c492822280db2f340d2806c80c32f2c0248061194a014c7664061800a0edc21584df139101260028bd302162f2c2308071000a01245e68bd306de08a40b489fb016101260388bd300fe00141b780d300c2012406740d38bb601dc529892681a32f2c3bb8955168a2b0c3f78d5d1ae21a743d28a24819f1f4c595882b17961ddc4aa8ae30cba11d421d8b3f16862ac4133859916f62e045ef84bb0e0e24d437b834f1182152a024cbd300c201fc0248071000a17cc1b786991a76004c29b8e0e80ff2f2c5718ad3041d01860308bd302160012030c07117a60014085807f000a01845e98bcd030e19bc2fa8041062608a43b382e70b822f8a030c07f00c200142c9804101232f2c4aa8ae30eee001460a8d711aba1a1c2198a1b152e1f7c3d28bb31a161b7451286530cf501fe1a8800502162f4a030cbd3132e0012016c36f0cfa0184016406d95c6358c5948aa300fe210c70640618a6e0182034c0050bb601042fa859306460f0434c84df08561f3c237815109ae28ac1458c090a0612dc10686231b5200ec12a8c3f18e901860c18231036100b661b86290509004628f8d2916fe0be471d4005805a0044002806104522f32030c9290f0634ca008c005046a0042018c91b086d00460028229002200b40408bcc802300441148004802300c4008800505e20b7c5e68bd300c20b140168b8b0e7e2ab40028237140e03441408da3098e1334205896917962bbc5c78de10e5634b424f88f7197e033c4bf806d0dda2932030c02d002200c400282370d32015a018c005045200c4030802d1eae004400282ed05a20bc416f8e7f0d863c647828d6b0a2a2f3472986d30d3e12ac3e0850d085237cc16588071cea376467e803107f23f245a28fef005a2f4c1638f930856131c55180d10502368c5e58aef15e20ba46f0873307d234b447b8cbf024e1d7c376870b07da0aa40b8829107c61e2c12689de80c3038c5e9806100221a647c9802d0a3e2a8c2ba84a51b022f2c00282ed05e208dc0488da303ee37cc17480d70ffa286c2a782270b8607b4672406180221a640884011800a0184008802d046e2aec2048da3135a0ba2008c0050452001411b802d0062018403480d317962f4c1fc8fc90d863c6473f8f051ad614542838df30596201c3ce84ab0f8239d46ec8d3f1a722f343698e5300ae14146c08fef1ed62e2c39f8aad04b2094412b823104663acc702853d0236222478685131592109c1cf8a070812368c5c7838712d22bcc3be872b1a5a2b941708adf14e60dfc4bf8011036635146218b1b18b633bc42486af0682052a069c9ff00c101a60168005046e018402b8b8b0e7e01a411e823f01a601844ff40d39796281c5e98505016e204455682e11d2a0dfc00881430a3e3b02034c069000a08dc0168061179a19ac5c58aad140e10246d18b7312ee25b42058aef16162e3c5cc8de111c21cac54888d3119e104c55b8887069d01a60d3802d000a08dc030805713fe270c5e5406180c20abc03080691c120dda034c0ef006235ac03080911be60b2c0348f93123611846c08bcb005a04446d180d31c1238143fe8a1b109e2712077c229000901a6071806108c236045e58f93005a2f340488df300d2035a071c2290009035e0188f571cfe35ac28a82cb100e39d46ec8cfd0372145c7b586c31e323c14729802d179a1b4c34f84ab0f8214343e28c67075a3f5c5e98fc90972147c6a387cd13760aec36481050655034e7ab8e7f0a2a201c73a8dd919fa06e428b8f6b0d863c64782879d09561f0428687c518ce0eb417d4097968a2aec6d18edd0efa28fc1748853131607bc5084061800a08a40168bcd00c202065098bd702821e04533406387c6352a030c06104520012030c0971fde02047e480311eae39fc6b580611be60b2c28a88071cea376467e8bcd00c614143618f191e0a1e7425587c10a1a10ac28b8f6b005a368c1408bd31fae0ba45bf84b903ce0fa47af8d9f0a2622246db853d1d66381204bc08100c2175c0da80630a0a10ac5e98b7f0a3e04fa040cbcd005a01a6571827280c72f2c5698031005a2a8c74f8beb0eee09b449089a702f606344f487fd0c2d018601689370de22a8c04b83ba806300c4002802d0d7a08a45e64031800a08a4018405b815a1052018cbd3000a08d4018404797f60132018c005046e00b40188057008e00b45e6866b000a08dc0188409140e31dc5778af112da2e646f087b1168a368c4ea8ab7171e0ce439588cf11a621c44398b09110e104a023c061179603dc0028237005a00c45e6850117160e6c0d385fd01de0cf402d842b008e398c034868b0d26051474880f1081e018c66580d301fe27bc5b98a5f141e2bcc174839512e101a60308bcb034e270a030c02d00620a1c5e6405784721022018c081000a0bd40408005187600c4099800501020bc402b803117a608fc15582df0b2e0c2a02bc081000a30ec0168031179a03d408c8bca806300c4040800500d22f4c35a8bcb02c22f4c1cd866f047e08f417682f10d1610ac2808de3055624e46418a5909f6013424d828d04f61e44304857f02e2084c36c40319eae39fc7828d6b0a2a01840c088070f3a12ac73a8dd9113e14347028081000a30ec0348fef005a038c5e980690102001417880d7179610ac2808b7f13620e6c16f802d1546368c1408af315de)) (q (ReplayFast.packedGroup 6 0x3d5a02acbcd0d7a2f345e9889d1fae000c0208b450d863c6470286d31ca6002c28b8f6b1e0a3e4c73f84ab0f8201547e4851f0f1a04fc0188ec51bb234fc06986ad00b626ec2eb8aa3032e15d46d18f571c8633f46f981b916fa319c6a382bd18563dcc08689890f7235d446e891b0e3a396c630829b00c5016e75e8bd280ab2f345e98b4515c61da441f8ebd041d01065e686bd17a6015425c839b179a22747e480410a1e3c140018e050da6394c0058e7f0956145c7b58f931fae016c0508d810df203bc73a8dd9113e02a418c80ad0ce231dc7ab8e0b0d5a038c63381b9160a1ee433e817501da2dfc07d8d031aed03b60768af30ed63b3c06d40ed8df2193c70284291be637c46ba88dd102e331a056c05b015a2bcc14040ad8082143c1cd8c57016602b40018f051ca62f343698e7f00aa3f2444e84b91fae016c0508d811c0a03bc37c8e751bb202a400584ab113e145c7b58f9300ae3d5c70586ad01c6319c0dc8b050f72193c0768433085a340c5fd8ecf1d8e04a2076cc57015a1be47028a2116aa35d46f88df30851036e76382608153016c1f78280814303b43388bcd12aa227462b80b9154619ac3bb8ad3080615d455c859d1da22b1417482cf0e42335c0e681fc80b72f3444e80550082143c06e80a101b6010402d867101d9016e28f839b0be61fe4278850f01ba15f462b805b02462ee40598121045a16245b0808307ae0c4405488e481b703d43388aa30aea036c2198d03199d036e2eb80db0a3e26ec338850f16fe368c28f889d0a1e0ba468b8cc119ee04dc02880d881eb147c1cd85f30ff213c428780dd00b6048c5dc813700a21624098832f01522502076cbcd12aa2b4c2018ed10f961cb2054c113145a0472050c5f30a56147c2178663163e1a540508415045a091a02ac041179a2ca42248071113a2b8c5c48c991d0e2f4c680805501da03fc685405597a617cc28780dd0d2a1db429980a1166a08b411740419cfe2f345e58bd300821124038889d15c604645c480a915a63892020c39b1e0a000c7028bcd0da6394c00584ab1afe03bc37c8e751bb2227c5e585171ed63e4c7e484b902323d5c70586ad01ea3f5c0208bcb179a22741cd89550be6147c551866b0eee2b4c20184a90aea3b4470f8ab9158a0ba441c80548083038c63381b9160a1ee404c8115179a22744aa8f05105220ac59886df1d9e0c745a58c1115e60ba408d8d3f0e5e010208acdf31be235d470b8e1911ba205c10d822107da2a8c3bb81150cd2080a0a1c8291cc2390a07acbcb023203d4054c63d0a42198c217839b0d2a1db42f9852b0c66202c12382491a3a02a40738529009a12d209fcca301dd016e5e9851f0a1e0e6c2f9880b00b6315a03ccc7d00f204c2099cad1060104b65e58ac31825049e18c8a7104c237a2079c199032a06444aa80f282472f4c2f986be823f08d4398411d88423802018ce050df235340188d8082372f4c5e688d910fa19c42c885868233281c6de41159546393470f8a27097e196451641119bc21b42082ce35050903fe0ae88a71c4903ee0568e7881e30d743ea40ef81e20d72071cd470f9a038c07782a081ef0cec4a888da81eb1ddc60a8b6b050103ce47f8291101a238a007c017035e003a078c6f91d961e12077cfe9080d038e7f783b081af1f0c3d140d39a721f12067cdb70d8902d63298b030ab502c61bc8114813b0b545e940918d160702043c23d1ba10026566800880ff229c3914069893a0562008c01117a601a411a85b280db2d0c177406980221a5434b82af05022bbc5788b6b1bc22a8c54340619b661252029caa301f5013e37086f505a5012e70b8e19043618ea020c6051bd900ce359844f057d00b65c5889d010d004600882af000a00b40858bd2805b01c40168005013900b6008859717950046008800517a6042a013c885119900460388027000a2f4c008809d005a014c503819703362efc2a78237113a345c3bc83db179a19c435a80b7066e0a740258060805b2f4c0088027005a2e1c5038ae3193e1bac5e686b5009d00b60028027013a00445c38a0715c6327c2058a6d179a37042a78a6f051219c405b8c5712fa0e744014027979627fc008c02700a62fd40088027009e01045e9802d0009009e019802717e900ce5e9810b0009009e0208bd300661af40134033800a00cc1b78bcd016e0cdc688866f009601a400288ab029101a633e828480672f3433782290539009e0028bd3008200cc28f85d506fa0dbc33e80270c9e308c0b68ad102e609a4132825f04ae29c445580f3191a128c1848689128100ce002804117a60dbc019811d179901865a28c5711f20e744ec8d9b178a34ac0964033913a03b45718449041e378441f86a880232f4c008800502150046038800517a60dbc0208011006600441a88052806700cc493807680232f4c02086b5179a2274002809d00220014020809d0169004601980490a3e17541be801108661f8442f89bc802317541be85e7077217cc287839b16fe00441ea8d6c8093368c70482e8808301845e5804917a601fc024806d00a63b340028bd300922f2c3ba8c6900c201b4027859300a60104034809080ff2f3474d807f11462b7203fcbcd009e08a41d0406d979622b456e406180c201245e58ca500a61dd4036804917963294029806105ae2b8c41e8775115a) (ReplayFast.packedGroup 6 0xaa418c80eb09c62f4c1cd80ab17960204005805909c602945e6804f14263144065865319e9020603f808f1d622a7a03fcbd3073602445ac83c7079a10ac280831901d624e43b58bfb06c2020c040830300fe04f407c40ab979a22744aa80ad11b20bdc3388d92814b002c02c80ba81032f4c1cd831906c20c0c4958083068201b2027c081009e1af45e6406d927e01fc5ee404f815610cc00580590a020c640758a0709c62d641e683c717a60e6c4ba8091014a02c4055804f0016016450e8e5500da0a02058c67d1795029649c876b17f60d8414c8303010610ec49f807f15a62f2c4958341014902ae0408bcd0d7a002c02c804f0a0202045e6889d063203ac271842b16b20f341e38bd301220e6c055805900162d641e383cd01d602c402c804f0016395414b806d050102c65fd8cba81572f2c5bf805517f60d8449c876b060624ac0418341127e01fc052c11317ba3804210841b07d61fd202acbcb073639541fc80910856140418c80eb052e2e940fd87eb093619c433488c70ca2242c57782e9059e0294771805480ff2f4c2f68589088d01b656982e8809f002c2158081001601645098bcd113a27c45a48aef15e22f4c63780a9179617ec02782cf0ea201fa027cbcd16922bc4577806d113a2e6c0ea89f1170a2a8c5eb8de1152205040278a57156a1b9c148843d1d02098a052c08f17961424271810f15462fa4373803d0e16029405840a9979a01b45c2889d12aa27e40558e07039a22e459f8b23142a28fa040c0590176002a02ccbd300161e5c02c86bd01a501660718319001603ac02c884106060d0428c882b1256034c7458839107e22745a2843b01022fe45e9809101520a04215850515e60ba45bf80b317161cdc4b48a211a5a05d432781030bba268a059c00b00b220ac07180eb06322104282842b140a02442718303068224ac2338099018e12fc16681268153227437e80a8810320fc41c843b001603ac420889d168a0c645888645041e2f4c21585050bae281468a80fa80b3038c069889d168a0c6400580eb09c610ac28280ed010217645e9811501c6002c28280eb0632000c5a280d309c603b4040842b113a03dc5e985d90122206c0da89a512560d046d1878700b2141421582970e662044696816b0ebe125c708405985d203ec21d8299101e1c84408887102ee02cc02c8e10822b2c5c1408df715e203d407f803d026e026408740ff8bd62dfc697861d191903ee2e285eb0a0a10ac5bf88c710be273c5108d2900aa268c0ec80d914e903de5a2800b01d6034c040833b134a2c5c1408b23165a2bbc57880f5128e255c44e86b905062a546f085bc81eb29fc54189dd087503b6571865e81c7034c5e580e312aa2b0c38389af01da03ce68a8bca81c7034c5e58003168a2b0c60689e501c503b612181d1059d038e5e5870712aa2d140c9863681a72f341148bcd0632002c07580d301e6038c00580eb000623445e68b451b62062407680e300062d1400580eb11a20f62079cbcb0e2a14140d781b3069a33245b240ed866e189c5e940e38006002c0758bcd11a22f645a280d31cee0c641828bcb067623bc3838211158602144d78c0d06c2096c0008b1317a62bc41ab40d381a62f345e58ca10015036e5a2821108a1034e00580eb000623445e68b4506321c1c56580f70422139460389231316036c45180d30e2a06d443784bd15e224644d3851b11aa0e2206dc003168a1c1c00580eb11a203dc1088acb09ca2f640c740d39596000c5a2878301f9032e44e88e70552002c07586fd015a2e6c19d8bcb087a14243f640bb801a2d62054c89d015102b65cd889d0ea603ca054cb9b03aa363a01cc69b0072045c087400b8152002c71e86a0815302a416286a1001502a65e98ebd001602ec05680a90336281c5c58bcb15621b2c5e640bb858a1a82056c6a1001502a60548a07055902a6350800a81432f4c7eb84b901c501ce0658a9d0ae901c65d2813280c728f4144405b9ca635d202cc70b0e0e016463e4053814e01ca018c6091cc9002e0058ec300c600c40058bd300a638ac02d40638016284c6818be514aa345a02dc0710c7a148418c8bcb01ba0cdc1228c871b221a3434283730ac2053c04b850f0175014e0058031179a01b45cd889d142619ac1f780530f422f943cd862b16f22ad459186bb039a251c39481c910ba215c589405797fe1052018c00b1c5600c43658bca80ab04dc09a8e8280632f340058a1300aa2f5455f83bd0f261e24018814080ab002c5e68a13179603740188d03169100c634a811e8017002c0248280801700c40058bd30cde180c2538bcb01ba0cdc05b8ba100aa147c4dd80570f06107202bcbd30a3e13c405b833701ba06d4337808518c629ac34885c90b720efc1e18035056a09e46bd8dce80ab2d145948ae3171236240f8865f14d620fc11b8e24806300c4024828080830c645e98bff02e22bcc06d876a80631af4001803100162f4c33786cb168a2f2c4aa8d9b0fde0e740208e770b7217042be8295051e29aa020cbcb15862d143c98cb9107e03f2018c1a500172f3444e8041000638145e68e53168a01542148df305d600c41ae8e7500161af473f400b97a601c425c8fc91fae1b0c78c8f051c0a1b4c00587ad0f82145c7b58f931bb234fc06986ad00ae0fbc140405781c6319c0dc8cfd00ae)))) (q (q (ReplayFast.packedGroup 6 0xfc0198af1124100fe5e58a45007e014409b813101b20b9416f828500b6361c2ee818901f100fe5e58a450856138c4ba8047179a2f4c1cd87f913620c6428080eb0c12111c0c4803f153e0fb4047875d17f60a1419d894d01060c2201fc18917960e6c2f581790bba2cdc07c8ac68067008c005804f0d320a02011c00b0856138c02786970d32000c28083f912ea2f4c4d886930d1603ac01985ed004600cc5a5800b0856138c02786970d32000c4ba8bd31362012c0758af30ae637dc2e3883f107219145e6808507860104447803e804701340308033001610ac271804f0d2e1a640018975009a008a030cbcd17962274522806117962f3409b8051026204ac09780d905ca0b7c05c82851ce61032030c0610cb211ec2438579097e2a8404782e505be361c1424061979a2f4c5a5860912de018432989f480c3331c7418179166609fc142404d97a626c41cd80eb0cde02141e182dd111e2fec01fc1e5009a0c1a019c00b009e1a5c0018033013a2f3401f8af3015d00fe005804f00061a64271850108560fe4019809d179a2e6c0258bcb148a25d45e989b106320e6c349868b01d61fe401f847b090e12fc0478bfb050a016c2ee8b37154204bc16f832f00a2058c7098b070271016e142816b15b2343a019c00b009e1a5c34c8003009600cc5798ec700b6008a019c00b0856138c0278697000625d40238bcd030a00ca02dcbd31362138c18c839b01d619bc04283c310c2223c5fd8261009a150a023cbd3136203ac3378087010a0f0c02b8939008d012e027800b0d32141a01fcbcb0016000c2808bd30736013c349868b01d628dc2be8587082a06240a7805100f100264d8800880672b4c25786448047284c5e68185113a2d244fa8aef0151002652280808007000c004883f107210ea004c00b009e1a645a2800316262c5c57880f48007002c027869917a6002444e8023007e2f2c0198043008a00f40018b8b0f2a25a45798aef0a0a2d145fc8bd308563b5469780a505522ccc16788f107d20f8a001c00b009e1a5c34c80030a0e00cc0218f05006e00f4702803f1b021be40788df31be203bc0118bcb0a0a3dac004889d0da62d145fc8fc90d863c645e986930d163d5c2158517014a20f473f80610956126c24b87c10096382c0678dd919fa06e41cf80a1035604342688989077e1ee4040805a814b37dc2ec80fe8067008c005803f179614140278009113a1a642838319168a2fe45e986930d1603ac271842b014a2e2c3ca873f12d22bcc57780ab10820b3c45f80331a5a1d7a055cbcb14422bcc18c85d90bd60f7404c810e814b002c02786990a0e0c64349868b014a210445f806100d20874089821507d90296011800b0856138c01f804f0d322f2c2828009113a0c645a28bf917a603ac6fb85d901fe04dc04c810e80c3002c21584e3013212fa01fc003168a00243f780230016013c34c8061007d025e5698d06807f008c005842b168a0024027889d0d322f4c01f8037012e2bcc6fb861f0ed6231c41f80f3052e11a43f58853073a1f4204bc00b009e1a6401f803d168a2fe4011842b001222745e980f30a0a03fc5998d79147d00fe005804f0d322d1421584e312ea002444e850706321a4c345803f15e6171c30f8c01117e2ea45a781d70516151c10e8470807f008c005842b009e002444e86990a0e0c645a28bf917a61a4c34580f30a0a00fc420883f117e00cc6bc885305d2231c42f8ba70fa22e8a01fcb4516262b4c6bc82e8806701a410e81130bba03fa011c00b009e1a6404b40098016013c34c850706322f4c0758bcd010e19bc0048033108220f40118009009e002c34b803f08161a64030402397962ff419b80b70a0a0c2411f8adf006e008c45f8e1507b901860848aef050100ce0048bd3179a19bc005804f0d322d1428380eb0bb200cc005804f0d2e1a6401f840b0d6e2bbc0844033979605345fe8337016e141409a8023051605c414e8e1505da076a011cbd30cde0e4424584988013002c0278697007e2e2c5e686990a0e2f4c349868b01d625140048841107e22945b98a5b1b06008c5e5813517f9002601f800b009e000c5e68699168a2fe45e980eb1bee2c5c2ec800917962ff409a85eb00c100265968b2317162d1438380091596248c1f2848513ce267c36383af01b608944a58032807f002c02786990a0e00fc42084e3085625d4345869317a6008c41c892080472f3433780eb17962ff40308337016e008c0b8817f1c2a076c14f85dd056d00fe00584e3179a013c34c8b4517f22f4c6fb85d90bd610ac4ba8061007e002c0278699168a12bc589403f807e00f409c828b13da0e444878790807f002c5e98bcd009e1a645a284e3085625d403080850a0e021c268831915860efc6068bfb13da22fc5e4803f027101863378bcb029a02dc282806080ff2c5c03f884b191221da02fc5e302ea017c35882170c610246005804f0d2e31da040c439078501fe41582e310e901565998b3104c1013e02a8235009d016636c832f1009015602785b317a5013e0528055179a01640278bd30736310444e894d11b219c400582f70172296202ac091009e02040528bcd18a6203444e800b00b2281c5e98bcb00aa01fa048c04f010202945e6889d0006255417b874d171e20fc37f82111689020602780a5179a203444e800b00b2) (q (ReplayFast.packedGroup 6 0x6e019860d007200445e9851f00ae00b400d8671004e170c2308bcb10d20cf41ee8233176d009e01c80d1004e00e400880330bae2f4c5cd802d00b6015c00d8671007e0d9463080470cfa01641ee837f09e6315201fc1b50d420f1471e8de8804f00e4019801100ae009c0da80030e8608cc0a18ce6804f2f2c33e81750bae06d418a82851dae00dc01381e08073175c5e9851f00b6015c01681b500222e6c338803f002205d40da831507a60f442dd8041069a3a3c0288bcb129e00e441e8b450bae00446328d6f031226a401e821f03c100fe6ce85cd169600fc5e587ef124100e62eb8bd30a3e00445f385c3175900ce01c842b0022138c04c801b001632540308045008600f401983ed0c9e11b2030cbd300222e6c0da802d00b600e4338803f17962b0c04c831509c6312c3f1884d0eee2cea01ccae3002200b45e98b2900c2018c0da8a1b12f60a945f289bf19862e7c01c40639c12342a030c4611795016e02b801101d603743038bcb000227845618ae116c618345948d0a80af004400182310e85009e1428bc903521c2c5a2882b004d00b601685b10022000c18a8bd30132015c5e5867d00b600445e98b9b00ae19c45e58351008d016e3068c6100963b5c1bf8b310cf1016601e803707da041202bc69908c101464938b8c805b17042d881b500222f4c4cc836f005a181c1a887b2805b00442778671003616e42e0804300a200b40498315012a043c5e587e315861ddc3838b4c80a3004434c81b5062a2f4c04c836f09de01447588e3880a316c400889e101ba181c50d8a1d17960a643d98707047500b65e9828b072218242c3401b97a6007c00d802d06a20142029c5ad0b52111a028c011000605bc0da83150ce20144601801102de06d418a8bd300ae342404d85ad0b52077c51b803700a5015e008823302de06d418a8bd300ae06d400883150b5a16a44a9858510da249a02bc26103ba31d449380c118f5014e1cb892680a3029c04f80c30b5a16a42c2404f817e09aa026c13b09d6043a023c003013206d418a80770c9e1c7451a85d702ea249c135803d1c6a040433a403989de037404c8315008e00e4267404b84623592023c0dd062a0dbc493807080830f4c1e8892710220d340468bba807f10ac27180990d3203ac18a867d0a0a22344088537038608c40b28eb11a5100264c48dc301ae1ab400480a080672ca440a8a1f130900b63278e268047183476b401980222f4c58a8a23035a264c4b9400b802202640088003064208d44b1400998ce06e2001c02300960c64005800317a60e6c02786970d261a2c34c80eb09c626c4004803d00322d2c0208af3009a2f34044802d08b21194641810f0af2054c0aa806c8033012c004800317a6002c027869913620064579804116890066004803d0032002c027869709c6000c280842b00462e2c18c8bd307361a4c34580eb008e2f3444e803317a619c44f7858708be053c0874033940e2dca004c00b009e1a5c34c80030a0210ac1fc80231716012c5e9839b00662d2c00480330016013c34c800308560fe40118bd300a62bcc2b98ec7007e0144501405380662d2c005804f0d2e1a6400180231716012c5e9804d179a022444e802d08b2320c680896915de283c569885280132f2c5228009179a022444e802d188e11645bf805b19063a0c4b48b33141e28fa026cbd31bc60132019c00b009e1a5c001842b00462e2c5e9839b00662f2c04e8a45179a2274016805315e60e8c3b540538016013c34b80030a0210ac5e980331796008c04e8bcd005a2dfc304889d0736161c3388c768067002c02786990006140421583f900462e2c5e9839b00662bcc763803f00a62f4c1cd866f10c21552029cbcd113a3adc02889ee8067002c0278697000610ac0118b8b17a600cc5e6889d005a014c7168d0112d22bc45698aa880a7002c0018033179a22745e9839b004618242c386710121014622e845919260fb201fc00317a6002c02786971362008c5008c530816345c5e68a5b010a0f0c4ae829300c500ce5e9866f1bc6015a011c04b0632002c001850117a60e6c02786930d1603ac271842b004600cc0298bcb148a016c01f803d00a204dc03082e5065100fe005804f0d161a4c5e980030066014c02c805300062f4c5e5800b009629140198b4b009e1a641fc89b1063217ac5998a3f162e0a5c420803f001e0a1202ccbcb0bda10ac271897501d60a2c09c8d9908360fcc321805880b715cc770405380662d2c011800317a6002c027869909c626c402583190d261a2c029803d008201845fd829712bd014e0018bd3006617b45a58023001610ac271804f0a0225d4025831907361a4c345860900b62bcc2b985770b8e3b1c501849307da01a40b8805280b7002c02786970d32138c001850108560fe44ba8bd300662d2c4d8804b06320e6c0268bcd113a016c0058003009e1a64271842b07f225d4019804d179a2f4c5a585eb166628fc3998a4880b7331c54f83ed0272194c04789ef07e60fac5b98bfb03ca016c50e8df480c3140401788bf043a08640328c830572196436c4041807a138c18c80eb1d8e2c4c420802f15b20764087816b011e347a01fc09b02f21a9c45f4033807e2bcc019403f8046002c21584e3009e1a64001850107f225d45e989b100960c641cd86930d1603ac0238bcd113a) (ReplayFast.packedGroup 6 0x2f34004802f02ea281c01c860900aa194c6a48af300fa00bc0ba8a071bca2f34004801117c2069c1908ad500aa194c6a48af30072182402e8553019a01b40ee405d805e00440ba8a071bca2f340048be1034e0c8456a882d00aa194c6a48af300ce011401c8609065a1a4c02e8b330bba0e44478839313da01aa03ec08f02fa2144774844680cf05d400880390c12069c1908ad500ae22fc1c8806c80ab004407581a70642019c02a876b09a207a202ac175002200e4304802f004e15841bf8055153236ea02ac1a700220c840ba8057117e03340364033805e01a45778af1021100be025800c805b20f420f402780222ccc4b580550c110036013800d002208d43a14027802205d43278027012200cc04c80890642006c0008011005a38241678c791689009e551864f02ea0044048890d006e0c8404c800301ce01440d9809509c6392c53c810f06fe0dec03e89b318aa33140178026812b00440ba8051052618ac5788aef08760442048c42b0022000c3a18229179a002411b84331a06333a038c071162d009e013828a807f36240488011107a2d142ec8175011600fa048c429000e38243308e4280f706d420b4019862a006203cca07000601ea034c23500d101d603a80788037000c00d408f862a261a011c0230021012e025801080b71a2c02d408b862a0982044c00312f1021e569838d051102065688eba8007000c00840678022000c1198e2880bf0db43054057903e0a9a02ac03d18510106008800d046a1d0a007c011062a0044420882b082d003600180108017141472c40078022003439e81b500ae03ac34c8bcd112600240038a8316de2bc45778de0800f2f4c0068011000e10cc53f8a07143628740da8ebb046208cc408869901d6281428184e3111a320472a809916b60cec40e8c47010211b443d8067093631d42e889da800f003400881b51d7608c4119881100ae1cf45e680090d3203ac4498b5b06760c544e6800716e62dbc48586531afa2bc4577895b0bae05d41938c6f0b12162c2e6855900be0494495894109ba13e460e80c91d1e00dc01a800b1c4d00365e98c6f001a2f2c4a8878f168a01040068bcb00aa25443c7812d1aba0664007404197961c1c5618c0f13b2096c0e5400d88560044271800d0d322232007c951168a20f40d0400d810e3a64008800d179a2534456800917a61b040c480410a6e003a043cbd31bf6015c6c4801109960f4c0438a070065021e0068bcd002222b40048087179602e426584c516e6194c28f83d107a6249c02080890a3e0f441e989270082256c2b781b08113256c0d885710911021e26583d3002200cc62440679796138c42c808700cd0156008808900aa2f340728ae6810b037c75840558022015404480850065015602a8bcb0f1e38c202aca0700ae015404480110d320d6c1e88d7c8113004473d83d301162f2c3c7885914161c2c5a680888117298c5e6408989c6021e0748037064202646ea4085802210cc26584cd088235f402a8a631799020e04685b681032f2c3838315036a1cc473b884d046e2f344f1800903f101fe001806916ee194c21f407b80d20bcc5bb40778db601dc135407980f62c3c36d80778ca608dc5b940719bee25aa032c23500c9012e04c800306261834327804b12f23b5a032c23704520194012406d83c607ac2c14069846e08a4316806580122f32030c00900c1018e18a841880c311dc5b9405f97962b0c5e589f9168a03f202dc4e9059101665e6880d05661d5202bc79717a501560048e2080a30c5402a404f80121042024ca070559011e04f808b04d5010e0018010804f028c027401b924e2194142401981ba01c2005c0dd0545002600d85071736006c0048b570501002664a8009086610ac6818e8680130044001805102ea026418a864f04d62f4c0858f050086009c0d38047104208a4729823304622e6c005801b1be638fc33880571e32006417580e1154e1e743d686c30022138c7c9820711ea37e444f80090f7239fc024886e80330064008800302ea026418a864f04d62f4c3388af316c62bc457789e100b225d424e8b0f00de0424293815680332ac4503883108ce25d47178b9d0a7e006202cc0110c9e069c18a8bd3103e261c45f8639006e00b202bc011062a2f4c16d8dbf02fa261a028cb9b00362fd2023cc950016009c338804700362e6c5ab8280808f004432785c31c3a2bcc5b840438022000c3a14039807a082c15340099f9234fc7b58008804f006c5cd828100862d8c5798bd3004e011c1b8801101d62d1400d8c951056014402b829702ba2fec4fb8885119a0ccc01c8401001e0cec4ce405790562d14174807f033e2f1a021cae316c62bcc0088175004e178c0218bd3008e0dc40758b45062a325420b82771ad209844208bfb00720d3404687050e4a23345e5895500bd014657f8c68808f009c00d8011058a1a82013c01b1736009c0248280804f009c5e5801101d6006c2838003062a05d402b80110036009c02380eb179620fc5cd8505062a2f4c338828116120ba41f484130552014202bc09909c610ac327826b1d6209d401980bf03662592028c09909c610ac7588d28808f006c283801107f205d45a283150bb2098401fc01117a600b463040398006249c755402d800600b2019c0031c9600b63a18373124d009e5a287ef1241))) (q (q (ReplayFast.packedGroup 5 0x4c162800a8033006400880030e85006600580690032002c0348aef15e22f3400d8009046e0b7c4858011179a002400d803d0ca6002c0248bd301ba0c54282808716be02642718085198d0066039800a802f004c005801b179a012400b80130a0d005e017802717a5005600880dd0a0a0d3400e80150375004e009800b003200840cd842480271414008803f0026005c00c83c109ce1a6406e834d09ad0086008831500f50076008892701060a1200cc00700160044532879f1c12006c5378bcd0012006400d8bcd0012015c59882fd08ed0066681871d020e017a00bc007001600440e28a35052629943be8e428017004418a8003001608dc0ba8ab28017006c0058bcd0012003401b86991a05002e008800d01ba00fc010842d003208dc5e683150cfa2b4474584cf002e1f84005801d07ba2a8c019801b0012242c0118025002213c43f0809901ba006c18a8bcd001200ac01480410eb604bc02680b908fe12045e986c112822d02012c03505160a6c6bd86f100b22cc42b34021801a006c5e6800900c6008402580250c190086008867d002e003406e803f00162b446578019052608dc01040639546006c0208063077e2f4a031c01101ba19f400b800b001a00fc00e8aa315a232bc01a828b17a611145bf404b802200fc06e8315046e172c1804021979a006c0048e0900ad002e008800d1022002a00bc011001a00fc00b8231003100760068021003a396c5e940338d420042009c0110026005c11880808037006c503800d0096287450d8ae3059e2d143b4401b8066018c0088a070c9e19f404c800d062a006c50e815f1c85006e21d82930c1a006a019ca1d179620a4721402f806600ba031cae3061901061ac8505151d008e21887bd004500fe3c1803e805f00bc5e94033808200ca030c04100f1017e020807e80bb010403040578082317202ac04100ed013e0208096804b0104012404980821e9a021c041193d00f60208b7280770104558403980822dca01bc04116dd001601b803b000900ce0068ae3170e013a018c011007a00c46dd402380460032017c0270f0600fa013c0410022010c01781750072069c1908a0700662f2c523806301ba2bb45e6800900aa1a2c01380210126082402482c109f2142c70985dd1739009e0178175140e08dc0048b730ca601a45798011179600e430480b5004e249c26881a880ab00bc0d3801100662f2c0318069140e2bc45778de10189009e0ba80110072009c017805f00ae2ab46dd40498086024c03a807700de2fda019c02f009237945e68009002200bc0ba8321006601e45778af1021100ce0088033034e0c8456a8be11bca) (ReplayFast.packedGroup 4 0x2a645328bcd00862f4c2c7863912d60dfc3cf89b28027002c5e6800500862f4c2c781730036002401c80370ca62bcc5e88ced016a2ccc5328a991366067402b81cf087a0044001831505860262002c0070016005c0b78b4517a6163c00c80110016005400b8a9917a6210441f800500260264008800302de007c00d8315179a002402a805f017e2bbc58488bf00ba194c01840198bb237dc22640058022000c005816f00360c545e68009000a22fc05f80550131005e0218bcc802b001c28340138022006c5e6800915e61dac046805e8017004c28380110026006400e81750042022c00b800b1ad20052005c013168a002c42982cf1a19005e008818b02ce00045778c33124e2b3c656400b802203740058013002e006400e802100462f3400d804902ea022c5e98b45062a00240bd829702ba22c43b5805d006e194c50b8d37161201c402d80d5004a004406a83dd0a0a05d404580dd062a06bc5fd834d018e3204084894116be04c469a828a804b3a2c517801102ea0c544d1829b07c62ab4489402380222f3400d8175083e18ac420883f15e628cc02e80451a6e2a6473340218022006c5e68013003a3b1c5778b450bb220fc02e801901ba2ccc0168841099e0d044958a3f0bc217745e98505179a002c518842b022634b4642875e803b)) (q (ReplayFast.packedGroup 3 0x1c00680051796006c0008b5d009d00065e98001001e001c0054001979a22bc003800d000a2f2c0008086801f00440038bcd001a006c0028bcb000608dc7148653009d002e0088bcd003600ec329800d062a0024462862b16662fec0ba860100c2022c3048d1a800b0044005801b00060c545e68009000a003404c8bd30c9e2d1c05e804700ca242c0298cec800b2f34002801b0016010c5e98013001e194c039803a801f388c579851f001e1ada009c011002608dc5e9800b00062f340b9801b062a005457985250a46147c01d8653168e023414280510c55005600a8653000a2f3400d80730075005600880050016) (ReplayFast.packedGroup 1 0x2004418a8003013208a46ab4001800200145e5801b15461d6a000c007179a002400d8001006e2bc40028bcb001a2bbc0434001979a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40808400800a40000008000200000000000002000a000000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40808400800a40000008000200000000000002000a000000820200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40808400800a40000008000200000000000002000a000000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 85, 87, 101, 157, 175, 202, 205, 207, 219, 230, 235, 243, 250] 0x40808400800a40000008000200000000000002000a000000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
