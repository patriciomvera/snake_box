import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x13a2340e80d)) (.fork (leaf 0xc217c2d84f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1035ff3fc)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xcdd94242)) (leaf 0xfe1ec3986b)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x137e684ce)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da3ac668cb)) (leaf 0xe21bc3384f)) (.fork (.fork (leaf 0x1021041f831) (leaf 0x11b62f26e)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xe7dc8250)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x14785e)) (leaf 0x1e23bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xa213c2684b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x2b7))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x110619268)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xdcdb224a)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1438d6)) (leaf 0x1be36c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x11d88a)) (leaf 0x1e83b0740e618829032)) (.fork (.fork (leaf 0xd216424809) (leaf 0x12a64d276)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x12d8aa)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1626bd578)) (leaf 0x10ea1b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 23 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 8 4 (by decide))⟩,(up h 61 [63, 57, 53] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 38 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 55 [56, 51, 39] (by decide))⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 30 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 27 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 12 6 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 57 [58, 59, 61, 49, 41, 25] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 34 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 50 7 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14227c1081f)) (.fork (leaf 0xe619c31823) (leaf 0x15587a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x10a60d418)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xd5da4246)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x13d673282)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xb5d64234)) (leaf 0x1021c436869)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12363f272)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xeedd63aa)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x15b6af292)) (leaf 0x3e87b0f41e638859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2b44e88d)) (leaf 0x1d61bc3582b)) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11562326a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xe2dbe24e)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xe615429813) (leaf 0x149e8c288)) (leaf 0x1da3ac658ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0xc658523e)) (leaf 0xee1cc2b837)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x132e5e27c)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xfe5f525e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x14e8ec)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 25 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 10 6 (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 40 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 56 [54, 52, 64] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 32 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 17 7 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 48 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 53 [55, 21, 117] (by decide))⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 28 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 14 4 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 43 7 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 6 3 (by decide))⟩,(up h 59 [57, 43, 27] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 37 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 22 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x7e0dc0f817)) (.fork (leaf 0xbe15c2781f) (leaf 0x153876))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x107607262)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xd1d9c244)) (leaf 0xf61cc2d83b)) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x13ae6e280)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xb1d5c2b6)) (leaf 0xfe1bc3384f)) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11f637270)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xeb5cf252)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1566a5290)) (leaf 0x1ea3cc698b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x20238440861)) (leaf 0x1d21a433849)) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1358ba)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xdfdb824c)) (leaf 0x31c3385709011e2284300e)) (.fork (.fork (leaf 0xae15429843) (leaf 0x146685508)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xc2d7e23c)) (leaf 0xfa1d42a835)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13d84a)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xfb5ef25c)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x165ec4586)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 24 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 9 5 (by decide))⟩,(up h 61 [57, 45, 29] (by decide))⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 39 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 0 4 (by decide))⟩,(up h 55 [51, 63, 39] (by decide))⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 31 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 16 7 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 47 4 (by decide))⟩,(up h 121 [122, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 52 [51, 36, 116] (by decide))⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 13 5 (by decide))⟩,(low h 71 [72, 69, 67, 87, 103, 7] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 42 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 5 3 (by decide))⟩,(up h 58 [62, 42, 26] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 21 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 51 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1622b41882d)) (.fork (leaf 0xee1bc33863) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x10d613424)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xd95ab248)) (leaf 0x15226444809)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x14167b284)) (leaf 0x3b83f0700dd1a83304e05c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xb9d6c236)) (leaf 0x1e61ec39863)) (.fork (.fork (leaf 0xa212423809) (leaf 0x126e46274)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x12c828)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x15eeb656a)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1da3ac568ab)) (leaf 0xfa1b43584d)) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11862926c)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1288a0)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xea15429845) (leaf 0x14d69328a)) (leaf 0x3e8770ec1d63886506a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xc9d8c240)) (leaf 0x1021e434839)) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x134e624c2)) (leaf 0x1ea35469855))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x130830)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1706d929e)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 26 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 11 6 (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 41 4 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 2 6 (by decide))⟩,(up h 57 [61, 49, 121] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 33 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 49 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 54 [53, 62, 38] (by decide))⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 29 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 44 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 7 3 (by decide))⟩,(up h 60 [64, 52, 28] (by decide))⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 37 7 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x7a0d40e815)) (.fork (leaf 0xbe16c2b81f) (leaf 0x152874))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x105e04262)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x122814)) (leaf 0xfe1ec3583b)) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1408d0)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be36c6b8d3)) (leaf 0xde1ac3382f)) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1388c0)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xe95cb252)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x153ea028e)) (leaf 0x2023c4778e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xb215c2a853)) (.fork (leaf 0x1d21c434867) (leaf 0x2bf))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11161b434)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x12689c)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0xc214426811) (leaf 0x145683504)) (leaf 0x1ea3b4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xc0d7a2f2)) (leaf 0xfa1d439835)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12c651278)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xf8dea25a)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x164ec2582)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 24 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 61 [63, 53, 29] (by decide))⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 55 [53, 51, 23] (by decide))⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(inc h 16 3 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 46 6 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 27 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 42 5 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 4 6 (by decide))⟩,(up h 58 [57, 62, 26] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 35 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 20 6 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 51 5 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0xde19c17827)) (.fork (leaf 0xee1a433863) (leaf 0x185703604))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x10c611266)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x124898)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13ee76282)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xb7d68236)) (leaf 0x1e61d439863)) (.fork (.fork (leaf 0xce15c23843) (leaf 0x125643274)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf0dda256)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x15deb4566)) (leaf 0x1fa3d4798e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2dc4f897)) (leaf 0x1d61ec3582b)) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x116e2626c)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xe3dc037e)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x14c69128a)) (leaf 0x1d632c5586b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xc7d8830e)) (leaf 0x1ee1dc33857)) (.fork (.fork (leaf 0x19a13425845) (leaf 0x133e604be)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xff5f73ec)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x14f86e)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(inc h 26 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 40 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 57 [58, 49, 121] (by decide))⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 33 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 18 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 49 5 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 53 [61, 21, 117] (by decide))⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 29 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 14 6 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 44 5 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 6 6 (by decide))⟩,(up h 59 [51, 43, 123] (by decide))⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 37 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 22 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 54 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x4207c0e81b)) (.fork (leaf 0xe61ac33863) (leaf 0x154878))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x10960b414)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x123896)) (leaf 0x1021fc3d85f)) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x13be70280)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x11a804)) (leaf 0xfe1bc2782f)) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12163b272)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xed5d3254)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1498e2)) (leaf 0x1ee3cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023c440871)) (leaf 0x1d61b435863)) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11462126a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xe0dba24c)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xb615429843) (leaf 0x148e8a288)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xc4581300)) (leaf 0xf21dc2b837)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13065927a)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xfc5f13e0)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x168eca592)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 25 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 63 [64, 61, 47] (by decide))⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 39 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 55 [63, 39, 23] (by decide))⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 32 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 17 4 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 53 [54, 49, 117] (by decide))⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 43 5 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(prev h 5 6 (by decide))⟩,(up h 59 [60, 43, 27] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 36 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(prev h 21 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 52 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xba15426845)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x10e615428)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xdbdb024a)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0xe214427849) (leaf 0x14267d284)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xbcd722e2)) (leaf 0x3c83d0740e618829032)) (.fork (.fork (leaf 0xb212422809) (leaf 0x128649276)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xf4de2258)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1616bb296)) (leaf 0x1fe3dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee3cc5b8b3)) (leaf 0xe21b42682d)) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x13783e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xe6dc6250)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x14f69728c)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0xcbd9031e)) (leaf 0xfa1ec3983b)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x136e664ca)) (leaf 0x1ee35c4b857))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1025fd3f8)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1736df2a0)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 26 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 41 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 3 5 (by decide))⟩,(low h 57 [58, 61, 49, 41, 25, 121] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 34 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 19 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 50 5 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 54 [56, 38, 22] (by decide))⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 15 5 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 45 4 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(prev h 7 7 (by decide))⟩,(up h 61 [62, 57, 29] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 38 4 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(prev h 23 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x7e0bc0f80f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x131832)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xced96242)) (leaf 0xfe1ec3983b)) (.fork (.fork (leaf 0xde14427847) (leaf 0x1386694d0)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de3ac678cb)) (leaf 0xe21bc2782f)) (.fork (.fork (leaf 0xc611421803) (leaf 0x11c63126e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x129822)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x152e9e28e)) (leaf 0x3dc3f8780ef1cc3385706e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xde1ac2784b)) (.fork (leaf 0xe21a433849) (leaf 0x2bb))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x110e1a268)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xdd5b324a)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0xe214426849) (leaf 0x144e82502)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xbfd782ee)) (leaf 0xf21d439835)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x13c8c8)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xf7de825a)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x14c8e8)) (leaf 0x2023f47a8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 8 6 (by decide))⟩,(up h 61 [63, 57, 29] (by decide))⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 38 7 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 55 [56, 39, 23] (by decide))⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 30 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 46 4 (by decide))⟩,(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 27 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 12 7 (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 42 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 4 4 (by decide))⟩,(up h 58 [57, 60, 26] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 20 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15a29416825)) (.fork (leaf 0xe61ac31823) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x10ae0e41a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xd65a5348)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13de744e6)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xb6d66234)) (leaf 0x1e61dc3a873)) (.fork (.fork (leaf 0xae13c23843) (leaf 0x13a8c4)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x12b8a6)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x15d6b3294)) (leaf 0x3e87b0f41e6388690b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2d44e895)) (leaf 0x1d61ac3184b)) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13683c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xe35bf24e)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x14585a)) (leaf 0x1de3ac658ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xc758723e)) (leaf 0xfe1dc2b837)) (.fork (.fork (leaf 0xda13425845) (leaf 0x13365f4bc)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xfedf63ea)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x16c6d129c)) (leaf 0x2402803004003004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 25 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 40 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 1 7 (by decide))⟩,(up h 57 [58, 59, 121] (by decide))⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 49 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 53 [49, 37, 117] (by decide))⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 14 5 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 6 5 (by decide))⟩,(up h 59 [63, 43, 27] (by decide))⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 37 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 22 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 53 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13e25c0f817)) (.fork (leaf 0x1021842c821) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x108e0a264)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xd2d9e33a)) (leaf 0x1021f43a86d)) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x13b66f280)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xb2d5e2ba)) (leaf 0x1de1bc3384f)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x139842)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x12a8a4)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1576a7290)) (leaf 0x1ea3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xee1cc33863)) (leaf 0x1d61bc3686b)) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x113e2026a)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xe05b924c)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xae15429813) (leaf 0x1448d8)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xc357f2fc)) (leaf 0xf21dc39857)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12f65727a)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xfbdf025c)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1686c929a)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 25 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 9 7 (by decide))⟩,(up h 62 [64, 58, 54] (by decide))⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 39 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 0 6 (by decide))⟩,(up h 55 [51, 39, 119] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 47 6 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 53 [54, 55, 117] (by decide))⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 28 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 5 4 (by decide))⟩,(up h 59 [60, 57, 43] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 36 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 21 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 52 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722dc1c837)) (.fork (leaf 0xee19c31827) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x10de14426)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x12589a)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x141e7c284)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xbbd702de)) (leaf 0x1e61cc31853)) (.fork (.fork (leaf 0xd212423809) (leaf 0x13b846)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xf3de0258)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x14b8e6)) (leaf 0x1f23dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ea3cc5a8b3)) (leaf 0xda1ac2682d)) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x118e2a26c)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xe65c5250)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x14685c)) (leaf 0x1e23b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xcad8e240)) (leaf 0xfa1ec3986b)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13666527e)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x101dfc260)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1508f0)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 26 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 41 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 3 3 (by decide))⟩,(up h 57 [49, 41, 121] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 19 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 54 [53, 38, 22] (by decide))⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 29 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 15 4 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 61 [62, 57, 53] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 38 3 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 23 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x13a2540e815)) (.fork (leaf 0xbe16c2781f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x106605262)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xd0d9a244)) (leaf 0xf61cc3585b)) (.fork (.fork (leaf 0xde13c25847) (leaf 0x13a66d280)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xb0d5a2b2)) (leaf 0xfe1bc3582f)) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11e635270)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xea5cd252)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x148860)) (leaf 0x1ee3d4798b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xee1cc2b853)) (leaf 0xf21a433829)) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x111e1c436)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xdf5b724c)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x145e84506)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x11e80c)) (leaf 0x1ea1d439835)) (.fork (.fork (leaf 0xb613425843) (leaf 0x12d653278)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x12e8ac)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1656c3584)) (leaf 0x2023fc778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 24 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 9 3 (by decide))⟩,(up h 61 [57, 53, 45] (by decide))⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 39 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 0 2 (by decide))⟩,(up h 55 [53, 63, 23] (by decide))⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 31 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 16 5 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 121 [122, 123, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 52 [51, 60, 20] (by decide))⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 27 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 42 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 58 [57, 26, 122] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 35 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 51 6 (by decide))⟩,(up h 127 [128, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x620bc1682b)) (.fork (leaf 0xd219c31827) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x10ce12422)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xd85a9248)) (leaf 0x15224444809)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1428d4)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xb8d6a236)) (leaf 0x1e61dc39863)) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x125e44274)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xf1ddc256)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x15e6b5568)) (leaf 0x1ea3cc728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1da394568a5)) (leaf 0xe21b43584d)) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11762744c)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xe45c1380)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x14ce9228a)) (leaf 0x3e8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x120810)) (leaf 0x1ee1dc2b837)) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1346614c0)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xffdf83ee)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x16f6d729e)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 26 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 11 4 (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 2 4 (by decide))⟩,(up h 57 [59, 49, 121] (by decide))⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 33 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 18 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 54 [53, 56, 38] (by decide))⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 29 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 14 7 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 44 6 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 59 [43, 27, 123] (by decide))⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 37 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 22 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xf616c1d81b)) (.fork (leaf 0xd619c31823) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x109e0c416)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xd4da2246)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x141852)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xb4d62234)) (leaf 0x1021c43786d)) (.fork (.fork (leaf 0xce12423843) (leaf 0x12263d272)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xee5d5254)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x15a6ad292)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023f44087d)) (leaf 0x1d61bc35863)) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x114e2226a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x12781e)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xb615429813) (leaf 0x14968b288)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x11f80e)) (leaf 0xee1cc33857)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13165b27a)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xfcdf23e2)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1696cb594)) (leaf 0x73066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 25 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 10 4 (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 1 3 (by decide))⟩,(up h 56 [55, 54, 64] (by decide))⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 32 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 17 6 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 48 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 53 [55, 49, 117] (by decide))⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 28 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 43 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 59 [57, 51, 43] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 36 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 21 7 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xde19c27847)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x2b3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1348b8)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xdc5b124a)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0xc214427811) (leaf 0x142e7e284)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xbdd742e6)) (leaf 0x3c83d0760e81cc29032)) (.fork (.fork (leaf 0xb214424809) (leaf 0x12964b276)) (leaf 0x1de37c678c7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xf5de4258)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x161ebc576)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3946a8c5)) (leaf 0x1da1b42682d)) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11a62d26e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xe75c7250)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x15069928c)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x121892)) (leaf 0xfa1ec3583b)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1376674cc)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x102dfe3fa)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x151872)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 41 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 3 7 (by decide))⟩,(low h 57 [58, 59, 61, 41, 25, 121] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 34 5 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 19 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 50 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 54 [38, 22, 118] (by decide))⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 30 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 15 6 (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 45 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 61 [62, 53, 29] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 38 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 23 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xda1341680d)) (.fork (leaf 0xc217c2b84f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x103e00260)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xce595242)) (leaf 0xfe1ec3985b)) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x13866927e)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be36c678cb)) (leaf 0xe21bc3382f)) (.fork (.fork (leaf 0x1021041c821) (leaf 0x11be3026e)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xe7dc838e)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1478de)) (leaf 0x1fe3bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x2b9))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x110619430)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xdcdb2362)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0xc214426849) (leaf 0x144e82286)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xbf57723a)) (leaf 0xf21d439855)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x13c848)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xf75e725a)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x14c868)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 23 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 8 5 (by decide))⟩,(up h 61 [63, 57, 45] (by decide))⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 38 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 55 [56, 51, 23] (by decide))⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 30 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 27 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 12 6 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 42 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 4 3 (by decide))⟩,(up h 58 [57, 60, 42] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 20 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 51 0 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x7a0d416825)) (.fork (leaf 0xe61ac31843) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x10ae0e264)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xd5da4346)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13de74282)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xb6565234)) (leaf 0x3c03886e0d81a028030)) (.fork (.fork (leaf 0xce15c24847) (leaf 0x13a844)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12b826)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x14a864)) (leaf 0x3e87b0f41e638869072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be33c4f88f)) (leaf 0x1d61ec35863)) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x115623444)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xe2dbe37a)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x149e8c516)) (leaf 0x1da3ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xc6d8623e)) (leaf 0xfe1dc33837)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13365f27c)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xfedf625e)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x16bed029c)) (leaf 0x610a212422843084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 25 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 10 6 (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 40 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 1 6 (by decide))⟩,(low h 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 53 [49, 61, 117] (by decide))⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 28 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 14 4 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 43 7 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 6 4 (by decide))⟩,(up h 59 [63, 51, 27] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 37 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 22 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 53 5 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xbe15c0f817)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1328b4)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xd259d338)) (leaf 0xf61ac2d83b)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x13ae6e4da)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xb255d2b8)) (leaf 0xde19c2782f)) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11fe38270)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x12a824)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x156ea6290)) (leaf 0x1ea3cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xde1ac33863)) (leaf 0x1d21a433829)) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x11361f26a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xdfdb836e)) (leaf 0x10d18f)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x144858)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xc357f23c)) (leaf 0xf21dc39867)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13d8ca)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xfb5ef3dc)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x14d86a)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(prev h 9 6 (by decide))⟩,(up h 61 [53, 45, 29] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 39 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 0 5 (by decide))⟩,(up h 55 [51, 39, 23] (by decide))⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 31 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 47 5 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 52 [51, 20, 116] (by decide))⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 28 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 5 4 (by decide))⟩,(up h 59 [60, 57, 51] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 21 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 52 0 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722d41c835)) (.fork (leaf 0xde19c31847) (leaf 0x15787e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x10de14266)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xd9dac248)) (leaf 0x19226444809)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14167b4f4)) (leaf 0x10e1dd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xba56d236)) (leaf 0x1e61ec39853)) (.fork (.fork (leaf 0xb212423809) (leaf 0x126e4648a)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x12c8a8)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x14b866)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2ec5a8b3)) (leaf 0xfa1b43582d)) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x118629450)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xe5dc4250)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x14d693524)) (leaf 0x3e8770ec1d6388650aa)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0xca58d240)) (leaf 0x1021e42c839)) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x13f8ce)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1308b0)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x150870)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 26 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 11 7 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 41 4 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 2 7 (by decide))⟩,(up h 57 [61, 41, 121] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 33 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 54 [53, 62, 22] (by decide))⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 29 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 44 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(inc h 7 4 (by decide))⟩,(up h 60 [64, 44, 28] (by decide))⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xba1540e815)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x105e04406)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x122894)) (leaf 0xfe1ec2d83b)) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x139e6c280)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ee3cc6b8d3)) (leaf 0xfe1bc3584f)) (.fork (.fork (leaf 0xc614c21803) (leaf 0x11de34270)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xe9dcc252)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1546a128e)) (leaf 0x1ee3d4798d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xea1cc2a853)) (.fork (leaf 0xf21a433849) (leaf 0x63e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x111e1c268)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xdedb624c)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0xe214426811) (leaf 0x145e84286)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xc157b2f4)) (leaf 0xea1cc2a835)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12ce52278)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf95eb25a)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1656c3298)) (leaf 0x2023fc7b8ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 24 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 61 [63, 45, 29] (by decide))⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 39 3 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 55 [53, 63, 39] (by decide))⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 31 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 16 4 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 46 7 (by decide))⟩,(up h 121 [122, 123, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(finish h)⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 27 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 42 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 4 7 (by decide))⟩,(up h 58 [57, 42, 26] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 35 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 20 7 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 51 6 (by decide))⟩,(up h 127 [128, 123, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xee19c1b827)) (.fork (leaf 0xd219c31847) (leaf 0x15687c))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x10ce12266)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xd7da8248)) (leaf 0x13224444809)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13f677282)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xb8569236)) (leaf 0x1e61ec3b873)) (.fork (.fork (leaf 0xce15c27847) (leaf 0x125643484)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xf15db256)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x15e6b5294)) (leaf 0x1ea3cc728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be35c4f897)) (leaf 0x1e83706c0d61882502a)) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x11762726c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xe45c124e)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x14c691520)) (leaf 0x3e8770eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc8589310)) (leaf 0x1ee1dc33837)) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x13466127c)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xffdf825e)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x14f8ee)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 26 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 11 3 (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 40 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 2 3 (by decide))⟩,(up h 57 [59, 61, 121] (by decide))⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 33 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 18 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 53 [54, 55, 49, 61, 37, 21] (by decide))⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 29 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 14 7 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 44 5 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 6 7 (by decide))⟩,(up h 59 [51, 27, 123] (by decide))⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 37 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 22 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 54 1 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0xd619c31843) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x109e0c264)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xd45a1246)) (leaf 0x1021fc3d83f)) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x13be704de)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xb4561234)) (leaf 0x1de1bc2782f)) (.fork (.fork (leaf 0xae12423843) (leaf 0x121e3c272)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xeddd4254)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x159eac292)) (leaf 0x1e634c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023e440879)) (leaf 0x1d61ec3686b)) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x114621440)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xe0dba372)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x148e8a512)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xc4d82302)) (leaf 0xfe1dc39857)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x130e5a27a)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xfcdf225c)) (leaf 0x34c3985b0ae15029c43026)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1696cb29a)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 25 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 10 3 (by decide))⟩,(up h 63 [64, 61, 31] (by decide))⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 39 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 1 2 (by decide))⟩,(up h 55 [39, 23, 119] (by decide))⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 32 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 17 5 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 48 4 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 53 [54, 61, 117] (by decide))⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 28 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 13 7 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 43 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 5 7 (by decide))⟩,(up h 59 [57, 63, 43] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 36 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(inc h 21 7 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xbe15c27847)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x134838)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xdbdb035e)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x14267d4f8)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xbd5732e4)) (leaf 0x3c83b0740e618829032)) (.fork (.fork (leaf 0xd212422809) (leaf 0x128e4a276)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xf55e3258)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x161ebc296)) (leaf 0x1fe3dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1da394668c5)) (leaf 0xfa1b42682d)) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1378be)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xe6dc638a)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xb215422815) (leaf 0x14fe9828c)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x121812)) (leaf 0xfa1ec3585b)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13766727e)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x102dfe260)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x173ee02a0)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 12 4 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 41 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 3 6 (by decide))⟩,(low h 57 [58, 59, 49, 41, 25, 121] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 34 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 19 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 50 6 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 54 [62, 38, 22] (by decide))⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 15 5 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 61 [62, 53, 45] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 38 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 23 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xde13c1780f)) (.fork (leaf 0xfe17c2d857) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x105603262)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xcf597242)) (leaf 0xfe1ec3585b)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x140850)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba36c6a8d3)) (leaf 0xde1ac3384f)) (.fork (.fork (leaf 0xc611c21803) (leaf 0x138840)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1298a2)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x15369f28e)) (leaf 0x1101ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c2884f)) (.fork (leaf 0xe21a433829) (leaf 0x2bd))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x11161b268)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x12681c)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x145683286)) (leaf 0x2023846e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xc05792f0)) (leaf 0xfa1d439855)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12be50278)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xf85e925a)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x164ec2298)) (leaf 0x2023f47a8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 24 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 8 7 (by decide))⟩,(up h 61 [63, 53, 45] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 55 [53, 51, 39] (by decide))⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 46 5 (by decide))⟩,(bitC h 54 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 27 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 42 5 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 4 5 (by decide))⟩,(up h 58 [57, 62, 42] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 35 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 20 5 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 51 5 (by decide))⟩,(up h 126 [128, 122, 94] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x7e0dc17827)) (.fork (leaf 0xde1a433863) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1338b6)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x124818)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13e675282)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x11b806)) (leaf 0x1e61ec3a873)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x124e42274)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xf05d9256)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x15deb4294)) (leaf 0x1f23d4798e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba3544e895)) (leaf 0x1d61ec3584b)) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1368bc)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xe35bf37c)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x14be9028a)) (leaf 0x1de3ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xc758730c)) (leaf 0xee19c2b837)) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x133e6027c)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xff5f725e)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x16ced229c)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 40 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 57 [58, 61, 121] (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 33 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 18 3 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 53 [61, 37, 117] (by decide))⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 14 5 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 44 4 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 6 5 (by decide))⟩,(up h 59 [51, 43, 27] (by decide))⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 37 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 22 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 53 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xee15c1b817)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x10960b264)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x123816)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x13b66f4dc)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xb355f2bc)) (leaf 0x1de1bc3382f)) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1398c2)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xecdd2254)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x157ea8290)) (leaf 0x1ee3cc698b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xf61cc35863)) (leaf 0xf61b435863)) (.fork (.fork (leaf 0x820f41681d) (leaf 0x113e2043e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xe05b9370)) (leaf 0x14224447889)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x148689288)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc3d802fe)) (leaf 0xf21dc39837)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12fe5827a)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xfbdf03de)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x168eca29a)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 25 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 39 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 0 7 (by decide))⟩,(up h 55 [51, 23, 119] (by decide))⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 17 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 47 7 (by decide))⟩,(up h 121 [123, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 53 [54, 49, 61] (by decide))⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 13 6 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 43 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 5 5 (by decide))⟩,(up h 59 [60, 57, 27] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 36 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 21 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 52 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x20230440841)) (.fork (leaf 0xce18c23827) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x10e615266)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xdb5af24a)) (leaf 0x15623445883)) (.fork (.fork (leaf 0xc214427849) (leaf 0x141e7c4f6)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xbc5712e0)) (leaf 0x3c83d0760e618829032)) (.fork (.fork (leaf 0xa212422809) (leaf 0x13b8c6)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xf45e1258)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x160eba296)) (leaf 0x1f23dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5b8b3)) (leaf 0x1da1b43584d)) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x118e2a452)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xe65c5388)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1468dc)) (leaf 0x1fa3b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0xcb58f240)) (leaf 0xfa1ec3985b)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x136e6627e)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1025fd260)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x172ede2a0)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 26 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 12 3 (by decide))⟩,(up h 69 [70, 65, 85] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 41 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 3 4 (by decide))⟩,(low h 57 [59, 61, 49, 41, 25, 121] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 19 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 50 4 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 54 [53, 38, 118] (by decide))⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 29 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 15 4 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(inc h 7 6 (by decide))⟩,(up h 61 [62, 57, 45] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 38 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 23 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xea1541a815)) (.fork (leaf 0xfe17c2b84f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x106e06262)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xd159b244)) (leaf 0xf61cc3583b)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13a66d4d8)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xb155b2b4)) (leaf 0xde1ac2782f)) (.fork (.fork (leaf 0x9a12422843) (leaf 0x11ee36270)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0xeadce252)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1488e0)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xf61cc2d853)) (leaf 0x1d21e434867)) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x13583a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xdf5b736c)) (leaf 0x13e23c4580f)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x146685286)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x11e88c)) (leaf 0xf21d42a835)) (.fork (.fork (leaf 0xd613425843) (leaf 0x12de54278)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xfadee25c)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x165ec4298)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 24 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(inc h 9 4 (by decide))⟩,(up h 61 [57, 53, 29] (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 39 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 0 3 (by decide))⟩,(up h 55 [53, 39, 23] (by decide))⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 31 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(inc h 16 6 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(up h 52 [51, 60, 116] (by decide))⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 13 4 (by decide))⟩,(up h 71 [69, 79, 7] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 42 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 58 [60, 42, 26] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 35 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 21 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 51 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x7e0ec1782b)) (.fork (leaf 0xde1a433847) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x10d613266)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xd8daa248)) (leaf 0x19224444809)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x140e7a284)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xb956b236)) (leaf 0xf61cc31853)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x126645274)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xf25dd256)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x15eeb6294)) (leaf 0x1ea3cc72875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2ec568ab)) (leaf 0xe21b43582d)) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x117e2826c)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x128820)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x14ce92522)) (leaf 0x3e8770ec1d63885506a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x120890)) (leaf 0x1021e43b839)) (.fork (.fork (leaf 0x19a14426845) (leaf 0x134e6227c)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1005f93f0)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x16fed829e)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 26 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 11 5 (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 41 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 2 5 (by decide))⟩,(up h 57 [61, 49, 41] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 33 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 18 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 54 [53, 56, 22] (by decide))⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 29 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 44 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 60 [59, 64, 28] (by decide))⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 37 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 22 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1422741081d)) (.fork (leaf 0xe619c31843) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x10a60d264)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xd55a3246)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1418d2)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xb5563234)) (leaf 0x1021c437851)) (.fork (.fork (leaf 0xae13c24847) (leaf 0x122e3e272)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xee5d53a8)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x15aeae292)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023fc4087f)) (leaf 0x1d61ec3786b)) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x114e22442)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xe25bd24e)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xe615429843) (leaf 0x14968b514)) (leaf 0x1de3b4758cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x11f88e)) (leaf 0xee1cc33837)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x13e8cc)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x12f8ae)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x14e86c)) (leaf 0x79072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 25 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 10 5 (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 1 4 (by decide))⟩,(up h 56 [55, 64, 40] (by decide))⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 32 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 17 6 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 48 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 53 [55, 61, 117] (by decide))⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 28 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 14 3 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 43 6 (by decide))⟩,(up h 117 [118, 119, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 59 [57, 51, 27] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xee19c2b847)) (.fork (leaf 0x398370680ce18823026) (leaf 0x2b5))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10fe18268)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xdc5b1360)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0xe214427811) (leaf 0x142e7e4fa)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x11d80a)) (leaf 0x3c83d0760e81cc31032)) (.fork (.fork (leaf 0xd214424809) (leaf 0x129e4c276)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x12d82a)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1626bd296)) (leaf 0x2023e47b8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba36c668cb)) (leaf 0xe21bc3582f)) (.fork (.fork (leaf 0x1021041f839) (leaf 0x11ae2e26e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xe75c738c)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x150e9a28c)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0xcd593242)) (leaf 0xfa1ec2d83b)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x137e6827e)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1035ff260)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1518f2)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 27 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 41 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 57 [58, 59, 61, 49, 25, 121] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 34 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 50 7 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 55 [56, 53, 23] (by decide))⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 30 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 15 6 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 45 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(inc h 8 3 (by decide))⟩,(up h 61 [62, 45, 29] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 38 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 23 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d047044e0f8e5637f2706c5130e561a346fe4e0b8c32185c6984e098d2e1c426ffc6e91bfd381e2c185ae9c0b1eec3f54e038c2a184c6984e018b1e1f626ffc6e71a6137f639f87109bf71ed43dc87ea9bf3051c24481c09bef08ec3ed4df5887e20fc2204df38dd634c26f8c327107a0c8a6f7c6110fbd37b63ed8275048537ae12187da9bd312ec3ef4de785960b146974de5828e12240da4dcf85aa373a6f1c147087137863d8879e9bbf0ee41da8d329bbb0edc26c83a89bb71e843ef4dd98b261f626ebc4df096d3756391871b0fd5374e1b6836f1a5d37462cb87d89b9f0b3c6974dcd89be025c1034dcb820a041c6994dc989c2026c1034dc7906618926e2c6cf0da634c26e1c4b71b830dac1b48d2e9b7f083c415820a9b7b0d741ac8d2e9b771f641fb8db980fe039a6dbc36106be34ba6dac32d066634ca6d9cc3b189535566aa8aa09b63355454f4daf9aaa2a726d6cd55153536ae6aa8a989a1334244de4da99a1226ea6d3cd091371369668489b69b4734244da4d579aae26ba6d0cd571359367e6ab89aa9b3b355c4d44d9b9aae269a6adcd5b132136666ad898e9b2f356c4c64d959ab6262a6c9cd5b131136466b889809ac335844984d8f9ac224ba6c6cd611259362e6b0892a9adb35b44884d679ace24026c4cd6711fd35a66b488f29abb35a44784d5991c635646ae88d49b0f35644684d858fae15426c1c70f11061c4a6c0c6e10e721c326bfc3671a5d35f62438d7b85560c7a6bcc5c70b921faa6bbcca71a5d35d669c85630db2156a6a9cab5055a2ada6aaca951a7a2a5a6b1c2f718f60bfa6afc9090116242a6adc9851a76261a6abc9a3029226926b2c993104a26526b5c9bf02fa2702684c9b11a8626ca6b9c97112de251c40f89489ae324d46b88d6f1ac225ac6b98921126225046b88d611ada25ac6b9896d12aa255c4a38949127a24bc684891e9ae7257448b8815123135c66b88d731ac224cc6b789251ad624546b389071aca355c6ad8d5f1ac635546a98c49188e225a6a9cd53114935566aa88b29ac7358c45e4d5f9abe232a6adcd5b11b5355e6ab88ea9acb359447c4d73926a25126b8cd611ade35b44ac895b128e252449a89411262248c684c911121220344854d599ab222fc69b88c09ab335644614d61924e35044944d6f9ada35ac4894d6d9ada35bc6b08d5d1ab2239447388df11a6235446788c31a1223026b7cd6911e935b66b389029ad735ac6b48d6511ed35ae6b389049ad323b469f88ee9acf23ec69c88fc9acb355c6b088e89aaf356c6ab88d89ab7357c6ad88c89abf358c6af88ba9ac7358c6b28c47188a22526b2cd531145358e6aa88b09ac3355c6ae88d69aaf356c6ab88c69ab7357c6ad88b89abf357c6b08c451886224a6b0cd531141357e6aa88ae9abb355c6ac88c49aaf356c6ab88b69ab7356c6ae8c43188222426aecd53113d356e6aa88ac9ab3355c45a8d591ab630fc61e888c9ab7354c44d4d599aaa22a26abcd571ab2310461f888e9ab3354c44e4d57915635563ea88a69aa71f4444c4d518012217c0054d4f801221740054d4d8012216c0054d4b801221640054d49801221440054d47801220dc0054d45800a1fec0034d43800a1fe40034d41800a1fdc0034d3f800a1fd40034d3d80021fcc0014d3b80021fc40014d3980021fbc0014d3780021fb40014d358fae1f4c3f34d338faa1f443f24d318fa61f5c3f14d2f8fa21f543f04d2d8f9a002a695c7cb001534a63e3800a9a4f1f140054d258f7e002a691c789001534863a3800a9a3f1a240034d1d8cea000a68dc6730005346633880029a2f177c0034d158aee001a689c559000534462ab80069a1f15540034d0d8a72000a685c5370005342629a80029a0f001c29980049a0b001c29880049a07001c29780049a03001c296800499ff001c295800499fb000c294800099f7000c293800099f3000c292800099ef000c291800099eb000c290800099e7000c28f800099e3146c0044cef8a320022676c515001133ae279800899d313c40044ce789de0022672c4a10011338e24f800899c312740044cdf882a002266ec2c10009336e15f800499b30af40024cd78576001266ac2b90009334e15b800499a30ad40024ccf85660012666c2b10009332e157800499930a2c0004cc785120002662c2870001330e142800099830a0c0044cbf8502002265ec27f001132ee0ae80049973056c0024cb782b2001265ac157000932ce0aa80049963054c0024caf82a20012656c14f000932ae0a680049953052c0024ca782560002652c1290001328e0938000994304940004c9f8166001264ec0b10009326e0578004993302b40024c978156001264ac0a90009324e0538004992302940024c8f81460012646c0a10009322e03a8000991301cc0004c8780e20002642c06f0001320e0368000990301a40024c7f80ce001263ec065000931ee031800498f301840024c7780be001263ac05d000931ce02d800498e301640024c6f805e0002636c02d000131ae015800098d300a40004c67804e0002632c0250001318e0028023000d31860028021000d317e002801f000d3176002801d000d316e002801b000d31660028019000d315e00080170005315600080150005314e00080130005314600080110005313e000800f00053136000800d0005) (ReplayFast.packedGroup 6 0x3eb63ed824d04853eae3ef87ad0f3d3ea61d5883f07593b4e0648d3901320d547694d758c0a35d27d3c48b1aa2102c283851c9f4b326464683a89f47323c64e83a89f430ebc40983a89f3f1f642c888671ba13e763ed8e41105e08fa7cdc1a3104606927ccc7df097e213c25d4f9789761f7a72ace550fbd3e5632187da9f27350405a4f91897e1f7a7c7c4b70fbd3e3621c87dc9f1734f433b4d4f9a9e145a7c4c0eb0fb13e1e2c787d89f0b16443ec4f838c8a1f6a7c0c6410fb53dfe69e828c9efb34ec0964f7b9a92105a7bccd3900ed3dde07287d89eeb03bc3ec4f7381ce1f627b8c0e90fb13dbe07687d89edb34dc0184f6b9a8a0b0a7b4c43b0fb93d9e22187dc9ecb11043ee4f63887e1f727b0cd4302bd3d7e6a584a29ebb34fc0354f5b82921f5c2ed4f599a7617327abcd4f0f913d563d087de9ea71e743ef4f518f461f7a7a7c79f0fbd3d3625c87de9e9709043ed4f4984861f6a7a3cd390ab53d1632187da9e8718fc3ed4ef19aa214726b3c44508961fa26cbcd971ace25e44bd897112de35cc7788d6712f225bc2df89709de31f64086895d12c2253449a8ef09acf359c7a18f451ace24d4778894f126e362c76a8d5f1b1235747768d87119a20044674f459ace25244a689351de13d0e4a3894d126a3bc27a0c26f0489393e5a98e4f16a9397e3ed86571cbd3cfe3928d829e7b0b6416f8d2e9e771f7427387dd028e363a79cc0cf019634ba79bc177028206d279ac70d10fe1c4a799cd510a1214726fccc8118ee37e2798c31f06460a7c797cc7f1a653cb63b788810ed53bb677688e09adb35b46074f2b9ada30326b3cd6712cd357e6af890c9dab3b5448d4f29813a09e41034f2781a63c7a792c7750eee3812791c49109021fa2790cb07066a2c2278fcd3906ba3b4a78eca3b0c6228f278dcb530df62d5278cc2f719a60be278bc6ab05b61c3a78aca7b1df229e2789ca47149228ec51e8a2f106a289a788c7d901ce20640724f0f8556110a786c14708813c2e17f87ff05f53c262738095040d3c1e3bd8ec49e0b034428882449baf375c3ef4f038fb203bc3ff80ea9e03139c1034eff8426083277ec48f02ce11aa77dc5e30bd634c277cc66d04e61f6a77bc7db04a2390277ac5750b513bce25b87de9ab304dc12c81a09ae317b42f78d309b2310f43ee4d8f89263aaa6b0cd370a75356e36c86d51a61355e1db83b30fd1342658383411611359638888870e193bbe7778d651a12355c6cc89a11ab6358449a8d8f127a36446b989509ac336446b98d6112aa25a46b889829acb35ac4e54eef93ba276c7778d6513993bbe6cc899d1b4236a46b4cd6b139136666cc8d691ace25a47778d6112ad35a64bf8d6712ca25744be8971104225ba6b3ceef12a624d4778cd8d12713bbe6c68d8f127d36366c68eef1de2359c6b48eed1ab13bc66af890e9ddf3b5448e4eed91be015c46e4d47950e351c5444eeb958635145624ee995a21aac5694ee79702104c5c14ee597be11f45f04d6d98163a946044ee39856353c6164d6f9866354461a4d619b1e250c6b08ed51ade24826c7cd8f1dc6357c6b64ee39daa247a6b5c9bf1ad61f6c2f889c09dc3085c04381f09dbf37cc698869d0e193b762448ed91bbe3b6e09e81c303793b660e3804b03713b5e3ef8e031be61e7276ac917013e2462769c08100ed3b461a88293071d3b3e3ef87a10f461bac7014ecd836a32ac0dc4ecb9a6a35046994ec98fbe1eb430087a09d8f0a9416c828c9d8b1dbc442876c9d8714f429d4ec1978611245e24ebf8ea221f43a94ebd869a0d1c6994ebb88fa358a75cc4e71d663ade73b8eb5812a34ca759c13f1cf135fe1b18d7e9d63327c64c81ee9d5f12f43ef4ead874a333c1d54eab855610e2754c17108ea068a753c17d0bd21f6a752c7af099a1f7a751c5ad1a2a3a862dc8d349d3f1eac3d14e9d999a34ca74dc46d08e21fa274cc5950fb13a5e40781f29d2b059c749c1350386069a748c215026a07d2747c04101e13a366e58d33007a03c2745c4cf043207c2744c46d068a0bfa743c215026207d2742c69f0d4a34c2741c0bf018634ba740c425084634ba73fc46f08e61fa273ec413065133a66a28ceb19d20b0a68ac5ad1a2a16a273dcdb505f139e610a820c9cef081c1058cad1ceb085c6994e738112039a738c7010e0634d2737c1ef101207ca736c7db04ea39ae0b182429cd3110c414843c9ccf1cd439e87ea9ccb13842604e638dda1c32730c5f70bf21faa713ce27091e384c18f81b5199a32ac6994df38dda37ca72fc7db0bc2185c3204e5d8d2634c272cc6eb1cb1396e60884ed18253966349870e9caf1bb43874e559426187c310879e9ca71f6c33386110c89394632b86409c9f1bfc37e8d349c9b209c0dd4e4b84661912724c9f71411391e51d821b1479391639f87189c87218c2d94e058f6e3812720c23d0fb538fe0df8829037138f624983249c7717442e64e3997e6352c5fa4e2b8e5638aa71bcb5307762d5271ac353097538ce1a984bc9c632cac59e4e2f971a35245c74e25982a3892716c84b097d38ae3468dfc9c5319143ed4e27891e0c8a6a6cd4d183d38966a68c1c9c471bac7054e218af216ba70fc5e70edd38762bd85ae9c3714447084e19891e0c9270bc4cb0979385626584bc9c27123c0dc4d4d9832353460d4e118e56)) (q (ReplayFast.packedGroup 6 0xbda85cc209104e082a85bc0c1018a412285ad05d037942ce26e84e91ea542c678c9045034542be0c081831afd3bce3ef84e11de542b609181210fd142ae3ef84e11c2d42a67a1886f1f05429e29f8d60a14b421c6978ca303d9428e12e824b1f05428610a813b20cd427e0b68d2ea13b027c04e85a8a137102405e83e2a13309b412250978bca178469850958a823582849c0351ce542468428d2ea11f3be4846c09f0b51422e099908982863df282bc7d90182415a843c367018240f2842c13302c23df2841c217012a0822840c7d90aca16dc6ec4d1f8ea6347c3a6507f8cf23e2a83ec64f20f7179c3235079818e40fa83bc4e109da3d4a83ac1cd03a6377a839c41920e31eb47a7506fa0ba3792831c4a920c541b677c826d1f0541ae0e3803f1f3541a6407838ca0cf083440b820e9c9b39340dc50658996418e7528f4ea0c3179c3bd8772a0bf0b4406290349ce71f6412c8e72a0bb09a413d87e8a0b70a4c7bf5059806a03140b28f6c9ebf07242418f5f085a06ea70bce170fbd415e3ec825900fa3dca82acef904da3d0a829c6630c923e0a828c1c3038e377a827c16302d23d0a826c25104c63e0a825c1411ef94126210841f1a5d411e0cf882d034141160e181c71a65410e068840907c5410635986b70e9940fe136825102c60912734ce690fb940f604d8fb580fa3ed281dc25d0496394a783c5e71e0d40e612c8133034140de3ef87ab1e9d40d601b817f1ed940ce17082e31a5d40c63428f8aa05f1aa4386502d9c6e2d72815c7d91eea202c7b850298fb204640428f88a04f2e945db4d5f97362de46af502596ae2d9a7eccfd91691408e5988b48a0432cc45a1501f961a2c8a80ecee915ed406e5718af69dd72b8c57e4d479a8e3baa80cca4114a93f265208a5a9fa33a745154dad942e28aa6d5ca171461364e6c98a089ad735ac4f44da793a227a27e7cd6b13c53f6e4e889e29fbb3f647ee8b449fb33f647ed8b329fb33f5c7ec8b249faf3f547eb8b0e9fab3ba47ea8af89dd33ba47e78da71b562aaa774cee915c93f3e7e78dad1fa229b27e7cfcd1f9e295a7e6cfcb1f9a290a7e5ce9d1f9628b274ece9d1f92286274ecd931d3a282a6c9cd9b1b2627e26cdcd6b1b3627926b5cda31ad6274a80bcd39017e01fc03b4ecb869a1b2436583471d9535b6374855f1a72182c2b8855a9dc71f0c3c34ee58f8617726c6c7c10e6536666cc8d8c9dab36644b08ed51dca25da6d1cd991b463b8c4b14e399c7235b27efcfdf1ad93f8e71c8fe2a02b3f7c7f1501397822f42808cbbf17a1403e5e08bcea01b2efc5e7500b97422ec2804cba1175d401e5b88d5ca00b2d445b15003969e2d8a800cb5116c13ffe5a78b609ffb2cac59f4ffb96062c627fccb0516313fde5818b1a9feb2c1458d4ff39b2a2bba6a9cd5315dd35565308d549fe3298c6aa4fd394c63f4a7f7ca3914953fb651b8a4a9fd728e45264fe99422288a777ceef140536364b08da29b3336646c6893a9b3324dc4a74db3984636ca6cbcc211b6536866118c269b5330846134fe79fce27b26b4cfe713d53bbe7f38eef13dd36966d289d49fcf3f9c6b48da91b42365c6cc899e9fcf36944ec4fe59b4a275a6d9cc251b65353660b8d4c9adb301c6b64fe3980a35b2795cc031e553f866008f2a9c732f7471c4fdf97b638e2776cbd91dd93b9e5eb8eec9b0f2f546c34d5d96fe35726c4cb7d1b1138be5bd8e2f1dce2e1a717ce2f17253f765978fdb96423f665858fd795ea3f567748ae09b2b2ac46ca4d53956636526cecaaf1b39367e5568d9e9dd72aa46d34ee99b563ba47758aa71aa62ae2775ceeb158d3ba67748ad49aab29d46aa4fd394ee35526d8ca731b613c565388db09b5f29bc6d74d4794d636b26d5cfd11b56351c5348f1514f9351e6a38a8a9fa3294c7e7ca3f1f9b28a47e5ca151f93281c74ec9f51b2727846cdcd6b139d368e4ba8ed49ad73b946b58da31b36265c4b98d929ad735ac4e14ee592be3b8e49b894a9b17233c6c54d6f919a362a6d9cdb31ade3b8c6184d6f9ade30e26d9cdb31dca3b8c6174ee59ade30da71cce3917e23b945f34e399c722fea776ceed17de3b945f24eed9c722fe26c3cd8717da3b945f14d879c722fda6aecd5d1dce2e2a6aece2f172d36266c48ee7171136267178b949abf357c7738b849abf38bc5c84d959b2a357c6a98ac09abf3bac5674d959dd22b726cecd9d1b2a354c55f4d959dd62b326cecee915b5367e6cf8d9d1aa62af26ceceeb1595367e7748ad89b4f369c6cf8d531575367e7758ac89b4f3ba456b4d559aaa369c78a8a849b4f351c5494db19b62369c78a8a829b4f351c5484daf9b5e369c78a8a809b4f351c5474dad9b5a369c78a8a7e9b4f351c5464da59b4a369c6cb899b1b3d36966b589c69dab3b546d28d9d1b2a266276acd6b1389362e6c58ed51abe36246ae8d871dd9358e69e82ff1ac63a741464fc7830a061c65b8e7a9f8b3be47254dc38fbe13746e14fc39a72025c03b4fc19a7605dc0a0812c9f7f34e42ae855a9f7b34e403e80769e1f1f7426e8f0e9f7712543b74ec79a7a3b1a7dcc63f0fb53a5e10a81351d2e3a42761cd371d8538ee69d8e3a9f6f34e404d80769f6b34e403b4e9f9d3e1f7a73cc13b1cf13ece69c807f06aa01da7d8cd3b02ea050c0964d519aa21f3a7d7cd390ab5) (ReplayFast.packedGroup 6 0x39ea90bc1431f19485610688110411484e0dd880503794846099825903d9483e395870ea41b0fdc85e520b8d2641fa904c6871f19481e386902f0d4e382a902c26103d9480e01e82f8a4030fdc1c351ff807a34ca89fd13f1a6147f613c81b4a3f7193c32a81a2a3f30e2c1c78081052634ba8fbc087071547d6020847905ed47ce7b98c951ee145061a780c7080a4502768c411013a0e92834c351052641a47684ea18b6e3a828f8cddf027a06f483a81cf1aad47be0d08cb1034547b62d688690b6147ae34691e98e561c42659c1ed196607c28f3c29505fd4796084810b0fd1478e1a882a920b5478666e8d32a3bf1a848e94fb381363eca8eec03902de06828a1cd991b46450c4ae51db8a9a42528ecc2f510860bf28ebc38510920e1a8eac4cb070d474e39f870c9b4b0fe420983cf0e2d438e09e81c3037543666a18d34a1b7436c5de9013232643628afd0db22be2e6458b8b291622438a6c5cd8b13be27348868da513ce27ea774d0db21b13f7e86d8fdea00f457c8034d5f9732457c6af4d87a1b6361a717d15f1c5d3f966c58fe49a8f43ac6a34d6f9b1643ac6b78ee915f9367e8758d9e9f9b362c6b78fcd14b536768758d9c9fe743ac7f94d699b1635a28e8cd8b1b4935ae6b78d8b1ad53f9e6c58fe69fab362c8758d6f1fa940766b78d8b21d640727e8cd8b1ade3f427e5cd8b1ade3f2a7eecd6f21d6362c7ee4fd79ade362c8758fd716453f3e6b78d8b1f9d473e6b78d8b1f9a29526c9cd8b1ade364a6cdcd8b1ade366a6d1cd8b1ade368a6cccd8b1ade366274ecd8b1ade3a745184fe99dde3fa27eccd8b21d635bc7ec5015a1b6405271cd0db1c713f8e86d8fe29ddb436c7764ee7a1b63b9a805cb99201540265cc90089b13457c6c44d5da2be2dcc6ae51cd97322e728e5cb99173d47260a28f7ca38f1f6c1378faca38b1bb438651c39a5e35fc15483a4a38305d40bc8d2ea37f1f641f7910ea37b1f748ddc147041946e63ed8f4b103a37aa8dbc6070fb609b48bb881d1e9546d67238a46a367462c7bd87e8a36309440b881a09f133dbc3fe8f88a35f1b6c36e8d30a35b12240a181b49d972c1c7658b08a3571f641f780371ee546a651d82271479354e1de83c10fd13f4e199803d05f936c6875915f1732436c5138e471b5a29147e48a5f1b623f4c6ce8d5315d63fec57f8e31162a3ffc5949007167240245a5900d16ba40545b68d4d1b1245745cf8e2517563f845dd8bcb1dcd469e16682d31a5d46963ef86110f7a3d4a8d1c7db049a3e728d0c7df09c212f28cfc9710b7e25ba76acb2d1c6e3b528cec1370bae07d28cdc7db0c221f6c729866710de18fa8ccc5130e25465e3ed817b232b09b47a55193979a2ed45dc51919786454c5e2518f9ade362c4ef8d92a31b0be48c5c32f06621fa28c4c7390e31461e6da82a10651461634c91838e421c3a8c0c7d91ee220247b7517f8106085c0fa517d8fb201041fb8e72a2f709b48bcc147037945de303917584da37aa8b9cf21162945c67908b10a2df35347f08e2522b945b63be90e4a2d7114c3ee5169880a0d3c1d2516788261cfc18f51658ef21dc28b1c13303e945863d5867b0e993bbe6c5910d1ddd362e4c981371329436e86d87dc9adf35bc0228d8aa2bf2ddc1fc8b74a2bb30a46d9515b8ade3d1a8acc171090e11aa8abc7dd055645562438f8c9b1f363c3ee51538eba1d6c69a515187e60fec3f4514f82f605f43b6514d87fe0f8a7bac3f907d61c3a736c7db017639b271ec2ab1c793e967d28fa31ee9452e04f857507514526209873b075d451e24b84890ee1451615183b51f41450e4b8810d12dd45061f583e2a27f19e43a6513d818e1c3a89dc2ab080a0eba89cc0351ed934462d78d110b5144de3de84e9075d43363ec85b90a8a43347c2c8651f0944d62dd85bd0fd5433686687d89d4734d42a58ea2a26716dc2b585aea26300cc0248f6ca25f12242354faf8ade3eba700c7d90cba151c700512d8fb605ec13a8df6a257014c249814702f206d2894c2a71efd449e01c8f6ca1db023c87651258b8617043f551239f1a3d941518cb91a65438e5938b3b1696438a890c33b1a65447e26f84c0a23b023487650e98fb609b48744d518f72354288dc9f103ae27ca88cc9df1fb53b5659a8d73968e2d626cccd991ae63b5288bc08520894456588911395ce2bea63ccf891ee63e8c63c8d32a2232f0c3ae8bc4a21f3e2463c8f72a21b27c40e589f2a2172d4c1e18b549b231f746c8883d1ec944265d38bb8a20f284c50d50f99df643e2738cb531ce22d52882c11b1a6535463c18d50a2071df43b6510185523e3287fc2dd05ae34ba87ec04b036d43ee27587dca1f3173c7ac50e3a00a40b48038b6d2012362487150f792e225bc87ac11921e7047c69950f19eb234c2877cb4b16b943b603c8f78a1d72a8c14b8aa4a1d305ec6fb50e780a64162872cefb0ed9438e8068b9f21b243865d590df97762f2a86ec3cb1a65436e5f4849717d5436680a8ee71a9a3f846d48e251b2d39b63ed82511cd9435e34286791f15435613b87e8a1a7286c51750d18abe3d1a867c5b310d616b2866c5450b723a62865c5b70ada16ba864c4cb1e99431e2b88f46a18b1f64397854721871f642b3865d1f0d3ca627381471e51430606080c51a5d42fe3c087750ee142f623a90bb8082))) (q (q (ReplayFast.packedGroup 6 0x4e0604180f0a6ff09bc1058cad040d4df63ee9155090e4dee6578f66a2ab45543ee4e199b6a386291cc7dd028e48e29bcc21904261fa29bbcca91cdd4dd63549316a6e71a5c390870ea6e3085409f9214a6df18243058d30a6db124c02a831ea3071a5c8c1536b9ae21f6c1258f9ca6cb4d943ee536981ba036c17e5367893611543b7536589264d1a9b1c3571ea54206136817b1bc94c863ec932110c242029b0d31b0fbd4d7e533825d14c93f9e7f389df13cd4d7658f835716394d6e75287ab07154d662e285cb1a694d5e75284a51ea94d566ef83aca6a710748e45351811209640f64c7198ea31c40d4522787d6489a9a7cef904894d362ba8d10999f332c667838ca697337466b838ca4671c841fc923319aa0e1a6dcc7d91a5e43046dc5349853a3dfa9a3c7dd09be378a9a2c7df1b6e4322788c7d907ee010478853438e9e21ec3a95341839207143f4533f8ac23d1a99ecd331cea021c99dcc95255a4af47c953398ee221c43b553378a2605ec1225335939a369c88689faa4b7356c92d53339be61c32998c6670b5d41ee333907aa65f35c43338646a65b1f6c1268e831c814cae0f99285196e36d2994c08903d93b0e67b8ec2a64f153c2a6831ea64b153c2a68322a6471f6c12680c71c814c863ec85650b6e3a6298fc41b083a4b5298ec1f3101e07d298dc6d7261d44b63ed80d122594c660e781d51bbd4c5e370873b0e193b0e77d8ec2a62b0e34407838ea62713446a7526b882649aa988c6a70d52380a987c7ab23953fae3338f42a1cb1dec8724fef9fde3fac51d8a3d146620d4513530d8f5a1d326cac357069e3cd2805c7210dae1c626cfc6a90ed9472e3ef8f4f10f23d428bac7db02f645d28c6ce9b231942d61db83b320a242d2803d007239535766ae91caa01335748044daf9b5e367a6b4cd6913fd3f9e7f38a00a397472c80550eba3962eb2717ce2f16ae2daa6cecd9d21d63654578530b9b3a2bb28e6cd9d15d538be71791cc9b132dbc6c452d581a64b52891d1230fb9389e9128e26a61333f474282971f154c1e289824d018e05ec84c4dbf89ce02546df8c9f075146f6202841325e948ae752922aa47b3a9491e50fb8f7a43ec8de51ad82ee46b286bc69521ad4c1633185bb0b5941e62889078a0a7414c3ed53038dce40c2980c6050ac63d1a845c16121154bfe3ef87ab0f3d40d616a90349e1b1f7426f8f0ca5c70b64971513980a244e2937c41f24dd4bf6167841b23c54bee37190c6a4171bac905525f97862f14760925ea4d349a43ed5089883a42226a8c7431aa13cce24682771e6542a685487da999b1f746668cdb08754be614b87d30d01369e7f28da6a5ef0d3c20282ab07594bd63928712a5e70d3c89d52cb8bfe4b2a978c6a925df1a9c69852ed8836107469752eb8c0e3d3a974c7df1d023d32973c7ab0fbd4b9620c87dca5c7106c89452e196da362296fc17925bb014c7b652db88f6353a96cc24f048e1fa296bc7ab1ea14b5606a8d2ea5a7031c07852d18ba63d62967c26d0282083a966c24d03e14b2e2b19270a59310341f152c781a63de2962c0c9019a34ba961d007201144e605c816522714b0623a918b24a54afe3928712a57b323464881f09e071f640418f02a5771aa435392a4a5732d6495bd1cd16d238ba95ac65725394ace6308c591cea024485c52b18eae2f12730c9f11cc227ca957cca104214ab664c8c9f03e1325664a8c9b03e14aae3ec8dd910c23a62954c5e70cae4a9432352a78cce191a952c60f0c1a34c2951c6f50dee1d3293dc09f24f5464e6308c5f21ee467c3ec515d97462e9c5de9013202a35348ae8e251fc2464c77352a18d421cfc386529f8fb6097494ecf4510ee3e0294dc6a10e194a6633d8f8a9abf2c1c4238b08a04b40946af52978d4e35c272ec6991cb93e463ef8f4d109a3e42921c17b24854a5639f85a8a5271cfc3928718a52306a440181a6a51f49cc69886a70e19450e8a189351b3225748cf80bb128e368a8a1c7d9129224d48a1528d8abe17fc938528b82d605bc6974f899f121f62944c5d70ef61d32943ccd91a654a160f68c9703e54a0e5178a44a067034c81952818fb225248a150e19dce472c870527f8d4e3e2a73ac2151ce949f63ec804104b23dda93dc2171f2549e61ad9277899613027b2cf8d19a23d92849c7d907d61f640629092a4eb1f7c26f8f98a4e71b7c3718d30a4e31b8c2b98f46a4df0d7c936c293058a44a2935c2c91af9461639086d7230a396469852699e96206c6fb52678dc21cec79a5265864a20ec1915263899e0e2a8c1c6d7230549866978e831ed9497e22787e8a4bb1b5c92dc7250e1d496609981aaa4af294411c8a4ea4ab09440d1525385f620e417c525198f631fc7bb524f816e02e4697524d87f21c4a925c29f1ed549265ae8bcb16da2eec6c49247a3962eaa922c2ab1f41490e24781b4a4830224919523f852a34ca91ec7ab245548ee41c838aa4731f742448f8ca46f3a842d8523588a21f72844c177211148ce1fc8721071548c630887bd0f493f0625881331f8148be1d5883b075148b61c7880b071148ae1fb8089071548a66a487eaa44f0fe43875225809e123c1918c811c25488e32885671f0d488623a92189a7f454c69f8d32a43f1c4c6c18e7ca43b1d3c4368754a43734fc1df8d32a43301040d04e7b8592) (ReplayFast.packedGroup 6 0x34ba7a0c0bb049a3d02a4bc7210d2e1c62a4acd31203f15c4980501da03a3c8480f5493a036407aa48c0c72541523e2fe85ff1a6152361f782f6a5d71f7c3d892eaa9171d142ba85aea913428475b5487a5e249727cfc5430b723e7a84dc36507de426a83dc61120f54cfe307933ea90b1f6c2f38f80a9071a8439f8714a22b2bcc56f8f21222940c67429030a67f15cc99f54819ae23a8a818c67b206151fe33d9030a8fb3bb48b74e7196a60efc5aa4ea38ef21a3c3b9517195e62ba457d9170a3131b348c45133a2663a8a681cd031d45399e7338718a4372d4c5aa910b243639c27d7c5611f5d51ee33e8ea09d3f13b42708e9ea8f34de4833535382664d4aa3bc4ed09be3d42683cd071a0a3a842d98863226551d697894738e761c62a38c1331ef943263ef835b219151be35092929b6336c43ed4fd780663f5a6b7d01d203d36c612482671e95429e2a690a69d8f37047634fe19fc2389286dc6cd0e764bd29c5c25d04963e0272dce5b21d64e2c86d515d9cb645729aed35d1cb636c28afd35d1cb6457a8c7ca05126a463a774ce5b1dd1407e9ae901ea6bf281449a935f1add3f3649a8a051f993ff69ae8ffc9c634d747184d6b926a35aa80ec935140a40727e8c935140a3f427e5c935140a3f2a7eed35d140a24d49af8fdc9f9f24d47e751cf926a28148e74d93926a28146c94d99926a3662724ca051c913a7650289351d393fa65028fe89ddf28147778a1114493f669ae8a05126a4d7c7ec4d4d9cb63532712ce5b1c4951b69ae8b26a8d728145075469940a2832a33d35d16514b1e047807b258d519602285f5034146263509188a8a31da432351f19ae23e02721ce430b5d3f5e0238f6ca76700e49d951898e4a46227eaca0526ba24d47ea901f26323f5a8b7ce5b1fc645ba676c135252232dc0f94d41a72235048a9545d9d4a02248eb508f827e0854759908f0411478e0208f769f6304dc3a7539381124e4aa1ad435017e3ec47418de723c542ee3bd85e70ed9518e23e81a29f6304cc7d85435818602fc1168235209250d43ef9463018602fc82487df1992330c85d86ed0c323d3c81b8ea501120fdc1c350bb9986331c69e80c3017e4124a1a8231047208d46b890bb00821a5c6638cc30fbe34f43548e0b28be0fdc7e982f708fa4d9c69e8e0b19863324a2e943b01120e1c676906323e2511a85dd4450eda11f41fb90baa8c73a0c69d8ca328c602249c9921928a21db290cc47d0ef64862a31c7df0d521a9c6f98e0b1e9e02249c95461a7223da2a2fc7df0dae40daa2ec4e926ae02248eb523989ce48e2a2dc49709121daaa2cc73f0d421c42a2bca05126a3f3c8868e489f933f246d7545588fa1db2a29c7df0f5a4baaa28c63d0bde37cc7a7544f90820bd2a26c4130e760e9aa25cd331b6a0a3c17e54498ef61dbaa23c3570dae0e32a22c7790ed9510e66e9441997634ca83ec6670bf641f2a1fcc7318fa38faa1ecc9d18fe4a1aa1dc40f1de150e60a39066a86f32dc0fa5435883a106c7415433997232d40d45431827204bc7be53199abe2bca789ca351e2541d683a93191aad50be2888f80a36b289c51991b4a85b16b42bf8d60a8570a946975429807e0ccc9295427807e39eaa12d2471775508e34e86a31a6150661fb9418a13f05cc84f54219d2e5052a0fd0191a8d50760199252a02f026c1aa9016a83732bc65d9066a83300f41805417a0424092a0ace751a66021c0fa5413875a205c1d754119bbe0d4c1c8540f8c0e1f6c063816304a245daa06c7d9010a0fdc7c4540b84b245faa04c7db0a264e3aa03cd3124e63e2aa02c48f05b60c7a6cdc93512ba467c6cd52819cea083a6d1c9351b464a029c6ca1d145e4e32719c4e11c65500e6ad870ea803473457f53ff8d2a1a6c69853fd89c20d4c2658de910ae385a9fdcd2f27f3026c1d253f78ef21d529fac6030c0a34c29f9cdb50442462a6d1d19f1b454fc609b9220a7df4b54202939ea7db0a7c2078328a7d705ec84c53e98fba41241559216a7cf41247d853e58bda3d629f1c1370e9943661df870121b14eae3ec810727554f8615584e71da14f7e1dc80931f514f7673a81f2a7b72c1c75e8b08a7b302749e753d79b5e291452c53d5896639029e9c3511a5d4f4665b8d32a79f0e9442483a6a79b1f6c1258242a7973b5495b53c99bbe45141d580931a6536be9af8dae9a8f4d7c6a34f15a6be3c527f8d35f1fe135569af8d549fab4d7c7ea501da6be40727ebd35f1fad4f1e3d39134a78b34cc6ef829507194f0e3958718a7833a947a853bf89ce02541d450d9a1b234ca9dec35127770a6c7bf53b987f21a846fe53b78c5218b42d753b58fb609b46fb53b3819e01447b65117871e0e2c14a9116a763130c2639340a75f1f741558f0f195e3e329d6c4c71a9d4eae3ec803b20554ea6209914927464a1a9d3cc87040d4e966438c8b07494e8e1d78c9307494e8626e84e91ea94e7e1f3834f07c54e761259098a7372c048b94de18fbe1b5c6f053998fbe1b847a951b1808246c29cbc6510c8d4e561b580991f79441e5238f131e3a441a9c9cea50f5a07b29c8d23522d634ca9c7c7db232e206c874538d9c8e29129c5cba3174d4e2623b874a9a7f45ac69f51218992353a684cb071612342489053878c9619643f5538587f21c8485e4d3fa46a34fa9c1cc951e05)) (q (ReplayFast.packedGroup 6 0x417e029905eab9f10141f155cd8c0e193c7c055cb8ca23e02ae4ca451e29571e6d68da32a1957166d195391291543e262950eab871b5436c95c19ae25462adfc04107de3dc2adecb1528cd56ee34791649e3b507c78e9588ab7311f43a655b78de21bbc9f155b583864a426d9c2592441529616b94a4a1370b4484d551b8596546aa85caf31e42542a6a6cd4d1b6556ce3288646ab63181c7c74fcd8ade16a2a8fcfc92a3e3f32ad7cf151fe154ce02095329b132d646c455238176548aaa8c7db04da5542ad6d49f1b1156ae9858afeab532d6c6c455a79d023b1aad2c09f279d4b260b694709e733ce4964535382da4d4a732c4cb06a639926cbd1ef1a653d3675287ab1e9936a66d48d96ab374b549ce53f989c24fe270ac3531c29432686488552b35568e42a8f4cab43062471f552384a2058ca91559f9b323f6aacecb1528d5564e1b29592ab370d6c70a51958fb6058c8ca559989920ff496d4e5b95fe2c54a338fff1cb5565e02083ef1ee55656265808903e1437e5a6902321bd4e5e2fd9396ab2713747c74e5b95f651aca728b4b1cb556465d190269faf3f5c697558f809a3d72a83ca13143636aca83558d84b207a4910558b969a2d72ac4ca131f96391ca0f55878e761c4aac2c4d3098a3e62a70d379069253829f9d3f3043e462a818c5ed206235c26e6c2791b99560e0b594e8ab032f0c69f8bc49ffb1ef43d24d9da4de36ec697515da1d6457288bc3f7222d4fa66298c4f27d14f9e62993e6a0f7195c83d50a78d22429a7f8cff11b3935566aa8d9c9fe73fc47f94da19aaa3fca6a6cd4d1b4136a66a68da8a8cf519c7fe557fa8ce2ceaa35d467167135a66b4946a9fcf3f9ca354f1594be3c52a34c9fd28d14fbe16393eea7531cec9d44f979f2e1f7aa90d5210fb53a3e12e8e8ea9eb53d43ed5517aa2e1f6a71ace350fbd55f6a7a87da9f3f3e7c3ec557b8dae51baa3fc6cf28fd48e691c87dca8cb11f4a3253fda7fa1f7a719ce330fbd3b0e6798ec2a4d71cfc93555798772139c1a78405012a0aac1d8531ba6361f7a984ccfb261154e6a9c87daa9b71b64a6d512188f644829cac0b727294ef614893bca6cf11f49b34df59bea1f726c2c0571b09510e64f9442aaef491c8ae4d47aa5247227cbc4cb1b6e3e5a80cd0191a8d437e5ae8b5921bd55d62659350aae701f40f6535992e225bc9ac90f6aae301f49024f7f85323dfaab7c25d04a23e029d9c2d327653f0e0408fc2aadb058481c539d82c64e72ab5c16502c234ba8e7d1cf1a8d55a609a819ea76705949d95567810e3e4aa55d2c316ba52aaab2c6a10ed5558e73a820caac317ec323555f840e3244106555d826e4a42aadc61925e155665228fc8aa6b54d49c654e1a9c239d2aabcebf1b5f04dc0f64fcd9f9a36ba911d2230fb155563bc867f0e99554e39d8712aaa31f6c12591b8aa9f3a5c265933caa9b1384a44529b8e724a6aaa5c7db04963d2aaa4c73b292d551e7248daaa0333f447239018aa8b1c8434b8716aa871a5c39d8718aa831cec38954758e4a51d2a9fc47d26cd35ce6b98d88aa7b069c3fe81a4aa77027c2d74d8b9b1651a299ad33528d151b6589946caa73199ca7a5537a08a0692a9ad51f148954ce1f78300aa63277c8868fd4a9470aaca51552f9b6a3ba277bc41f08424a2c77b552d993e0e9aa95c69722c9535620894d4aa5304dc3a9552787fe1fa2a92c6631f05548e13a8244aa4317ec7f5542f8ca250ba980c56f2601529e08894a6aa3f3c745135513aa26351a9accd4526b154760d481370e99546e01c82faaa331a843b555178cce18faa4ec1c5293954568758bbaaa27531480c551195be2bcc7909492aa1f13546f4550d939a537e4ef910d29bd3bde3ed8e831ded542e57d94e4aa13199c0638f42aa0f391c5225505894e07b2a81c7210d2e1c3aa80c34f1aae3ea2a7fc34f1aae0ebaa7ec03b03514f3613693cca9f709a477f4e5b96ba2cd49708b471aba4ae472d54f994ba3c52a7bcbc327222f12a7ac5fb0ca23e0a890c4f707da4482a79cd71254a199c7a15275a09249d2a46c0412919423e9b8908ea9e327eca3453fb88fa1dba6bfcd7f27f553be19691e6a9db420c9c8530fa61e1f7aa75c4c50981486e90d92b8a9ab0daca6a54e98266472271ac4cb1c694fe61b593f8a9cf025410854db8ac6536aa72cb1128d9538e02092549f7f15a47df54e186864de2a6fcfdb1c9153766488c9f245d536e2ff915aa38f1f6c05d91c6a9b33f4c69954d7865a3daaa6ac0990749534e3088f42a9a32c1c8af54cf83de208c0f854cd826652daa65ce491439532604a90b89d5b3ab473a54c792ba467c74e54c59c9236b2a61c34f2983377c75a50d996a62d5488590d89a0f15ac6834e259b0e3cae7958e24a97f2ba457d50d98e064362a5ecdad283d52ee588946d166945c68b8946ca97319fc9fb54b78496058c94854b588f61fa2a59c29f065a0c9aa58cb4725713ad61d783ab053e3ad2a57ca591b5d47861d793a323c152b601f833305f552ae970900d248e2eec5e58ee722dd52a63ef936f1bc1529e08987e8a94b0a947bf54a3a74636d2890c25b2241445688a946c9dd30bfc40182fca1bf40246c4900d248e437c77454a1978635045e2549f966e2d1c71b8b58a93b095c0d1549b9a6252662a68d60a20b04548824ec79d8e) (ReplayFast.packedGroup 6 0x59c14b87db0c0e4c5c3b487632b9a55bc9f8930ca9931cecb4b9699096612ac27a85010a1e123c164804108ea104c0b387db0e7e5324aea95d304ba193c8fd91ef293a41140e48d531d69532666a8ccb2291575624781670fb6181c7c18e532d163be4aea8d831a665374a644d838386360ab4bc50f0fb6181c28688570fb2572cb4b86eb0dda35c2b4bc7db0c0e572c164876927d21c32b4cd69907f25a5c25984a709ea059c24782c92d225a641fc84b3094e4e140448386ad231f64392872b071e3ba4ae983312d214e161649384ad33143cb4c86eb0fb6181c37686d70966129c27a85012d3648b483a8d711e2d5a6e3ed87d91ae2572a6c1c13b03793c5e24781671f723be40de968b0276377ab4cc50f0fb6181c286870f2d3214343878f170d2e4832b4cc7d90ed2572ab48d6911bbd510ea2190b8ad2f1434b4b86d71e7e1f64b4c93851b055a6628696970dae1aac8e9569788ce143c28696970fb21f6c30395cb23be1f6c37586ed1ae15a5e25984a70a1a4834346873f0e220fe40448386ad2b1cd438856939df24132b48c13b21693b1e1498c5718a2315442b8ec6ad1f3be40278d330cce39e2b46d0a921463a4ab45c167091e593ab44c25503e55a1e12c8e75267604d47375685852a5042805c68d2015592eb2587de9da31384768568390820c82856d0ad23ca47b2aeed5dd25e15a063ec83f723e5323604392ad0721326664c8c8d0755500e97894029cd71f6c1288e6aacff34bc6f3967da3824b72b16c1632c5948ee91d8388acf7327c91d9676acf33f944ef89e72be9441e50d91b5146a441a8f4c69723d1478e3ec825123c537663ec85670e4a3762b3bcc9f192e0e22a24cea7289159d684a8d309f430d441548fa0ace70ee404981051f25526e742949aace31014b37c2ab274532fe02b8cbe9d3b368c7f289e729e2287474e95351c9159b63ee82a9083648e2b35cbcb22df3b9c8b756698fbe1b5c7a756678ef61db2b17ce752c5d547e7e5951ea39f289c8e756658642211419356638fbe37cc7a750dfa8d6400486f56618bf6413ab0ccc4d1b6e02047bc511b93e227cc88d9618acbf18447a9565d9b6a494ab2dc607299d59661ab834f0e1d550e39586e12a85595e3768d70acab0d5c1da922caca7377c91656519df61dcab27c1c7009e3932ac8c7d90112096478854bd9426289c72394bc9c93368c7f289e729e23f6c724950714263f2c7238fc89ddb3bb4ac88bc8ac9b0b2482f5371a6e234cab25c4df1bd159263ef87ab1e9d575e85096292bad591e72e93c2ac8b051c78054738d9a51cab21ccd9065553b613a8f04997f32fc0da563b8cae3e02afecef92bf955863339560a0bf417cb1d87df0f5653b492e86d71e9e185c30c92f0ac831f7c87d8f50a9db1014b1d87df0f563ceca768f51239613b47a7861920be123c3ee82ab083a106c0a38f6921065904b0b90970cf64874228916b2c09590684190a1040e36d404d832b2bc7014c69754edac761b5c3ef55db80a60caa8c2c6670c22588ab03ce0b1e9d417eb1d87d91e76417c98d87df0f561b5c7a78f5109da186430b9607230a123cae9963b0fbe1eacaed87dd29da051c20e841b243a420ca7d867b1c1634dc697809b2172081c10c82151cea09ec6da96292bc63c2a82fcf3b0fb21f7420e841b20bd565e3ec82592b2d58fe04f85b0ac7b026caf05629865a58a2b1dcf3b08321f72b1cce311ffd58de23683311e15580e20283652c0558d672e870eabf70cb419995faac6739d487d5631827634cab17c08d217158b69a081bcac5739d419e9378a7e741140e050d584ce4352ab8c6572ae21f62afdd5fb27e558a614f83289a8319ec9444e9ba3163a6c17f4cbf997e06eaaedc2c92bb5589e3ef86071bc1576e24795db2c4e35043ef86d7052e1eac90e8f4f1ea2185c30c84ed2c0e574ca76c7dd0556051ca768f689a831014aed87df052e123c3d5921d1a8258a479d4d418fb2195c7cf87dd09ce0aac0a38f692c1a45ac6a08c592c0958a666187dd083a417ab13d5db26354cee73a933b1a65417e843905f1a5d589632b8f80ac47195c3235621a8464a4ab0fce75023a4de2b0dc17b2c355876ae88d2f00a63792b0dc51308d558660e88d32ac1b335cb0656179df209b47ca5615809e0c92b09c04f064558463bd874cac1f045c08e8d32ac1b332c7b4560b839e07343f452d7a5ae1f7a7d3c4e304f63e9ab04ccb503d53e5632b8f94ac0f1cfca118d64ac0b34cc6da804f0655580e86083ef07c5580639d8f34a92b3714a4a55d182fe5742affccaf1972484aafec149036957ee11282231a6557e609d8210abef39d410855f5a21a53c29d7c7dd09ba4eba958d2b1178557ce02b91ecabe34bc438c4cd39996334c192533b81064ceaaf7ccd51ce957b63928f72aaef04747ae549f966e2e8ca4f8b47256e2d7c97090092aed57ae3ee84dd22ad57a602b9264a7d31cfc209848f0fba4fa46be55e789b650eaaf2c05700aa16a2af1c4031d35578626f8147040d46ee26f91baabbf193c9fa8f80a7d31f74029804f0e7e137415593e9275e39f46e093a8a507286c94194ae9dfb11d477e51199b4e4464a3455dd8ba21d32aeacc632ba93bd63338ef4abb73cec20c87dcabb31f7426e93e8abaf574c75b55d599aa3ad2ae9c04f06664992ae8c1771a5d)))) (q (q (q (ReplayFast.packedGroup 6 0xc7c02b909ca0ef3be4276849b2bad3bcea5182ab065152961ed83e121555b9624d876ead1f5a3cb7294a51de642a477c87db0e161aac35086a90d4e179ca8483d90bce1dec3b790770936575a779d68f294a1f6c1ed83e10d521a9c7058ef2ad1f5a3c65394a50fb6344c30192f0ad1f52943ed8ca70c9e5212653cca72d1d4bfe8608cc325fe0e1ab47d4a50fb6022c1ec86ab0d421aa435385e72d1e389ca5287db0bce42cc24d848f0ef61dba859d68f294a1aa435387db0bce542435083db07c20f6435591a09c4f1f7c70594852c7609743ec8cb303e2430410b8cc52a9b36d489451a1a34258a4ae9954d1c164152b47d4a50d521a9c3ed870b1d4a132cb0355098fb64a7495286572a121f62b03d6070fbd329ea528ca7093611743ed85e70ef61dba653cca51946329c69d94a50fb6022c1ec86ab0d424bc42f38d131f023d0c12e8ef903ea5b1cb148e749d631f7c6518ca70fb63d3c7a990a920c64d6c27683871d62335477c968f1c4d5296a5292d5216634ec06991c1018e1f64ab18d3b0fb2157c9785563aac615849785563994a328c69d808b07b61c2c1e892f11a2641941c5838703da07bc7588cd5049e08a49e88807093241d40df53d1837a5b1c9e850b3a94a4b5469d870b0fba050c9788d130fba42cc6c75129864e201c19454a587b60f641e894a50d420f641f0870b07b6035406980c70fb2158489487dca94b5294045870b0d56330c6628387071a3a9435087dd092649bc1948f5123960ccc66c84e904da051cab154a585265292894c6ab054e124c194831f18ee44a482487df26364b5c274826d1d66528c1969632a2531aac89482970ef63d34aee56e98cbe3d5ab73c29706f236bc3a656e587c21aac77e53bb851e4eeab71c4ed0fba051c9d3509f88ea01041fb8e7b059247bc9068293213d5b862658089070e0e2c6598cd5267531ee63d81a8adbf2f1c5fe947cadbb02040f64f61842a070c7b056db81124d441c3829727c543762be85aca2172d5488590dcadb3181c3d68f54adaf0a548f38cd926295b560bd8513263e44bab69c293070d3fae3ed8d710c223faab68c04f03713b6613a8ed8a9a7534c3ed4d4f89f6353a87cc5d921f14d261489348a3ef133c1e691f6a66f093499b56cf85264b8ab66c17b091e09b4b1855498d9a5522a55ccdd17462d4ca5556cba6f207cab64c7db0ca24fd47c056a1ad421f72b18ce4d037a013cb1856c7837a31d40da56c58e7e3592b61cf4510e63d0aafed5fd2d8320b40db56bf810e5af61dc838aad77181c74856b989260154b41936cad6f11d4a7151aba18246ac69756b58826101479a56b38fbe5ac637091a4ad5f1eacb3456ad86ae1b5c98a56ab87ee00f49e256a98bae1eb43a956a79a5e470402981c0ad4b10146be56a38fba4124b50c2a126c95a7e6da95fb2d37021ca6751038bce440a73fc6e3253532f675284cb1ea93c5e1258e969e6f104c73e8807064d326620984090e214dee9bd8f8ca65309342659328acef132c659569d8c2a456a866c7d90e5643327accde5037a31d489155059e362cb29bec7dd05564df2b2ec28f269154d6a9a95069f833a74a57538b813a42e2763c295060157e610a95f8a83b373ca0e8d2ead1b443c6ef54e1842a085ca708345069634ca9f4c48f27d15a5e6978081247559ee043967b299d4fa628787db0a1a4fa423a9697094e12ac42b968d27d2143c3ed8ec70c32185c9784ec788ea1aac28794292d2e3b1c0b387691f724e2c77c8fc12a9e0cb414a965d2a3634bc69c80812a0a06447ac81bcacbb318463186972cb95a36b46879b0e1e0fe416492ef284e39d4b2d8087275e34cab46c4750592059c977964f2d1a40ecaa7568d9cea553485c8ef9012a5a34699542788ea316462d9426accb0fe46ef923b071e021c91f52ef865a0a7c977873f1cf94bbe38883f923cd3d66354813702923d6497751d3866e4de2920cd5722954fa634b84a72d2e14349f4920f0fb209640448cb32b2a12cc79a870f244e104c9209233193e34cc928803b23a63ddc639966505561f729f4d6970966129c255850f0fb6143428086d70dc21bac376879b27d20a5cb4e81672cee143c286879b0dc21b5c9f482970e561c4464c90511e6e3c5a64cc4ab09663f14247841302ce3b1c2538389193202047e090451a5e014c72656778fb20224aca9655245a32ccb3b83b707664144699803b091e3c5c027909703723e6c65e8e7e9e6f1bb43ed86eb1ae13f161da829f22914fa63bc850f0a1a1e6c0b387db0dc21e4cb4b84b3094e12ac9f193850fb238ac395871108264fa412e903b1f8a428479b969aa7d3129cb4b885703da02047e08f3d27d15a7612c90a320761f6477c90a10e561c44b45841329815a6e91294c0a70b09649945213a08a34cc09e9212ad23051c13c82109aa731dc69954c98bae4c328f8d1df0bda17bc6f94f3f8dae3cfaaeacc972cf55a663ec81c3208a372c7c4c0851f115a5eb4b850f0966129cb4c86d70dd61bb43ed86072baa47c2b4cd69929925a5c28784b3095613d4280850d1aa61434355870c9e6f5a2c24781671b0653046ef8313245e3cdc04d8f3cabab059c23a804123f64fc682891169aa7059c3ed86070e1a3cd438983f908ea010417c876906625734ab7949d216202546a9922ead33143428796992d2e) (ReplayFast.packedGroup 6 0x1de43b6574bae8e5d2c3ee8231272e44acba1574bae9617b42f7873b1a164a3aba7cdb52e913f467e88e471f915d362f7928eae971f7406980d520925d1aba4c2951dd15d1e7a687deae8b542c59a5743a092321caf05741a6824a42b9fc32d06664cf2724d10d1c91541ea83938d272e289aa61c40529855536163954cae7b13b49ab573ba7a2419ab9cc5e72c45331e6638c6d1a5d5cde6ef923aae6b1cacb9988890e21483e6f9920ea35b015c8d657338d2e483ab98cc9f0709429e2f790a6a18f1ba4863572f823202147bb572da0ea58c2aa9c6e12aa55cae6588ca92e1532be65c8caf2e1531ee0e396d09a17157c97d55618d1a37f2911c7d90e4a1944911956129b6342c2f6940298e331c46f88c8118f55ca60418db526d15c9e35096c4ae4b3be41368fb8ae471aa46b0545793be1f644a3919f28ad457697092b71aba4572b90c475059250a2728c7db0bce3942b5ec0852d794956699904500764952b8fc6972889440688087dcab8b5714a86566b9776403cb35571d852a0bf27acc7dd028e1224b3680952ba23d6272ece5d0e215c6e828970aae334e449fb57178e8a3bd26f1c7dd0552378ab8ac17305aa449ab89c24b208d5c463bf874cae1f036406b8386ae1b030c01b967cae1706f440381beae031f6c2fd9700ae13179c3b657078d4e1dc27fbd2a12e0a2bcc7fb5705a542540c5798adf28015c0e2ba873b0cce16bab80c7db0bce545a953c611254d5bfe37586ed1be63bec6cf54a98d4e1aa4a5454079a621a14a0356fd82c6538ab7dd3d12df304f46994db382ce36cab7bcf4d0fbd5bd66ff9230ade70224b3b56f189ba0d4c8a256ef86a63d3ab76cddf26b559263ef86db2c915bae3ef86d12c913d363d694feac370b44b0d563388fe12343f4568dad1a0e2aab1c47500823c629b6c41105564db2859c1690936593a68fc5d70ef6347a713c63d29fd344e04f85750411461e8c38d32a49b0f9c926547b8ea204dc9c950df991e42e28b8c34f2d7d52be3ed824d1bd552f695b8e3716b1559e04a9566a8ff1a7ca3f55a38fbe568c7574e619d4a1e92653c6070ca241b2696c4e71afd402e39f900aa0ef09e402a81c09f131f646e58f891a6545e62449178add337cc3ef52aba26234ba975c7df235e4baa897c167225d5a9616d96a4a2ff09348bf51438556417a74ecc5f18b20d5c6ef922e9ad335a44f88fe723a2273441889f2a1f31f641fb87309d370b2474d56e786f65b9aa42d29729094cde0639336acc3199cb3056759cba59d2a8fd51f1c91580e1639602a8eb1b34a3a532f8c224cbaa4dcd71293533e667c90f8a35746ac3ec4d939b263a72b3ecc512cf9595636b96549f83364c7e05625ac4a1f6a7fec6e11ff95b8e3de96e2ab9b57343ed5637859258daa87d50f0fbd56feadf87d89f2b3e543ed55cbab961f6a77ec2c91df9566612f9598a19343243ef4e159c2a1f7aac9d5930fbd4e5e3339396ab0b56143ef53fb88ea4fea8d0c49b0f093e3e21091c89c5b1f7c7168f8ea9ff1f7c7aa888b1e9d5b0eb6187daa7cf1e8c3ef5673810a59cab4ec6ed2d394a7694e87daa1cf0b74873533f8da64cfa80fc6d3203d313e62793e6a4ff1bac93f510ba2162d4aa93d52729fd4bfe9568eb1810e48ea88dcc6318be446a82fc4e7074d48163ed86070ca23e0281cc041207158ee0b1917aa90b17bc6b885ed1ab64a627a5cef90cce081aa24c295076a4c52868c6ed21a1470e04f91c29bc7126c3ee84e71bc55a3e75287ad0112484263ec04b037e31f40814ead9d5a08426bbcddf282531be6638c6f1aed54261948c77063d597eb2f87deabbf1f6c2f395dea94b1a8435386a907b61c2c1f083d907a21aaca52950907c25a3c3ee931f0ef6512470f8f4aaa131f6c2f38e0b2bbe5424a42963b0fb2481406080c50fb61aac82f8e811e9e3a940448eb125fd48163bd876f0936481425491a0a40b382cb0390371d4a02241c392051986328c8604f4b84da092c7a5568f81a60354b4790490fb95a3e35583d907c21c2c38287092d1e1a5c35094a52286035406980c70fb2251c95580d112ba1d7c3b38bd32dd22cb42dc85b723222e8c7f2919f1ad63f9c77785bd1e422bcc56f8bfd0fba2ed483b8d2d194e1eb43d487a71426398450f94f113be3fbc88394571fe6541c7fd8f151c62473457f8b15297a1c2c38294a5018e5a3c95587dd0d560f6438486970d420f8483b85990b3a329c75287ad1df21d9424d83d10f1a13a47a38ef125e234ec71d92d50c52330c847824b1dd24b6cb4f54bd9ea618e49888a51297a52bca889171166e38dc86f4e4f9a86393a653cef90936472c7a884e92bad4f1e3d493c6a0ef1aac1ec83e10e161c14384968f0d4252948a180d501a6031c3ec8947255603444ae875f2dd22cb45d19077176a16e42db91911fca3f9c77787ad1426287c7f78bfd0ece2f4c8cf86a10d2e3c845798adf0d4e1aa44ef967928ae441ca838ff31e2a3fec8e68e3115fe2c54653876509361a84355878d09d251ec8ad92f11c760aac31695e5063d51ee82a81471d6608341038217013e36d4af28df0994f3d4c9888e0b14a252bca5e951122e22cdc71b90dea0ef126c8e58f5109da09b4aeb56e989361eacb7487dd2092472c7a89077194e348c75f921d0baa51ea653c4ed0b7616f46fd82ab22d2)) (q (ReplayFast.packedGroup 6 0x15439d86332256124c0a39345036a1b8438980570b06433aa52d2d50fba5cac11c82350462529409b91c9256638743ee92d525665cac1538493028e3e3270ed2c51c3a44ac71681471a5e4a9c9d352b389da137c3ef92b327314b6e26892daa94b1f740a387dd2e5608e4a528231046a5cac3ee92d529d25cd46a1822d1a0a3a943d6973f1b220b1427382a724de0a4cb588ee9041a3bfc7c683f507e23c8a6c8c4e72e5608c49628e1d254e44ac9d390909a0b1b84b95823128ee48c49d3820d040e3244682873b240d34166a18db51bce341468094ff1b22454c3a9874f08fa0a5ca56951b1a6649b469754a58fbe137c7164f2384323c8a959c6e10e76481a936c3691efd4b5606a87dd2e56560c96a8dbd24d938762f78e1ca10b0504842555786ee555a942d28527a207caba5d5d32cc95cae11a82312e561f7cba580d12d621b8494d87dd028e124c83b84e7028e4acc10380f72d720a84822545588b25152b6ecdb50926584c8c3574bae561f7cba58235045a1b8439d96dd07be0f64a5296dd2e561f7cb58873b0dc208d411887052ec23a948328e271ea218e427687dd263e051c3b582072eaa4232bb0d7610e4a4f0cba5822d03e60854b9f972b0fbe5d2c11697610e4a4f0c0f982151dc25b741e883df2a8648fcb6e870521764c7c3ee523fadc648faa52c719294a1a8435386a92c82382cb03945f1d4a1f749e1928518e2124c8c3523fa47e3ba2b6ed7612e561f7caa1873b0dc25d2c118822d26ea436caa99317240e4f0c1fc86ab20ca5b7494281f303da1f7410a808b0926051cb9f90c7251e34ec7748cc3052a4114b53572baec25cac8f385ef1c3a4c9cb95976123ce121424c93dd18ce57c4b9a8db50c6a117424d94b72e96132c64296d72eb208e411a822d2d960fe496d8ee90d56331c188830d0ee2328ca6681f303da51948228ce9011637449a094a728095b2e993972b2ec2479c2f785ed24e64a6c242849927ba319caf897351b6a52dcba584cb045a5d4c38986ab1e6e3ba466283f507e24b1465196caa80b0f147bd51e7aec25cacb9a932726ce117424d876b0d564f7463395f11b6a08d4ba596d720d634cc8f383f107ea121424c84cb045a4f0cb6553278996319c64295f12dae4f74bb0972b045a1f7482484191a6e31b40668c6b1c3a4f0cb7191dd1a6611f4762942d9b6a0a8419254b798ce57c4b6b8295208a4f0ca5b4c67aec25cac86d56d7ae565d8486d84cb2dae1a8435585e70ef64f7411a823118ce1dbc24d95f11b6a32143ee904918d60c9421b81b4990b5d2c1168c85278607b2af8d74b099608b49e1928498cf5d2c265972b0d564f74bb09735045a11649e1928503da36d4642925318ce3a02b6bc5e70ef64f74bb0972b2e6a5d2c11697530eda0fe4392846508b2108c21284cb06a64f0cb6b928503da34cc6da8c8528394f76ba597612e5608b46318c5b21b6132c9e193dca1f7199c954564198c6317c09a9045296d5cd634b97349d2711f43bd8e92adc7071ca5b572b81a6035482487dca787328c9e1972b01a2033406480fd258a3314b7190490fb95b8e3ef86e125365ae43ee572b84625cac3ef86e12dc63a94b2056e38e765cac3ef86e1249a5ac4bb0974b046208b4b71873b2e561f7c370924d19465d8411883df07b60f6496a8d3d198a5b4c0ee90fb273218e431e86170c32382c97895f1285a015c993854d280a322ab71d55326ea4c5c9038e1d0d4e3d4ca7f87dd09da43ecb718493028e077493d82070fbe328c1d0935b070e5b4c66a9200aea34ab404395d51f254f0e39d97612a8647a434b87df01aa034c96a93c31d0234f43718d712ea159060ef9640a4034114b534c8b89361daab95d72b01aa034c82487dcae575cac1fc9553099608e4719572b899604dc11c972b1a72322c642923b240217b4645823925fe322cbb082390462561c3709368ab0f0e5c6438c8b0e763abc90393e502924e9c7a585751c0e4a9a97fd553072e3aba900c73b251e4dd49b4572bae96328cbb08235046208b4663972b1a6e31ac63383531c3a132c900829525fe561a900cc8d24020bf2b95cca3198e5d2c2658235046208b46db8d2f19863234b95952ea6d3568c3ee4e7788fa1dec835571d865a5c7293dc73b18b2318495e92ad192a021c93d8e770cce4a947038646ab0f561c9b39368ab0f480417c4e1d8e7618ec31e85ed251e49cc2b892fb1c3a561a9b4d04503714806b958db4aeb35d84ba5822d0186031c05f80e101be5d6486d84cb2652328c6978dc12da55d86ba5822d0fb2030c06380bf2eb25d846519328aec31f6406180bf045a031cbac8d2f1992330cbb086cd0112132c90057618fb2030c05f8d2f1986332466380c7045a5d64ba5823504625804ac384cb2ec15ca6b9581f5195a32dcb855761aec25ca49b4972b26565d7c737576187f232cc7e98c8d0082512abafccad2e155d7623e804105ed5d6e04484cb2da55d6639d87df0dc2561c90383f928be53fc75280892726328c6978cc92da53d5e3bb865b0e5a1ea47ab535d965a4d72babcaf31a123feabaac057093606d2ba5d74b0c061814baa85fb0c0e1f7c118873b251e0354ba187dcaeab08c4ba585fb0c0e1f7c69b97430fb95d165739744aea71c44444870e9cbb1cac72e574bae961f6406180bf2e8e41243ee57518d2e) (ReplayFast.packedGroup 6 0x4c7e0e191e0a17b02fc7418dcf052642f295bcadf256e2b9ca858ed4ae8b132cb208e772cc9340e11c87dd1a065d14b9587dd286a1f6498f92bf16ca340c2448947176a5a9c1568ba3047208d4118822d1db631ec6ef8efd083a106c9628c870c22199c83d91e915be514473187110e1a34741ab932f1c0e5994b9e914aae8b1f7c20c9744990f59146438de4a63f340c3ee931f047244bc68187dd263e08d4819814328e144be23a912eaeab10142498caf18f64782681cf3b0472340c4ef8d691dde5cac3ee9435128e368cb3c8a211fde1f64b5382ad168208d4118975515be4e34baa8adf2e561f74a1a89470fb25a9c5d18239046a08c4809972b0fba08d411886671e55404e9cc8e37165a2d945e987dd20f6404c68d8ee10d4251f42498c7b2c82377c8b9538d944e3ca48da94392c8a051c04a895d1fe6321ca2b938d1e2a4734a2d80d5209231c435087dd028e025463887d92df61f740a38c71217e139c3ec863b0c7219ac8e4876b29d2126c9e393d11e9e1b5c6eb56fba13a015c71f90452af6375aa2dc0950fba051c2738bd3176a2d949cc8b2d1c6e516c579849318f63c848958aff2df63da4a7b8ffb20922c5491f4c71858e31c2a2dc6a123be0d5ca2d5755ae561f74a1a87d92d4e0ab411a823123d20344baa86671e555d563ee8493287259142738147012a027c7b493d12eaa336c355868f080a44a2b53d6a71b2a5cac3ee9435128e368cb3c8fe51fce2884b9c91b5144e3ca44ae9457271a3c5479d908d046208d4b228c871bca5a9c25a835728a6391c5098dad1f922ff45e98eef1fde3fc45a08ba304722b7c1ed8b6525422bcc9cd56578cfe5c62b53c231046a1f74b9c972b2c8a02540a384e728725a9c11882351e761f74b9c972b2c8a321c6f28bd3286a251c6d18fe51fce3bbcb3c8a211fde46d45138f2912ba515c9c68f151fe202540a384e7287242343ec8bb516822d9495f8b2d1c6e516cb2b86a115be2bcc8e682ab092631ec790912b15fe3fec7b493d129ee2c54ba1923eaeab4594a2297550c7616a29cdc7dd2c8a02540a384e728722ed48e68ae716024e6c7fa946715f653442138bc322be2c1c5848eb31d7953465da93d12d8e3334a7b94d0ad4f1f74155849322763da466e93d098e31014249962927a148fe718946b17fa52ae7ff8b4b295537969768c6b1bc9516e04a8e630e1a1bac6b8871107f24afc0a3945b28924f42b9cd72b0fba3cec11a82310cce3cacb9c4ee18d561a849b64f2b892631ec76d8ddf25e64bdc21a809f1e554f0e02b86ab0556101424986bb063d595e395920b0d2e5c7cb2b8718ae731f74a1a87d92e7247a456f5739ae725cac84687dd286a1f6495f8e37165a2d944a38f3b174608e411a823127864234b9587dd286a1f64b9c92bf16ca199c3088947176a3cec5d18239046a08c41168853083a106c22c8edb258a514473187110e1a0d5c375932f1c0e160c04f85ad20d6015c6ef81b509ce10dc1d453c397a6404c35586a10d4e124c63d8edb1bbe51f49b69172a8fb1944997855f2d3945ce6d18fe51fce59e4510950d143a3c4c4e689df221a531ca9a8f15239a25745798eef1fde3fcc7908ffb0fba0aac8cf8bb51682392457391731cb62f0ca7b8bfd0852025425a83a8a0274afc3088e630e221c3438f83570dd635c4997945b0eda193476d8f251cee32f4b3254519b463f947f396791442543450e8f13139a277c88694c72a6a3c548e6895d08322ff422c846510a63bbc7f78ff31c6e2cb48cf8b410d42514457995d30ca20aac7908aff1bbe39247fd8b1526262b9c718946b2a163ffc5a58ed525862d7495b92e1174e491c5de8bb920262f34a3e8bc717862f14a7b8429085a113c04a943b074e100cb165739a11a1f74a1a87d90cce1844b9c508d8472340a95dd0bb25765ce2681c7dd0fbe137470a5203a40639d2680cd011a0539264ef89cd1c915d863088f54a4db3a940448386aa37015cb3a4e9d812a3a72989c3f5262552b607a80fb279d4afe36b92bea2a7359439286a91ab61c4a791c09520893bfe202832a9c3f1dec70f4d91a08a5c2a9abcea526ae388c7a84d059bbe0a54a6b53998dae4e626a1c40f0fd15cd623e92191e16328c6618d2ea9d316b42d8809f1e954e6639287129c3b1aac164876aa4ef137493b57458fbe13747164d878936123c70f4f2babca560a71cccdd2c094016152905aa42b13b42708f54a0ef04ec0e1970a9baf0d3c1f39448ae575cac3ee544f808211f4a27572bae5650d43ec5237809e071c0e04d45828e5b1c8dd95e119225bea96ac03f038e068a8e4c14700ae5d546f2876aae575cac39d91c90fba051c96a82350462139c2498207041a560c04f8c9127a2015c6a29236ae5747243ee81472e5608e411a823101a2375c249805520ee139c1039215012203dc65b8db506420a84822517395e64c2c57f8ff522e638c4a358b4b200a4b0c8068b5d25c2491c5dd8bcb1dce38e46d48f2b1b0e2f1c5dc8ba7256e2d64ba28b46ad633ec490e875508fa411aa13ce9708ea509ca778d32a39308e4b9591c91cca5ac2959c5e70c8d472611c972b0fbe138471653458286560e24981b4a5ab1f7496a94350fb1529608f8f76a89f513cbae4dd78d424a6c6c086e51bad4b5696a87dd2e5608e411a8231294a560c2498147036a))) (q (q (ReplayFast.packedGroup 6 0xfdc0448dad09960a541c35775a4f61f72bb9c6671b4625242fd95b30bda3fe62f78ff8aee35db48e88fe714a2368487f91191b32257412680bb2e855db6bb6977105922734355877b2e115dc65288da12ee243fcbb9825101765d0abb9c95d1b3259e2bb8c9df1ad15dbe5138eef1c8e3fb292dcd6524b6169476150ff9dde28847f7576daeda273487f8fe51fce3bbcb3c8a211fde3fcc88391b520fa284abb6d0ff1fca3f9c7778a511b423fbcb3c8a20a00b0d44802576b8e764a3aa59cdcb01e143fe6cc895d0176094413a805524c636644ae83f70112104487f94b31d195da630b9486aecf1f6cbb2c6672af95d8e2768f54aebf4d040d155a1999a583417a4f1dac7a412288dc25d04a23e029d5c2d327553b2ea72946d1d96446c80c54eb89aa53aa7e5cfcb1e394eae1f582cd008236e2b4cc72b2ea53e267c4969904f24eac02595a09f870d747e1561998a65862afecef9029257f28e7c0890996484278ecf1d239d4c363bc930ca6570224908552f997639ba9b4c05103693bc62468ef0ab0f0d3ca2456c189c63bc2ae6c5e72b9949ee249814724f609e402a96c0a1fb09e487e565386a6594a76acb411da9365e14a84751b2d3aae26e8eaa9abf542c6af94e4aacf085c1dc9566a25f1f74b36912ea5ff0ce4194501b899637a66f493e908321302a36d4e528da4c6480d545b84f6516a900c3f72da549ee02a849323f9343e2498d7a9f0b1f647c28d0f0b61322e3ee82a726c950163ef86e923495936b2687daa94f3be43138eb69d53092c7544dd19a5e00e4b3f52b58fb6179c95a4faf8c2a3ebaa80c27d2a0133a63d695a2a43b174490e86791a61519604783a8a99b0f241e293409a9f134412d83e91a9d5b2e3ed92a52a2d5d66168850d08d55b5e20c850f24ed57ae0b38c6318be316c2449212a56b4ad43ed4e9184b23a42972d2e52bd54c8e2899322a2af1f749769156990b022474554b78f7a380c7a94e998a2645027c2cf851d3157c6baa8f4298cf377c699829f075d49de1a99276a7bb126c244876aa64f0fe41f39458a3cf5b040da4d7d8e7647a29bfcaf31e423feab35d2472cd53b4605d826f1da202742708411053e4dfc6be8eb31a653f1e7e3819e9d7b0fdcbad4eb3820e0134081567d9d0634bc79e80352cf9457e19c91d29af710146bd54d1820e00ec078533784ea4cdaba1c1631bd944b63ed851322594e060829380a7370d5c1da9412a1ff368c4a38d9921fe25727e4cc5d2d0936b66d1894707ee02246cc895d01765bcc746508da20e53e2931c16320ed479604492d31b9647941e49262ae7316f439b85b0abaf1014aeb4de99d5e215c6f4523f8e7e471272bc72b1cad472662c8c6126793ac66ef8eb11a655beeae98dde98e341dc8b9c4e122e5516e24c95e69afb02546be820aa2e70d4ca6053e789da12b49f3547d9ae21daa68dc2c92ba53cae326865b0fd5404e2ea93589b87315c62887df083e370abaad7551e75442e8f08f669c9f393c8854cd18fba3c349a38cd11a894eb612984f908f64eb2845c42121153fe6a6d872528053fd67fa8ff926322bfa7edcda31fb54e360a39582a06713dc28187e8a1ff04140498102a3fb051c8fe4e5b999633541d74f1593ce53c27e6cfcd1a6148b66ab922ca78302240f8959527814d7603f8f78ae671eb490a5123ad8e448c0de4d0198c2318c6804d0598c631746824e71875e0ea4209909c9a13099413887e898db0fdca2e54c78d1a3912897d3531a5d54d63ed86671f0557663ee84932bb14d8e9788d3b24de34ba6dfcf09086e36fa942ca33148d3296a8491e0a0c75d4c38986e325e1332634b975298d70aac26e93a518d54d563559428a89f1de4a275755ae561f7468184132eaa4d54219843101f24f3abaac7dd09265d529aac0cd019241243ef972b045a08c411a8d031e5218442098edb1db24d541ab8cc928a6418c9628ca3194a4a140da82a326c54d566ef93c91f5203d49aa57559a061cfcbaa54578f0238126becc91193e0eaabaad72b0fba50d44a38da31fca3f9c77787d912ba59e45108fef176a340c2098b41174608d41188af305565d545b28d7d1a065d543ee972b286a08e411a8231045a25744a387d90fba515c27387dd0556104c9d2953508261f7415593a5168244bc20987dd05562d0425a94c7279d44be1d283af2746531c8978c6d209135f651391b509ce4e946be8bd318d61f7c5fe945722f65914a1c8147143a02549e88cb72d8e3da45178d091ce23334a7b91e106520d5c355973328a6497456f8a1326b954d63ef8c6b884241246638c6b063d35f620e92ed1e7a31ac6be54c7a63638dc5968bfd0c22368c7f28fe7233e2574b3c8a21143a3c4c4ef8b650fba0aac5798eef1fde104c83d89cd1db631ec8868ddf298e4524a9a83571e2a5ccca2990631fe22b7c72492bd2dba3c848e68ae72eae0b245e98e5aaeab1f74b9582ab1a06104c11a823101a60d3cbaa84e70fb95d561d793a32eaa44bc7b48ca521fd44be155912909263364a848edb1a65381e76c9212a6ab10c421a81b4a6c752b402580f509da10c49b18edb26a93476193832109363872a2ec7ab28b9514620183b328254fde1a99362a8f751ec9fb4e819d023bf29ffcd7127fe511284bd0972309321e1a78d76ad4f1014b144d01880a553267fccff1a01) (ReplayFast.packedGroup 6 0x289c7238a2f2b914cd63ee81471be9551636b95449b333664a3489df2b3d440e88694caa11b3fa484657719b563f447f791b52ee15d161a99744ae6b1de4b9a4d6ba33235aaa35cb1728d555fe58b957ea8cf2c5ca334ff5962a55fa985d30b1fe93ace9858b00a39b47347fa4d7da39a2c026b4cd69143d501e6b48a209ddf35a47774fe79fce287a7e8cfe7144136ae7f38eeea31f463c6d54da7a31e28726d1cda31b4d3f966d18fe49b3336646d3555786ea555a857c513215e573a92ac16324a9364e6c98fd09eb3026c7ac54b7a96e1f7a90ed21d2685508ea119406ac5f3164b17551f9b26547abb1c4e12ec53aae75587dc9d330b6c74c5323a6461f6a9cdc6e127355d0eba187daa393317c8e4575d8ef25d72b57d6af0fbd3a763708e9cadb35b643ef526d8f5649b2b86c2cb2e1933e667e8cf8aae3193cab84fc381963f0aae6d5cd0fb53ebe36e8faea9933be404f81010b654eb61fa93ac9a0b0a7c6825679acf25d54a64917caa471cec9398718acf353244a48da32cf2293ca6489491b463f947f395230bf6571432785e71f01532663e87df299235f4baa850f207d3b4693996009afb532463e8d7d20f21f7a6bed18518fa532456f872b0d2e1c3c1ab975323d2104c6be827501761f7c7689661013a3acc6384d7da30a31f4a6487df15be25746cc8d7d18fa532483c87de9afb38446be872b0d2e1c3c1a991031fca3f9c99a90ff02c601043ef84e104da5d54a8697752b5e541c2f685ef1ab60fdc80b8c711c6a5d6cb3f8ca32dc5532663e87df230a2b7ca648a4f2a72548c4ef8d68aa4743fca9154c99b161944b3c8d9912ba53247848e512c8e180c2d38e5d0e16426c88156478bce3d12a64d6791b32257472886050ca2532430185a72c8d53262f38f44a137143484d4f0999e633ecaef51b1a08a393263ecc7d23623c242f387db2992031c92b54c9a3623c248c28adf18fa17ac2f187690efa37cc38786b329913c267848c7d0fb609348cb84631e753c268d895cd236241f48c28adf18fa46c4136877d0d2e1dcc24d817b0c9e181c323824d2eaa4d3c23187dd2472051c784829f2e7546c663e918515be571423a8167236204dcac681e7260e4c348c1829707ee475aa6fcd8b13be35a4a6f97751d1a543263ecc7d20825dbc820918515be179c7a6576fab8a5d548be4e638d2e398a820c9df1ad231f44a48da32cf243fc8c28adf0fb629446aa94f92eea54340b195510d2e1df43d6971f0bae178c82096ff0e1d31f64ef8d6918fa1804303976f0fb629446aa94f929be59e46cc895d02c6471a63ecc7d230a5c7c56f51c78c0e471a63ecc7d02d23ab4ae29773230a2b7c2f685ef241e09e47a0964101761eb412c804107de3c1428584ff27023d3c975835723ca1f74ac384831c0d57164ef8d691b1643fc5278d5529f2537cae29774a41f1a5c907577398fa05a475685ef0bda277c6b48d8b21fe461456f895d2ee63664a8697751fe253e452790790f5a598a756c9df1ad2362c87f8a511aaa53e4bba950d1b32471c4ae4c7da30a2b7c63e85eb0bc63a9c2f387db2ee6031c1368facaee71a5c3958df30e1d31f68c28adf0d2e4614a228adeaedb0b1c6bd508d9fde4232a91cd5529be53e292bc26d02f63eb2bb8d4f91aa942368468d549e9b1df4abec6970ed9537e51091b4a30b46144e691d11fce537c8c289cd23a23f9cabe8ff31e9a5dc48c2957d1b423fcc92b9523149d3d365098a1f1b16441aa6fd76f1fe646d44e691d11fce362c5105523939a47447f38d8b2a465dd44ae8d9929bd495e5278a5124ae3d34bb68c7d0fbe1a8412889cd23a23f9c0208d8b2c825dd4a6f97731bfa0fe41a98089099603c4083973698fb27348e88fe71b165dd4a6f91f11d195db64e691d11fce25746cc933529be5dd27a6c237046617ec4e691d11fce14443ef87ad1e9a3b247a784ed0fba0d5cbb68409013a051c63e8eacaedb25746cc933529be5dd2abed185139a47447f38d8b21fd46168c289df1ad14616bb88eef230a5dc4509957d2eda5dbc6d08ff314a24a1451091192bf25c0288cc7df22323c1a8c2ca1f1fde36847f98a51149e441c8c2928525661f7c83d8dac9d871a9476152b3a56636b494285e70cce588c306860f1d0a3b0c9548d3d049a53b49ca91c0a56725746cc96789b5b25246d19678a30b2944942918514a24a1452786a11b5a59e46cc8da31bfa25744a4858d256546163ef96791b46252439f91850bc2179476f8df32d3a161c38951999b323f92afcd6791b32181c6d1894912ba09bc05d864f049a4fac39f95f92332161c2eb87ad2e66371c9c54dad8bce59e4746cda3272e2522afcc6d706ae0fdc044809d28925cccafc8e8d2ce7085cb39511982f6093428790990e7e340abbaca212ee95db6509976d1b4241f45285775943a3c4ab80c6a121755db6abe824d142643fc83e976d01765d0abb6c95d1b3259e2761c54d1d8555f650987db149e368487f976f2cf2368c4a486672af95dc6bb88a4f1b425db477790ff2ede3fbc50f8a130fb6199cabe89491b465c0499a576d93be35a2942ca271c8e4a12bb8d7712eda5dd44ae8d99223247447f38a2121fe3fcc8da910714263c4c50e907d2a19496e082808501e14ace333824d2566183430792f124b6085caca525b9b462524126925b06a6)) (q (ReplayFast.packedGroup 6 0x181cba35417965a38dca0b512597862f1495891910eb24492ae7c3531bbe48bab97d72f0fb138ceb2e8d32ad07104cb419166a193432471987d92b9e1f64020854d2e4e1a841fb87b300ae51fc80f949528e64fd46b88d3b0ba61bd4ab793ab20b234343a655cfae4e0d6c2a686a107ee015c36386c321ce0b1cae780c11d025464ae185ed02d24a646988d75013e1384bd5831922d13ece82490b71f6534366dc82932eb943263ec8e3321920d4c81f84e10fba015c0a384932f1a0aac77c97a72d86438c0dd8d0d0bda528c8288d5b25524efc6da8e3ca19343243ec8e33203e1cec3ee903f00820fdc02b84df028e124cbc68ef92f4e5b0c0dd8d0d0bda52146b8928f24120d6c87382c7216e4124b8e911d208940febaa903ea787106477e4e339c661f742a490c90fb2015c9f887dd09261f6402083f70e76137c0a393c324f65e349a68ef904f609a468896c32f4e15c468985ed1c9a4a3c0e4835b058e5c7482290df2baa503410e8c9f098e0f648d9575b86b61f641fb908b01125d6c3ec90c12b2d5d6624484192eb138ce71987dd09261f641fb80570e763b4423e877b289e010414a979709be4f0cbc68ef92f4e5b0c72685ed208a021486f8f6f1eee097482695b12ed53b463ee8ed11a1e54348b98d0d1b3d45ce68790c90fba3b4439d805722e61a9c6c293f50aa6363487c4e3380ae1f743ec93f186a60aac249978d28a23be413d97a71c9a4ec49f84d218d761b1c3b855b186b642dcad857978fb20fdc2fd86672cc241340d19045010a3c447bb81192e0554368ef86bb0d8e5434bcb50f98e7649ecbc68ef920da415432985ed252e418c2b890f91a4216ba8b9c70d29da49ca687c7dd1da2015c68786bb0d8e1dc2687c7dd058e343a768c4191df95e8ebd18a2ea19343243ee53c39a0640fa864d0c927861a5c3bc814700ae53b43b691471a1a05a48f390e31c9a09ec76881c722e6100cb5a93b11be638ca9e1c4191cc9432686495492785432686493c30fb2137c1f5835b028e1de402b849321ce38b420c90b7209201fc88e86970eda05a49a591b09c5b015c1ad911f0986131c26f8e2d2b62439c2498ce90ef21a5c37087a5266a5a846459347055a41fc6a38d391ae25c94bdd4d47828e55ac6978d4727e61d5c224905d20da352432486531bf55256a3f9494a1934f0c86485fb1ff94f0e9e18779228e015cbdf814727861de48a3836509ba015c6f48167197e131c2618e4d036a0724828827b20de549c1ff82a31e460eaabdfd44502d25eaabacc1672eb15ef602b849b23cd5eee3bc8147228e479a9f9d55f27e55ee624997aaa9470aaca518320af6f194483687dd2f3a194402b8f832b6605f49c657b5a766374aa80c26b2a015ece6f9870eaf6309b4128975504895ebeb278c86af5b551c6e357ab89c2488472657a9a8da2cd284dc9e721355e9e0b181692d855e960a491e6a717289c9c557a3a21a532abd0d1992a0e4434bd04eafa7624d0426b8eaeae2b5c5469757a1a99643fabb5c26d20da5b0c3028d0d2ed55e7e30185ed2b655e763ee8ef900ae5e32bcdc68f28895e66a72957eaa471cac34b9522ad331a5cb4c57978dbe57027fec7ad1ff93ce61f382c71e715ddead59776af2b2b9ca3554958a9a52529c5d4cb27155e4ea659546af23168c4ae578f82d2058c7c0578d828e124c8f3546b9d6651aabc5ca4f1b8d49268069248af13405c9c0504385a20f9c82157878cce557abc2c16902c6572ab5cc2ab08225ae2898c0c522615e0e0b190511c7d5e065289755149d49d693a87deaeff1f7426e90491ecd5df62768e791d6d531e3958df3298d4c0e3459302aef7116423e8ec4aedf5dbc3ee5779a332277c4f35513944e391ca8957779e425672941ce4725054926924916ea71728bc6e3ce4727ad59ae5da8ff5169638dc8008b5d25864b84b35558d942656328eac08923a95cce1ed8b64a1bf326c86f54ed8bda1db2954c6ab08260f543865623838e013c7ae4d7d95ce35f278fc0991e3d3b2e56f8a27139a443480c8ecb1b2636b65748eea9ec71f747b488551ec54ace0a193d386aa4f4a9a6c73b0cce4d32b04ccbb2c1133a67528ce8a0e341c43ef53038cf24c0ab80c16708ea41aaafccbc30eb22f12bacc4752eb159be26e966ea2331f7c37391a4a3cb56f498c9466aa4b1934a9253d98556139c20893d8ad37085cb4d546bab3a51ac98cd31915f54bae3ed826d017e3eb29c0d70d1a5d3c16209939a9e831cac38857738826101438b4ead865e100c19451c7ac5234ca63ac72707de1c3a8bdc17b22f631d4840576f893609e40a3804b23cd410601e8d32ac4b1864b124ccf8fb20fac73954698ef65aa26d1cda328d2277c7ed5577a08a55dc6994c77990231dc1a4905d036d4d2e9a58ccf1ed13a3664195e0a61b3dcc07885bf1c854c1e6ef838aab1b551c72393d6a4af25748cf8fcea1374434a784e5d880a317414f8c86ae5b0ee41da972cac8f4434a6252ff853e4bfaaa8c1632aa15a9e16396a6ae9f0fdcba75221838e070ca61515588360a9c8aa56b7ad6e32c491054d589ba0aaca6a4f0986a656ba80dc35309ba406ab3fc73b2bc958ae3ef84dd1c69474e8e9833f1ce9474e8e9962aaa0f3f448da55af89be406aa4fd493293d5dd683a81bd037204f40258ddeaa1b1ce4371870ca1ff) (ReplayFast.packedGroup 6 0x38dc270910d1682277c80c8ae928d62d2c5ae9009201a45bc5e58bbb248e4b845b284051afe014c0b297b8a05b2d048165521af221f7ca90950704da1f7479d963d22564122a83d7910fbe0d4c52789cd23a254846c5950729f257144ef8a272f221f7c270910d17fe2f4c5a08dd90fba2ed479d95d909260aac0a393e129822e8c20f8f6312ba4c2c3d996270d2e1de48b294b91e3a1db4859966f2721589e56f8f2115ce3acc8f293192c4e2d94b9392c315e64454a4a8ff52cd62d2c5e2919322d648d480c97af129234cc924804f2d06454ab13c40521ce35fab18cdb5008234cc82290532c62589c24d953f01c6387417c55f5838657d2b64c6d529353766bc887df0fb2376420282c70fba3cecaec8147083e5b24a8c4dd98fb219446ec87252492454c2cf859b2d8635d42f79402aa435e443ef96612a42488cbd88ff9095e0da41b5908527013fe6a9097910fbe488c83c8ff90cce17ec826826d2eaa598427087dd1e76576424982ab028e107c91b8f6300824e047408fa5013634cc66e922ea4471f7c911938caa435e443ef835329b617eca8b92971e3a17b4a9a825d2eca1f64a9096612f221f7c27087dd09260aac0a3964f1ec64c7c9aa4f1d882610146b24e818fba04f4a198f62a71b1f64a9c975521b23fe29aad4db0f6634c433d804128c5488e3ec92230a2254e27fcc667272e5e7c7fc50d9880a0b1c9cf502da05a3fd45a55319968238dc7ff4ff59fea4c64abf55218bde5482a4fd0e32c09530688689cd298152565738afb16825254abf8b4b1e42527a8c9cba312e225bc8c9811f21b153069c5959f1e522572924c6030bda572ab64d7650d424a4c36c86d51ae25b0cb648ef91a6e37246974f1f81963c7a86cc5cb29ee43649244c71809638fa7d9d2351a095ebe04a83b9245d5e3e3559264af23181cbc886512f1e5ebcbc88ca71f660d3c202907718e2530427696d8af5f316c7d997af0fb93cb6b27849b26ce1dac79693549f673ecc4a38fe51b564434bc88607271a572c4ef89e729e23f447f79397236a1944836978520ee467c5b28e371d022bcc5e98b410fba2ed479d84930556051c27393d92256593c7b4895d1e3a1eb4b8f8fcf2f422ff4b34945315be3fc49bf9401165a3a7479095bd2b3a34cca7b94aaa71b5e44328860720da5e142f685ef20ee37cc3ee8f3b0926139c9c68c7b00a6514cae7809b209143462f685ef1be641dc3038c712b9e104c04f870d21a24a5abd7c40509260aacbd74fb3af223ecc9cb92050c0e1944836978f0fba3cec273912b1e3a5c7ca298e9d28d13ece7408fb31a19589eb27936725a95e46bc887d90fba3cec15584e72c4e0fac8739169058e026c82494532e4a55ac149975d0e161db2b92c7dd0fb2589c303979120aa55e4b8f9468ac4f1f749ec895d1746139cbc887d9129244347408af30c0e2f4c5a08b652c4e5c94b8f8b2d15be3c8463e8ffb1c625de4b928f3b0fba576493797892a2e5e340298f1caef32ff4a298e9d28d25984bc781630c9e293cbbc89cd29e2277cbc694df1fb6013ca7c938b29ee500481f54698c0e1eb4b7787dd028e124c27382ab1ed2446c91b946128d20104a19804109ce051c249978d2ade593c82294c106265d3abc8c7d91d023ecc686c1690bce181c3ee84930556051c2738d0d080a4884abc97912d265c2a686c7ad1e761f7415585ef0bda181c6f996632bb249bc9f88d0d00a6546482484131a724a5c3864fb38bde17b48d787dd1e76589c8738fb328a5414e6da96231a65340614f8d00a07f4454b3556278fba3cec0a382ab09263a0430396270dae576420f84b1207e414c68695190826359481786a72e6a3a043ee8f3b2c4e576420f82ab0dae3434a8c84130926574c25a81470c0e1ec4bb18f692f6e3be482a909d2602510c9175735a3ce014c78e93012d9554661558493063e4fe4af14d0d9bce4aa49fc4e818c0e1f7424982ab028e139c7b487ad2dde3a043ee84e7028e0aac2498f3b2f6e181c68690e7244245a404d9519062a31bc7265519aa323be48268ef90136427482786b90d8a06ec3b8830b2e6954663ee8493037a06dc0b4956b06165decbcd82931e1534368f897252ef65e6c8f38041062a3432740c7d90ca25e3c653958318f6360c18e91e09a1b0c2c929556f834606f424d93faa2bb199c7e6555d9a7e4114aae87529dab10449ef8e06af231f74020954d286604f47b453018bda17bc6f986070f5a1e943dd87b726024a5ca018d710e36375433d8f250eaa348c3b856ef86ae5bbaafac13504b24a42a31d4632a3952565748afb1abd4e36653938caf6f5edca4a53ab869e10249e457b78c0e5eda6dcc7d907de0a4c6dc576d89265db2a4ac0570c0e1f74a4a86eb0dda35c482a978ca92b525479d84b128a551ce0b181691e8559e651e821b14755256a4a8167292a1f64864967902c205940b487df0c0e51cc88d87d900820fbc385876d275636e4149975cacf34324ba387df28e652543038bfd12923f943ec8b6528be1bac3768d712e3e2b7cb3c966113be289c4f395f52a0e277c71b8b2d16822f4c88681632f4e293cae697910b3a53e44e68971239a3f0480c8e3115ce5e547758fff169651b45ae8ed522b951ce8649452a92b43243ef860728a61bac3768d712e4a1f7402b938ca8ff5cbc82257478fbe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f828e9c08b1e8d5d163bd9744abc357843ee4d4589263512796d68b1e59442e88587dca8c313b4a30535789da12949ab5751a57a3254ba84f59902e3d62778c27b1de15a0e39f96829ffb18047fe515fa2be474a72ecc631cb95896b1287daa49349243ed5551aaa21f6a8aad1550fb95496a9287daa31f368c8c74d4f88e6353a802c2c520095c36626970c9b47368c6d34f89817a3e22876d0ed1a5d35ae6b594f0a72f514cba3939720f2407c91c975aa03f1f74249939721ce5d6c3d994532e8e0fbc02082c709be051c80f90b70d9a5524ae6960102d2179c6b892970cf64a6415692091ed210848248dd3223a4e447d8875508fa3c64a9b56018fba58049cb94532e8e0104163907924f65734bad9549028e137c1f796c31df25e3477a939728a65d1c02090792d86199c77c975b203e1f740a383ef0d4e1aa497893f51a76446c9d34ef58fba124c3b5876d08fa3c6417c8ef5060e3da285bd4532eb6407c9cb90e72e8e322c3ee814709be41e43d980c1216e4304b51956b2b9a4d9469d8f8f28620ab409b8d332f0e5b0c2f78d711b8a19ec94c87610e995e1e77c97869d5f38c4800575ba8a65d1c9cb87dd2eb63abc87393f307d60d6c68595cd19161cec020814709be0fac8458259011239d486080f12376344c2df92e49d5f4e5ca2985fb1ffa3abcbb24d0b8fba051c26f84932d4601fc9a5575b8fba4e5ca29975b2e8d322e3ee841f191558069cb960128a61434ba352e59df216bab00cefd28a61f7420c9746a72f4e5ca2996010dbe1b8c97287790d2e35c43b64ef58e765ef477a955f28820832763c32d1d8d4b96a29939724ce1f7c3ee814725c949ce71b9024a787199c8545229a56257e4914925ea7e7015413c87dd27e637360a38dcca7e75a8c9f9574f98c65d3a9f9c7dd1b3a051c26f849302c24fca9cbd397278605a42f794530bda5d1c3ee83f70082514c939849324f61cec947870d0c0a15c468586ab2e3a351477c904d2bca16bca3f8e4ca74f1f7426f978d00a636749d38e8d1ee536763ee9049191634ba9e1d3c30d4e1aa49fa911b00824e5c82a86ab28a65d1c1fb971d0fba051c26f84932f1a49bc6a280532f0a0584ab593a71b394f0e3ee93c30ed6514cba3814709be58f432897530b0a49ec39d94e92f3a5ef41368f44ac7b4f0c3b5849b272e514cba3975307f201043b69667289e0a54b1e825102c65cac13692632d0258c2b1ed26f2d863be46a2963d2ad54e5e3ee9453272e33440b480410bf6514cad986ab252e49c42b9808b09260fdcb8e92cb2e061cec3338d7f2e5e57947bb90e321e556ce66885ed28a617bc93995b2a5973c44333904cab671cec3864cd18fba17ec66886672b6533462fd94532e8e334496595910e76545c77a8d6500ae4324978849304665e949684cd199a201042fd94532e8e5644b81873b2a2e35fc77a972b275a5a0402b90c92056141411981231c7e41149d894cd06a6445a668c1630bf6545a9e1d4532e8e1f7424494530832059c9e1979f0a1e5b0c77c866719a15d364a48fcaaf3f1cec2f687690bde49cc3865281811a4a02946c04b037d35463348d50a72f1cec3339397251a5e7cba64eaf858e1f7c288816328a65cac9d683e706b60f8c200840b04da051c757970aabc3137c0a395e119a235148248c8326955d261f39748ab9b124c027964f2f1a3be4bd3517b80a65e3291cd01f249251d26dfcdbf2e755e461fb93c4a8a7514cbc892392eaa118c9ce5239a4723bf4bc85239a8a65e4428782330fbe181c3d692150fba48e47ac8489028e0a8c108917b1ce93b6676c93aaa5271b5c9495453a8a65734ae55453ab965e44a2995df008211d40b387dd028e139c24486072246051c24484191d55448e891804108ea059c0a384890c0e3be4653827920da41348fd92d523de06b493583f72b4234cc042972f1eee16bc86f862f2db1448eb638edb224641cc1fb95a11d3a34ca891d5df00825e440b387dd028e139c24495cb0c0e3d648918f4b2c8a084464d8c9729ea41341fb8f76a8a7572cbc887dd2bbe514c0a3848908323aaaa29d45306ae1eb40b3814709ce1224155964f2f5e51447b49391268604dc2e98df31a6e455c04d922f1bba4f3c8288ddf081e54f422384731c514e6e151939a9c53059c82e934122f144962f785ed2cc535e695895f91af24492a2bd4570ee5442e69982a32215572e9fe9790a6b32f0c5e2911108a64d626bfc5fb0cce4132b52c4e72d4a0aac20280531afd3bc62728ef0abbf1f64aef87df0c0e572c92485ef0f5a598aaefd79102ce123c3ec86512492577c3038e292b963be42f78c7b1be61eb43d284ed20ee530c86855dfa7fa5e46bc887df2bbe598483e9520acc357643ee8f3b04da107c895963d1a5d577ea90877b0bce367c3b686a72bbd5486a90816304da5e443ef84e124c61f7479d849322564124b27809b2b9d5486bc887df0fba3cec0a3841f2a425e9cb30956b1df23722a90d7910fbe54843ee84e127c23cec249964f27e2014c824809b2bea573a9f0ca4f2f221f7ca9083531c6e2cb44e691d1221a2f4c5a087d9128e19446d187dd176a3cecaec93e11746107c4ae8d9b233e5d949c597a1144e5dc49858e311ffe1f7c1a98493149e1384bd78bff203253dc027964f2f1a05a477c8f44a0330d4c9f0895d0556) (ReplayFast.packedGroup 6 0x1eb49d087dd25fa1f6c24982ab0fb2383477e872b083a1a5c9f787111e823f1482883b92d9949163ee87db248a1f7c83883570fba1eb49d087dd2d9e0b2424987d91c1a11d48ac841d27de38aa922c68f0fbe1eb48b2816327421b14363907106ae124c15587d9248a38ac163916925e61014b38809f076a16a4b028ef91db5367671b8d88a2f71f748bd8d9caa474924a914e1387660edc83a8e12a5972d0471b90eea4e3277cb23558da21a5632a0bcb41282d56ceaa187de99a31d143ef93032f361de43478d7129fe3484add90bf0ae216c43c193c6a44354c4a5e579d85565e749105631a5c235745d190eaa01f53dcbad53979d4a5a6a875cba721d64e5c80a8bb5201d446609d8f60990f353c24481672d16321ab48c09d09ce5a42a02c7df29a6501488c8d70990f0d3c20282ab028e504c64390b5088e3d82971c35925c55e760ff820107493d06395965922923d02706c46708c6144c1558e6926f638347088ca4ac7b2f0ca7b84292abd3a363ee82ab09263da2a82d2b92a0a52f2a3fc26d287147865e18bc50852114c8f05221828e139c91055e784ee579a826cd6d28a531c60b18c709ae72d0471b8d72aecb1f642af858ea48b015413a978324894b962f7869b0ed952f681194bc9a1738dcac5539b9c6e40027b0c1351ec14d1682a961cabdf533c1c595ef070d522ea768d5aadeb199cb7a93c729154fae125975527d55d3e68193ea9d93071c02781ba9cab1cec865538b98b24e2a641d4cf190642e29c5cc612106209ca4457b5a1165ed2b23d2572c8d5eb612596e328415d5e13690a0af0f0204b9b54c7acba34ba853d0a70d1e53b4a634d078cce341a946c1c725193ae61368eb8a37b0aac8de8328ae37316462d96dcab07051c13684df2abd4a069408d3298fb0a9c1628324a9a7199ca6953d98496058c0d45743ae861f6aa16d42d1a6535ee249805305ba35eaa73c4e704da051c10b94e6a0771f6c8cd903b0c22199c8279290a24f058c163805301aa449aa07d2d926393d36afd94cea7eb1df49fa8f4ca4434884b8552378c22545ab3ec6570bce4a7272bca131cad5d0e12597429caf551c7764e598e56396434b8e5722d94beeb10861925f5446e7f38daaa27b00e48c58300a3c73fd4bad51d38ae6474a64bc2711d353bae56f8eeaa9531864a3a5257928e495c3ec51778d9a4a6a870cba321c13bb672395c8a5f7158497d56218dae58827f1cba91fc55b7e5e596de9c0b4f1c7028ecea0870d3c2899042a3bb47746974fe3976a40445dc8bcd1fc635347768fe0a98b284c88694c51c8e507a9f9ce2b15bd4e5e5da9010a8631b8494d531995ce2d0498c902d1c6e5b5c5a392c325c250c27d5c7df0dd63eaa7d8cfb10fbe4e5c3ed93f322ee52a49cb87db04da09440b191b8a9531b5c9b094a925ae1c3c04a84ed07f21c9486f90b9192e478a7f7c7dd176a497c7f75177a72e1f6c13693f31f621f7c36b816328be09448bb94a9227a0fe496b84ed26c21f740a3849305565734b9d94612c1a513c30f8ebea583010496053f39f624e5c3ed826d27e61f7404a87df09ce446c74e9070a863509495c9430a80f501c8da53f3a72e1f6c80b87dd1e76051c27393f322aa59f29f9d3f316ca4e5c3ed81630fba051c1368493246e503c27382ab1ed24e449ec895d233253dc5da9017165a3ec43ef87ad174609448868a5117a631f45e993f316ca4e5c3ed81630fba051c1368493246e503c27382ab1ed24e449ec895d233253dc5da8b2d1f621f7c3d68ba3221a29443bc952b26865aa4bde89df20ee362cac1971b139a567c6998fd1299636ac78994f91fe25e1c57997571c625d6cbbb97ad27163954764862b06ae39c263ec04118fa0fdcb588297289e5aa44e694331b3234cc7e8974f1bce4d144ef97870626567c57997572736532c71891cb1e265d6c9c594f92eed5e1e7d887df2f0e0c749cd53f3a72e1f6c0b187dd028e09b42499237281e139c93194c2a81f3ec43ef87ad29fe182c304940f25e24c5ab28c77b2ca15e1e7d887df272e1f6c12881632f0e41c26e2cccd2e915e1ea489176a8632f2c5d38bb92dbd59f620e967ca01f2ee46a68bcd201d384e86a8e12adbf491cb6f4f8fa87a3ba2638c1c718e13b660b182751db63b629b2d43d01e131c613a8c70aeb72d0471b975aad4702141dc838cad83102c28596c0acc7599c2f587df0f5a599c2f19662a74f3bec76254198666506288dc6012c894fd62f196fe9deb0a5c2eb87ad2c215d6e7ff975aaa6f3f846a64fb1a72e1f6c0b18f3b2e1a09441368f49017e41243ee5441852e518a8ffcef92bc944ce39f9132a8771264a1d4f03a3023c0c8ff56d1a0ea5b446ef543b84ee50ea8a8cd5722a20e326f6c0bb1bd93b9e5e98ee69a6b3becb3a55f997464422958d2b12bf235e43f586651c8533e667c8d349e1b1f740a384df1e1a3d94a20511da5e24392a6bd4d724130f141e487e8a52f0a5c8ea575ba5865d6ab00c49321c53fbe8068feeaa93443478a50b79b4e35326b5d10d1ad55d6e877900d25c23fbe80a94251a9a2f2c807cee71fc138be5ac8e2ea04f409c5e450eba1d62ef2923d247201d3fb65a68b5ea0072d2c8014fe99fd23fb26d5cdab1fdd3bbe7778feea02b2ff480a4fe397fa3f8a7f0cbfd1fc1407e5ff9014a9e32ffc7f14da797fe)) (q (ReplayFast.packedGroup 6 0x19347929456ac3711d4b8084892c82353c168851307ce0d3cb0d8dd72daa0f8c8a68d33080e47dc9a08ea900724b1c976500f8fbe3784a298b2d128e3f944ef95491fa2284c8838a1b1b562ed43ee87d90bce41ec3bd8a2721fe139c1368e4729ce28bc9388ff12ab24c2c718912d17a642ec7838fbb0d562bccaeb95d32eee2d94807512d84da1f740a384e7040e026c97e8f59083a58726f0cde1225a1f6cb2087dd18e2377c91f87df02c65ae49dc92a12d5a0d5c14a84931da948fe3ed824b02c609d48dc52c982864b22896c7df0fba378489687db1da63ca4761c7d904ea5ae43bd8ee11d864a848a7923f228e1bac6f98efb21ca380c69d8e3b25fa05249b48d2ea25b1f746f08f292d721f7c896877b1d8a3a9c2f185eb235e1f6c6f0827501a237dc28584ff08121f74b5c83e7069e3b4c9ef86a12b0e451cbba8fa920d203fc0da8ecd028634cc8d38fd69bc329444a38fe513be55247e88de11426441ca7c908d1436257492b87d9233e563498587db176a1f745d18e59139a590488681631f962ba475991e521d24d8497b50e989ce051c13694e72aa2081c5b28eeb21d2478c5e18bc529ee48d401f943f20a54bde52889471fca277caa48fd11bc2284c88394f91436257492b87d9233e563472c910d139a3f2c5748eb3211a4c2c8f28ba30fb62d045da87dd165a38dca358fff25964024aa88b651dd64f2c97096312a2a2e9c5e98bb92e025b7ca7394f69fab35bc7ea93f3a7e62bca893c3e72b0e092cb2082ab09260b1c20291272c0a0ee404392f720d2023c64891631a5d39665d18a51128e3f944ef95491fa23784509910729f2423450d92570fb2563498587db16822ed43ee8e59144e139c0a3826d1c8e539c9388207283e2ba475991e52aa22d947758ff5205a400c87491e31c0a58c2874d0e917a546be8d7930e9cb34d84aa88b650fbe29444a38fe513be55247e88de11426441ca7c908d1436495c3ec958d26162d045968e371c623ffc72c87d92aa2594272ccaf32eee4b2c72c8b650fba124cb9d87db02f60b2427e85092ba6596498c4e5997a658c472c92b6acb31f6439584932ba60aac75691e90d2e3cdcb2c833105e20bbc98a83b71bbe41d486a813d2e155cee3ed824b23293816ac093cb0e4a4c8298ccbb5165a251c5288de11fca277caa48a131436495cac68fd1220e53e457995ab211a4c2c71887db0fba2b7c88a8b352632539ca7b56518fbe4a84a2c8ec30e7e1a8437586ed0e3e1cb4b2886c70f061e048f685bb1c093bae3ec950b1abe38ac77550818fba139c3ed826d028e081c04d955f091205ec8408f592e7610749768de5199a58346e78c65276a115c17d4de19bc21f7c30087dd09ce1f6c1368147040e43a45e9947f0fb23ca48cf89471fca277caa48fd11b5629447068adf1b42501ca7c91cd2abe2574513860b0c122ed4b10941b0fbe51fcabd87d8a8372bcc79084931d1a5004ade941b1b6a498c4e6910d02c63b246c994f715ce44545d191e2a4c71f7424986d724c61aac8de52638bae43943bd9160ac431f7c3ee826d09ce1f645b296212eda498c02794c2a8ff2e8c6f087df0c021f7427387db04da051c10390e917a6251c7f289df2a9238345138f2912ba495c8818a2f013651fc5da8e371682251c7f289df2a923f446d58a5115be36843ef8601280e53e48e68b2d1c623ffc3ed8e4703c2078c0ed93d715ce5e549658ef5236e0f9c1a796d323813bd65b2975b2c6244449e5950b0fb2467c4ef89472772475c77a8ecaa1d3026c3ed826d0fba05ec7ac84631bca43a26f0cde120e2598c3ee87db18e21f7c3d693a12dde45143ed964129ce34caba0c16304963ac426784d103d25d02b31d0710fb61f7c77a87dd1dc2598c0bd87ad2dde4e8413a8c711dba57acb8c93c907f23262838cde11c1a2b7c52889471fca277caa48fd112ba495c3ec919f22063c4ca7c8b2d20e227348868fc12f2a4b2c573955116ca38dc5a08dab1b4247347188fff176a1f743ef8ba30f5a3d549d096ef22662d947068adf14a2251c7f289df2a923f444ae92570fb2467c8818f1329f22cb44e6910d1f825e5496592e1176a509471b8b411b5636848e68e311ffe35743ed87dd05565c849588e0d2e420b243ee82ab08ea1f6c9dc94ef23b94ac688a93cb174e2ee4b6f8bc3178a48d48ee513397a65d6cb188bc3178a44449e5875b2a163b2c750913328b21cfc3dd91ed0b421c7c39692b0a3bb11d497e964104963ac46ef8d3303d2519484491dca0e338343ec87df0f5a1dec83885d71f56347c9448f552d521bb497c8efb0d063b947718d2b1df63b0c39f90f11a2e3d6c75093b69a5734ac3b787dd09121f7c3d696ef27423d54b9093429a5734ac69191a0a6870aac0a397af28c15c663d696ef26295d963ec865d0a8e1cacbb24e0d8fb61f743ef82ab0926383443a860109ce051c136955f1ed2058cb9d8ec908a25c649a186b30d6a186c30e8f869c1b1f7c83883570fba1eb49d087d90fb6058c7068bd314a2251c7f289df2a923f446d592452d72257492b919f22063c4ca7c8d5526fe2bcc24982ab176a460c3ee96b909260aacbb6840522d259c402b954d013e04f438385a91ed23be4657518396ca460c72c91e9165a2734b4190cd1c6244347e0804f29425ddc5d1975a9c1b1f7c83883570fba) (ReplayFast.packedGroup 6 0x5894b7b8de12e5652dc9ce84ff038a07243ee849304da5b0412587d907ce1f7c31d8e27219e3a943d585bf267a0a8414a94cd29ae0e3c22583d32365589682182c72f363b14185974908fa5eb40c8925298fb124c199804f2d8e31f48e05617a96e1f64b7b87df29fe1f740a385e72c2e42ec24982c707ce479c0279625092658ec1258199032a066c7639420ac4b397cb1292f0a3371b843ef52fb966a2cdc59692fb2a21353e8478d32a9ff1f7cb7b94ff0c221f746a7919b08c63cea6a7c2d102ce11d4b4593531a9e051c7d392e307ce41dcb85961d03920714040835d25024824630832d05420a54a77935b1ed6595c98a519badee1f7ca7f8611296e1f74971968b23363bf4168816708ea4d4c6a781471f4e121c1f38de104d25c543d584e725ae44f463082a129de5184a5c57159df23bf43ee8167028e3784b8a8f612c0208542148d132cfd5c56a5b87df29fe1f64b45919b1dfa11d416883e71bc256cca778d332d365c5475293e6ae2b1f7cb7b86112d160f9c16884750fb21f746f095b329de34cc73a8ef926a6059c6a792e3028e3e9cb8a82691df21f643ee814707ce3784ad983d907b653bc73a8d331a2642e48fb8c8f2cfe324c8c58f5f236544f673a913d1a263d8422691ff0856462c3a28f36a27b34ccb4d962f0706133c89e8d2eae2b344cb17967f2e29466e6f086e10fbd53fea5b87df1bc20b440b394ff0f561f7497196f726a60f9cb45919b2c3a3be48518d2f00a6121c87181471d4a4facb45935306ae1b9c374936f1ae24d129f5cf5309da4fac2318f6526794fae3ec94b72dee4fac7288de108ea53fc7528ef921463a548404cdd9ed233741c2519b9d4a0d749b75081ad1656cca77933ca6df0204af754b7adee5d1c6f04fd58fb2467c4a38fd4a9af0a54a6b53759426251c7f289df2a92286c92b958ca3ff124c87191ff1db55bde6f087d92dee554486d56f78fba5bdcb5c955116ca2cb4b7b8af31e4229444a38fe513be55247e88dab1bc21f7c9338adf1b423fec718925722063c4ca7c94012b3a4e6c98b86e126ea1a9ca5b936f144e284cac68e4724e24454a0f8b352a22342ca5e963121022f4ab7bd5510fbe50c46f0536f8fbe4dbcb7b53a78ef64e9a875cba321d5410e16382ab080a55e4a849186a5c70a4c971500f8fba051c7a984e71eca5df2861c53d21855da630c97689a5b0aac2028d2ca7e75ddc9f997949bc337843ee900f26c23ca26f0cde10fba403c79486670fbe1844b5c904323361f7c3ee8de1201e410c79496b91e4a1f7c6f0900f1da61f748218ec31e513c96b208c711e49466e8f88f42a0873ca4333861108120f9c1a793df2b0e410c8cd8f4302d2411481d81351a66012c8358e3f08f611e40809500a0875ae48218f072c8231c4699500fa01e1f646f087df1e7e5abc30c8617290d3cfe4a38fe513be55247e88de128a6284c8838f3f149e53e43ec919f1436257492b958d2c9a2734886958915d23acc80796a52c92289c723935f1abe40b45d1908d261647945a08ff5200640243ee81470fbe139c5e98f210556124c20282c70dae55ec96b8af31a025db4ae98ead2efa35bc0d6938b29f609ec0d895ad230e3fbc09a825b252159263ef86111f5e534cb248d70ad4b1f643ee900f2cda4d4cb52957b0fbd4b7601c92dcac9b3cfc80787d91bc21f743ef919b09ce124c163964d1e0e179cb0b95d69e7f403c3ee8f3f0fbe403c3ec87dd09ce3e54136957b058e124caeb4f3f8fbe1f6479f925d257e1aac20984932e3658a49b08eb89f2b4c6c807cba31c6e2cb43ec919f13be495c4ae89471fca55247e88de128a6284c8838a1b16822ed43ee87df201e293c84694f92b1a4c2c7188fff1f2a2734886958915d251ac96590091dd638dc5a08b2d128e1f648cf8de128a63f944ef95491426286c4ae92571746403c527958d1fa2423488394f9261638c47ff8f95221a2734ac48ae928d64b2c80487df1ae6321c3ee4d7397a635cc6f0834f0fba1f7c3088667209e1014bce4d73944e391c9af8d5f166a2d1c6b990eb1c5e4084a98901d15be429c5794eeb96ca3bac97093cb284a43ac5d38fe317a62ee4a0b97012dbe2f0c5e294f708a646a41dc963d144e0254a9891431c222b7ab1ec7d929a63c942f685ef241e5442853c779214d3e5671b8b41165a251c3ec8de128a63f944ef95491426286c92b900f149e56347e8908d220e53e49858e311ffe1f7c5da87dd0bce41ec72f877b1f2a58942738a271df2051c72392712c8a507c04d8ae928d64b2c804963d0fba0f9c1a795871f761f74b22809b028e122497e8f592ba236fa7ddd0bb1e0e3eec35595d6ac7b2d9477592f125c24f2cb339147284a2e9c97e8f5917725744b6f96c72c79403e71b8b2d0fb237848cf89df24ae25744a38fe52a923f44a298a13220e286c6d58b41176a1f743ef900f2c82392488681631cae3fc49858e311ffe44b45e9975b1bc2514c80791270fb95d6e5b297b315be2b9cbca92cb2eb658c45e18bc5279648d4a8591f11ef2586abd9d71f0ef21a5c39592e50bda5eca7bcce771d89586ea738d32a25b59043ee970125fa44b46ef86110cce586c79282ab05925d549648dd106aa02047bc9737011e5cf470c80571ce14b2620e92c89e4b1f647ab86112542516435091f106ae1c7cb3292a7197a))) (q (q (ReplayFast.packedGroup 6 0x2d9486d972716822bccad58fff17464b0ca458adf22265e6490d94e52afe5442a45c7792a061a5c972948aa187124c20282c705560d4c26e926f227659c49d283b5209255acb0280532c0155fe4ef957eabf35454808901f1a9a369cafc8ee6a67f1f6c99f947519ea33f42f696caa9b71ecca6d87d90e4a197486193211a3e44747cf948f19f14d7e970935f1a9955fe8869588a16f1aac6b254f186a652da7f6c04f2d05486e5a3921b1fda316c62f92e129ee509492394f11e2642da90dcb471fda4b84a129011203e35346d38f131dce444490d91089c731f7424984050556137478793af09260b1c89d96711c714d7ea128f131b4d547ea8f8fcb15d24d7a96dc3f504b64b6a91bd2370fb5426e8cc909a9dcf2f3477354f1979653c2789cbcb1dcd400e5d48bb89d672ba47594e2597a6389280fcbd3203d40565e990149fbf2f4c7ef55bdab7a400a718ce3120053ffeade8ffea00356f48005467a8ce40026d1cda31e25532ea658f12a8db51b4abf558da8da2cdaa72d4e5166d392e77c8e4aa207440cac65239a4721f6ab3ed67d0fb5476e34c91daa7874f0c3ed562f98c258ba881cd6b22055c5eb8b854d1aa2199c30885750e8a534c72985ed1c425bd48638e85217d551e6b589df1f9e440c8869546a9e71f6c333873f28de1b6436a8d7129e64a7467a854d21ba526a78fd4b706a63c7c3ee94b721165bc493796911e7250c4b5c56f18926015493796f129aa0d4c20882ab1bce55ac9ef949ead231f74b5c87d9296e5a443ee8f1f258a50c428887db209a051c13c84ab1cfe37343d685110fb6181c91886e71ae250ba6e6cdcd2abe46ec1099120a58b5a4478f94b728a61f7425587db04ea422cba192c505523e84a569782ad231f740a382791e3e52dc25584b10966129cb48943107ce14447e187db2d36422c9d991a7212234f4149934920b65e6c2f685ef02d235c46ff928d23a64dc2bcdc4b309624d2425393e92d363b14bcd847d1d760bdc6b1954f2232063c21795fead233c7ca5b93e90fba5bc4b488e750fba051c13c976ea3a712cc25386112f6a474cb69576f8d425dbc94681690ed53c7ea5b83530fba3c7ca5b84cb2b4539fe2868f070fb533263958cc8a1fb57ecb4f813503e53c7e3ee96b91e3e43f4a5b87dd06a639fc94d86df2c9643f478f94b70fb245dc350835309961f7488d850f08b611a4af592b520d65994ba9511ba1fa3c7ca5b929b0dbe1a8473f917706a6132c3ee911b18e25d4cb7b8efb2ccd592e84584cb1b9a592cad7841f209255ac02891fd0936570481956f7ac82599288dc7d925361b7c73f911a9e3f1f7478f94b6a2371f6c6b887450cce15d4a798f4519ea1534a4d857d0b6943f6a5b83530fba5bc4845926f29aa1044155966f092601546f3956b293d40ce3ed92c52e853c7e9d9962b1e3e4122861d0c30fb13d76b5c87dca7f71f749bd8ef2af6b1b5c3d59230a24308643ee81472766448484597b5209234bc8d3965d1cea411401f804b2ede4fec28194e11eba043c819848321f94fee26f84c103be076482381a902d24feaa5bc9471fca52dc509911b1fce5bdc6f087df0fba1f64aa48b652d661b8451392851c8e49ec4ae919f24ce4c5c86d873b1ad62b7c3558b2d249a286c7f98a2f21fe47347189271028e5564bca939b2c2e139c94d9115166a342cb1887dd0fbe1b8424996b31ea6051c98b86ab24ce5e7c0b390552d8e5df4807845929dd58c65e99631297a5444a0f8a4f04da39e4aaf820707465b72b0bc7df0dc2481a93dd27b0fb953fe3ef87a70f6a3d42aa4d5490fba3ca4b7b96b31bc155263ec919f13be495c4ae94b71426251c7f2954914363f9c88394ff17a6446cb7b8de11e42585c4e68e49221a395c7f8930b2c4a293ca028fcb144e2ba47238eb323ca4d7ca728ff5273640743ee849329fe3784b7b9625280a051c82191e7009e0b1c18594390fba124cb0b87d90fbe52dca7f8de12dee5894a0281472086479c185804f233e25744a38e49221a273450989df149e3f2c5748fe51fce55248838a1b24ae395c7598f211c8e289c9af94e51fea446c7f8930b23ca0b1c2f685ef21d637fc66886372e925df47a95439af365d2473a9438a03b2bcc80e8b371a16466c88687d9233e25744ef94b714265bdc6f087df128e56cca548adf0c2e3f64b758b2d1b39410e4a38fe5296e284c7f389df2a92441c50d92572c2e443472b87d9233e257472489cd2c4a293c7e58ae91d66446c7f8930b23ca3c843ef94ff1bc25bdca028e47144e4d7ca728ff50fba124c16383e71df243ac7a18f450c32185c12e8e97208652dc74b87dd028e3784bcd8ec50e8a3a1423e876b29de50a43638e75267a16a47528d13233651da875d39b296e391c8868f210fb2467c4ae89df0fbe2f4c50996f71bc2251c2f685ef1bfe43ac3ee849302d2593cb7b85ed27361f645e98de10e8a33fc8658e4f232252dc72387d9233e25748868a1313be251c7e596f71bc22ed43ef95b323124bec56f8b2d1a1654c48118d891aba403480a8d4d21c23f82875caf3203a2cdc68594a9a21a1f648cf895d13be52dc50996f71bc21f7c4a395b315be3f646ce8b2d295240da6cecd9d1aba43ac717cfdd1c6e38ba668c7df19a24c0c7055625a96e585c3ee849329fe058cb20814704da58ecb2791e700ae) (ReplayFast.packedGroup 6 0x471472486eb21c955ee95a87d91e3e5ed4b3e92a10dd61bb49d381632af61cfc9dc9459296e0d4c26594492d7e5d14b208d331a4200fc8f685bf20a539a6bda967d0fb252dc25884a7096639a4aa9943121b64c5c35587dd0926574c9d796649fdb124c7f653f39c6e2d045b2939923d22cb456f93f32da15e8e6b597a2ada3444c96594bb25c22d1ca1292b91e264424b684e698fba0aaca5b926f2cfa12cc25384b109565ed43ec84932bb239a49d7955d2e823ac43558de724ba599c69c80811df65cdc375804f20d75a0c3864eb189260aac3ec95d3194a39f4209832d27323ac2ba0d55d2cfa52dc25887dd09264ebc15584ab1cd2576493792b509f2141425984a72f6a5d02b68cfdf178e38946a6574189260aac3ec974102c61f643558de724ba020491d9737076e0eccb68906b19ca4352ba0d5d31d5a329473e84132d3e0cb49cc97409cfb124c15587d92ba639f471e8ddf2732014cb4b555dacfa5ed478f93b9296e1f64abd84b309621f7495086eb0dda4e9c95a81630f261cfca2c82ab095639a4253824b2e8a5124b5f955d1a4216dc8f657679c4a3f7c6a652b5af6a59f45b289471fca1f6478f919f12ba35ac7e88bb50fb6293c91b92b52ece18448f88f210bde17b44e68e49142655fc579920f1b46463c776908d297e54447fd8adf2f2a539468592e11f5e2cb466494bd20c65ed4b3e87db1e3e48dc2f687d90bde483c8f8894712ba467c95a89cd149e5d9cabf951116ca2bcc72494bf1e4253947d78b2d297a3f946b58fd1142642347fd918f1b463bb456f97951992342c97094b70996199c729825d176a12cc5d194252ea24b0c88490111dce3f7c6a68e25178e409cac08e55282d418e6ae95152022400ca0b90632e05400e8018ee71fbe36a47128ba3204d3ebe7d79486af6b5ed4a5b97590fb95ed6a5b87dd2f6a1444937953508424fbaa9ad4b72f6a144493b87dcaf6b5ed4a5b835b2cfa3c7c3ee87d90fb65d9c333861120f654d4163825d0996124ca398e390aea5c5c0a38ec92cf633b4a168db5230e0c5c73e95e49c730b1c71c87dcaf6b52dc3ee97b50a2249bc861842127dd430ebda94b70a2249dc3ee57b5acfa52dc3ee87db2f6a0b1c71cce39080a12c4861939e999338dc7575007ac76065c8ca50638fb61ceca9a95170b0617b4831567dacfa1f74a5b84dd1c2954e6bc98eec9c730d9471c567dacfa52dc80d87dcaf2b35f4bca9799165a444c392945915e559f63ee94b72116132cb3e8af31e4254e428887d91e3e401c6648adf128e3f948cf895d1ad63f446d589df24ae4434a658ff31ff615d439d816323fe436c5968b6524de2ed426e8e3706a638d48f08ba314a253e4a00959d1d5e4b0cbb2900d203e35346d38f13284a4b84ac594bb2226440c13695cd2f0e45ea888c7dd09261f6478f8bc3178a44443ad8ea10b5e16c477c866f0cca015c63d81b9294207147c2872d24515d962498bc3178a10b42288ec91d614aee33392baa00f52dca9c84cb2bb21f741a98e37168259f45798f1f13be495c2888b6524de3c844a38fe50fb2467c4ae8d6b1fa24434a65900725c243bcbb2824b221a52dc2658af31e3e277c92b87d90a223c848cf895d128e43f452892892f324dd43d98d41296e1f74155835309ba124c3ec8511218a386c8f4964127465a0c0278c669a832b7c8898fc1139a3504a6d5765965a4784ace8a5129f25ddca008fc122062b7c4e687792eca1a5c3958e010bae439431186790e99401e78f89df24ae251c3ec919f12ba35ac7f28fd1221a532ca9c824b02c61f74a5b84dd1c6a132c5d195d906a638dc5a0967d092614445b2926f1b562ed4a1290071e3e277c92b89470fb2467c4ae8d6b1fca3f4488694cb2a72092c0b194b70fba137471a84cb174638dc5a0967d15e614445b28f211b562ed439290fd14a253e47f8937f2b9e3c4c6d38d4d1fbe4a248068fff2585401e59691e114a253e47f8937f2c72401c808901f1a9a369c7898bc3178a573c216916b1d9259929bac9df0fb2467c4ae894726ea52fc889958915be2734a8186970db21b548b651e182c6124c11c82331ba23b6c63d9786a51335ac7f28fd1299653e4b8295ab0de21bbc7e0910325122732ae7c7dd055652dc1a984dd09263c7c3ec8bc3178a4444216875b08a245ac7648ea11a66573c8f094a1013e4af42098f84a1fb058c3ee82ab296e0d4c26e849309f21414333823328a63b6cb6890fd075e39c478e80572f1d59f6a9c87d9296e1444a2c8725264e0d4c26594492d7e1f7424990452c7554e652789471fca1f6478f919f12ba35ac7e894b72a72284c88394f9211a1f6cb3e89cd1c924c2c2658f21176a38dc1a9921b165a58acb3d8ba32afe2d94759959d20024b0caed8b651a0e1cfc8f5958115be40346d697a926bd576e57994bf2976342c97095f9297a4ae4a888b4719922d029afd01f1a164d7ab15d21b296e0d4c3ec953909960b1c20283e709ee140cac396bf2d1258ac3ee56898fba0aac26e84cb0926581409a813d1d1a113465d81ef2d1202048c595db2091486e71b8a4f128e3f943ec8f1f233e25746b58fd12a72284c88394f9211a1f6cb3e89cd1c924c2c7908bb5243652dc28184f70fb254e43ee8493080a0b1c3ee82ab296e0d4c26e84cb1e3e1f6499f94f322760ca41c08f4ca437)) (q (ReplayFast.packedGroup 6 0x3a6e7568e9aa48f0c7418d94129f433e84697510997464422a9dcef92a75569620995a49ddf35a47774d5d9c6e2d0488997771ab95ea6bc98dc6aa9705a473b4fff968238dc7908ffe9e3743bc6858f1b2a9557e677c978ca57343bc95c4d5da59652ec6ae52b9a5864b84a124d5da5c22d1c6ae92b92bf136b66d697a8a84b509492390151e2654daa5bc7dd296e3c2480d5021976a2cb45d18e37257244245a0977720424b2c81295a9204e50948088ee72ecd552e59694baa8cf38dca33501ba96e406caa594bd28a659843ed554baa961f6c3ee94bd20361f64a5b8c8b0926385c32892490e7649340a384df2b9a3be472596c32f4e18142f7928f2a460b1c1f08dc509be132c6a7962f24e957363ee901b297a57342498147296e137c106955f2f1a3c340298dc92091385e92687dd296e137c70b554ba96e406cb30524da96e49342588f3aa49b52f492694530fb609b40b1954aa49b52f480d94b70fba124c3ec86e10e76493491c87d92a86406ca5b912b058e09b43ee8493028e137c0b18dc51a8944ae3ee901b04da44aca5b86e10e761f6492684931ada4c5c86d936306c2058caf052398fb648e43038ca706a65e14bc680532bc152f680d94bd174652dcaec8f3b0fba051c6458f2109be420c5a089471e3e25743ec919f144e277c92b97a31fca35ac7e891b51c8e572450996472ab254c4527941f1d661f6c70a95831b563fc49858bb51c6e3ffca7286a11e0e2734886951f2f324b2c80492211cba0b1c27b850307ae5a22a72ce3716822bcca5f979925964024a728d7b1a59488678f895d128e44344ef901b144e1f648cf951f2c8e507c5da8b651c1e5c9c9708adf165a57e4bd49220a9cb2d9497095f925722d1ca5d94e5165a522ca8854bda03652dc6458f211e3e251c4ae87d9233e289c4ef92572f463f946b58fd1236a391cae48a132c8e5564a988a4f283e3acc3ed8e152b0636ac7f8930b0fba137c26594bd06a64c9c8c48b2d1746567478389cd221a547ca5d8cc91a164024b4c83e124ea4dbc6419619009e07dcbc654bda96e132c80d8c8b1e421f7426f8bb50fb22bcca5f9799297a0b1c1f083d72d365b7410a8c8324e95a6680d8a270fb23c7c8cf895d176a251c5b2969925c22b7c91095f8a4eb0b1c93a956b25b952f65b2969921b62b7ca888b2d2f5252f46648d0b25c23574afc5531a96e406cb304e15ab0652dc3ee84df1c29385e1a98e16ab0752dc3ee814709be560c2588d8eab071f64ac195311cbe273452787db29e22d0479089471e3e25743ec919f2036289c4ef92572f463f946b58fd1236a391cae48a132c8e5564a0f8eb31b563fc4985910d2a3e5e64ade8ba30fba52dc26f81471d1a516c1558c8b29f62ed471b8e3925b651449658b652f663f5492f8d6720124b8456f958d201a428ca128b472ed24ae4a0b9002aa6352dc80d9660ab07560ca5b84b11e75560e80d8e47128e3c7c4ae87d9233e289c4ef92572f46284cb2395592a862b7cac18a4f283e36b47908e5f139a54c4a7294b719161f74249910d0fb61b8439d814709be132c92694312d360d6c93c82c71b8a2e8c85186170c3251d45968d7d1a9e55ac0b4936f2ef650a26bed01b1c8e251c78f895d0fb2467c51389df24ae5e8c50996472ab2507c6d68fe51ad63f448da95c91afa51b46858dab1fe24c2c66490090fba124c7908bb515e63f647178fdd221256a4a1290111dce3f7c6d48e25178e2f0ca7b842b06665852a18d01b1c8e251c78f895d0fb2467c51389df24ae5e8c50996472ab22b7c527941f1b5a3f946b58fd1236a57246be946d0fb636ac7f8930b176a2d94a1890db240e2bcca888b2d1ca25394a5e8cc9139a342c88692e11fba3574a8a901124e6400aa39c2972bb9353e82284931c9a593c02b8d4ea147124c0a384df214651ccab58ef91cf2479c0279280a147124c6a2964f1df2428caa74e5f8fb6397c728955b2175560e3ee94b71916137c370873b249a560c93c84212b35560ea5b84cb0fba406c136912b0926137c0a3820d2b061f64a1890db223e12d40b195e0a23f09b43ee8147223e3c341b08c7ca0371f74a5b901b2f6a59f43ec957b286252dc37087bd262e4c4473086ab2aa6436c73492b51ffa1f7424984dd06a60aacaf395d31d5a599409e8e8d1976113465a8447281d55ee3ee94b709ba39a495a943b0556124c1a9957b24ee514c9cc84131f8a45247f6966f076e0ecc69993af027a31ac7468f9d088e4b629ccce692cfa52dc93b945314a21f6478f97b52af62bcc3ee84dd256a50ec79089df24ae124c71b8b4116ca251c7f2919f12ba35ac7e88dab176a4e648f48b2d15be36847fd963917464b0c9d68163221a36c4a6594f92802567496592e1284a40449f987dd055652dc1a984dd1d82490488853f3a7e63f0480389cca4ef55ec3ee94b709ba39a495a943b0556124c1a9967d0fb249dc7f984131f8a45247f68c6b2cde0edc1d98d332c8204f483d8e8d1f3a111c96c4ff38fba52dc95a8e6924ee058c1258ff32cee5804040805320913fce3ee8e69296e4ad45d197b516ca1f6478f967d27322cb471b8b412af62bcc79089471fca467c4ae8d6b1fa2284c8838dab23d22b7c7f98ffb2c724b0caa3927709961374a1d926f2bb20d4c5da93ad02c65a7cbb28eed1cfa403435593f30e1a) (ReplayFast.packedGroup 6 0x4716020917d07ee03c48e283f7008240d4ab18dcaa38b1cfc8e28dfd0e1a16349975681a59247cca5b87dd25fa3a0a964d2c90fb93e8601d80351bbe3e827b3cfb1265532068f994b70fba4bf464092c91d053206a5b83f723e613b465b846708be116c2318513008232047b386a1049a1f74b40925b0e7e38ac6fe91c50e1a1634997c6eb265e3c4a640d1f3296e010422d84670a2605c43ee808925fa0fdc6409253235a38ac8be51ad88b652dc3ee94911d0608bc37586ed1a7640e48d68d34990309346408c7f24b23a0c0784f67a96e1f7469982a31ece336c66b83f7060132dea5b91f31f6204d40b8824d263a32b465b8cbb1bea01040d54df588b211546fa5433a86606a46558f68a42f1f74244841d242d59e6b3c93d6aa73567ca9c51c384b2470a8f9c87923e61f6c33391f11f7147cea5b91f304b21ef43ee84ed01120fac1a7904f017a1024a68914527be4eacaf581351dc2484c0b491c31d89413e8f988790fb6199c72987bd296e1f743db84ed209e3cba8e1c47d0082411a909d4b704b21f749099219228d413e02087db209e3ee412c905103523e6c09a813308ea377c8e186a10bde17b4a928f570b1a42fc6f98e66a38700ec1f5808904b2333c84994a520ae0f648e18e429e5f52dc04483eb069e21e43ed86671f724b7c9ad9124a3e721e49e155bfab7e47cc79754a5807652929bdc24d1f7a4c3603e930c9ebb1fa49a084791f354c3604f930ca2bb34f48ae4fc782d25112b62c0c72d894b7e3ee849325bd47be17c8db5026a47bc7e381f4a5bf1e6496f92a909da1f743de82ab296e3ec47ae92df26f609643cc94dd0076576403e93a50d560b1c83555d9abb2379aa6ed2df0d5652dc12c94dd0fba1ef4155879909da34cc88584b10842107c25a84a91cb6594cb018de7008201f49d2870f18ea57b2885d10b06d657646f3506b8e1e0fe40788c7320d54deea5b82590fba4dec09a9643095239bc8248c6f196e31a40d452dfa9ba1ef427692df277255143ee84ed29ba3c3c96f93b9296e3ec412c82ab2c865b5c77b5545aa8a0d4c8855545a9ba1ef427684b518cd4ee63ee82ab18b63174b0252df8f325ad4a5b8f5d25be316c2028f0f29ba1e3c6da95d300764ee47e982f92dc60a5c23e93e2a5bf101420994b71f623c3c3ee82ab0f3213b496f8ef72a8a5dfc350870caeff537427687dd055652dc7d88f0f25be3bdc69980411b6a50b4bbf8e6b234606cc2588eaaaa8b104c34b95451b4a02241a984cb260d5dfea5b80bf01860fdcbbf8cd705f93bdea5b82590fba4decb2184b11ded4b7e2028f0f1eba52dca6e879909da5d54b5a866723be0fdca5b804108261f7415595d92c824b7c6998db5285a370417e95e519aa452a787c7dd1eba52dc12c94dd05561e643ed8f0f082610442028667246e47c481780410e1a05a42f68e810d4e574c7e6942c9e1f1f741558f0f18ba316ca6e96049e1f1f6ca5b8fb104b21f7415584ed2dae0dac89b8ddf2c8752dc03e937b095232cab6bc8791eba13b4a5b8667209e09643ee82ab2dae4dec740803520915b5e27687bd29ba1f741558d332dae12d4824913700a6590ab6bc35322153d7643c93c306a63d74b6b94b71f6253743ee82ab09da599c3bd8f0f1eba5b5ca5b878f252e45047d894dd2cce1decb7293af095254eca978db4a75f53749d78db51f193c3eb728f0f1ed254ec2548db5195a4ddaa97ccb52a5d5b5eb6b87dcaa771f74a5b878f1eba4a5ca9d9141049a3e342588421083e3a0c7ce4f8d8fba0aac355877b29ba1e3c3cc887909da3d9c7c681491c764bc47df969d243e34fc3798754a52f3ec4994813707ee4a5cb084f5da96e3ec43c7879910f221c47ae953b1d4e57648a094b7049a597470f8e41094e21c4a5b8fb1049a379c69c95731df604dc8b0565d8fba124caec94b7049a5374155879909da59742588d8f275e36d495094911d06574c71952a19e9206cc9508324acbb1f7424995d9296e0934720932d2922107cb2e95d3275e34ca7aed06507ee52dc044824d23aa5b9c1c54e1f817e379aa9dc5e70fba54ec35596d7217554eea6e87dd0f7a0aac43c84ed2a76143c25890bb1e0e387c35386a909363d749d78f8d27f636d40a484130cce0c9471d8fccaa7752dc7d8824d0fba1ef415584ed2a763c1c70f849b2a6e13b43de879929ba4504a9d8f072eaa52dc7d8824d0fba0aac3c787bb0f6e21e420986672576191c325871307ee375470f849b0ef65d54a5b87dd1a96348cb8694eb209212a4a949570a9d7574c3ee82ab1d5a52dc12684c129d64ebc7c684c9285a43540d782449bab3754a2480892cee31e2a9bcef327f6108420f84a9196601f49c04fcd80ae3f32a9dd6d70fb94506a5b8511058e4502a6ec7bd296e13b47d8825906a65374aca4ee78112097c26881f0ad2b1a3438e9694aa0b5414a5852b9ac724ae2884d4610ea552fea5f8f212975365e0208d969fc33f848848ee6a15f0b6c85750299df208bc11585ad0b0a40a281ac2d507ee496c6e7807f01e2041c9e993c49e03026c780503d86d640f2ac7c107007a0cccac750bd840a080c9174f93810a0f1c08b8f92a9632d0471b94b09e27010412892fd07ee05ec04492c91e2642f407885bf23da015c81a8d2f27a652bca9d8fbc9e274b247418e72a45b022491684cf22a1)))) (q (q (q (ReplayFast.packedGroup 6 0x3e8c9a08d330ef6447409e85d122113a36a5b808910f213b48328e8d226e3b4c3ee84932ba64b7c43c8f4f2a5a13b46ef9361296e09343ee922b2566363c9e94e8da96e3ec412687dd2c1204f47464cb5a02a1f747699137092652dc044952d05564b7c43c84ed242e32d49e993a92e961b5cb73574b9e9e419438986f72e955b9e3ee94b71da644dc79994352a5a13b41559217011232d49e9849301124bf41fb95d321da4f12a96d70d296d3ccea5b970d1e6556968f695a50b653cce799901514a252dc7d88a13226e1f743de8ed305564b7c5da887909da4d84596952d06ae1e2c37586ed17465b9c65296bd20221dec77d911d2bba5b9471d85d1052e05243a996a31fa65182b5ec879296e1ef496f936109da1f7476991372a5a51743c596bd2dce134426783572683010412682ab092659040b195d31d5a3bcc699840f2d464d04a204ca586ae38dc5b282ab15e62d0434b916527ea277c24d89cd1b164db46b4910d220e42344ae94f926fe567cb1c97a925865ddc96592b925c22f0c5e293592a2a114c65294b11c225d34a5f56e787ee52dab5ed4b707ee475ea5b83570112475c1c596bd1f62022412696e72ddf11f43bc8e3d8ef601048f7552da96e3ec480a92df26c2022412691370fba1ef476982ab10f213b47a7906528ba31b41fb8293196654b471e94b7049a5bba71ed3831c7a3ec412683b92ea24af49e9944d1a761c4c97885870ade3d1a71ed1370fba3b4ca5b8d331b6a00f40788c731c7954b6a5b8fb10112093465981f118da0a4c1fb87dd055654b4a5b824d2ddd54b638684132a5a34cc6da803d19b237c27fdcadf1e4246147fd4f338fba3b4c24394b7226e1ef4155887909da485c799846326fa32ecae9945d28ca34ca65dd2df26c13cce27687dd0556485ca5b817b25fa4cb265ad4b7049a32d2a1dd43b19de3cca9d4c4131e6e459c029950927a64ea284bd59f1f9e273484b8948996b52dc7d887dd027a3a3465a8cbb03e93bbe77794b6a26f0b2489b4eef84ba093472956efa96e1f7474181431b1f4e4c6518d8ea26f21e489b96ef06aa52dc3ee84ed1bce31b40a182e505ce363cab68ca3278609349c951378d563b4ca5b91370d561f7476994b713be3ec450995392d72257289bd1371dde4dfa89bcba3296e3ec4a5b92df26360fdc89b8303160e103c3558879011252ec56f971f05d20bac1c38c6d262a4194268912520ea4044b7e87daa977405496f931b296e1ef47698e3716822cb4b1c8b6525861f745798bb52802567496592b925c244349ac9515296252ec8898e49202a104cb3385eb0bc64cca777c9df1f62284c6b48eef1aaa3fc452891072176362aa9ccd692136441ca7c8a512176273488695389c9310444ae89cd1b32284c209901525be52dc43c89df1c92567c4a497a90e1a2944388878b224a199c2c68646a26f13b43de87dd1da60aac89b901525be4c6c71b8b2d0d562d945798b41296e2ed443c849301125c4c76987dd092613b43de82ab274653dc027884106415c4e95c8f2110820fdcace83212802013c56f8ddf2e3e0ba417682eb027a0e1c6368e8d20ca449465a90112e261f6a66ccc7301e144a671b8b4115e65ddc95c94f7009e21041905015858e21e4a5b90150fb6199c7d8825909da1ef41a78ed3080a1f7415584932a1244a489b8cd92ce24e8c94392df1f7244940448ea52c1138c65a08e312596402497094c52a2a52fca5850159da61ef43ee8493080a0aac276834f226e4e8c80a84ed0f7a0d3ca5b8c5b18c659c465a8cbb1f62093498e5015858e4a1e8949509250d54b6648952ca8cb5c346ef900527a651949c050118dda1bac8725515aa2a404480a8fe11a993b4e7699135296e47cca7388791da641947b3925b19021dec76285e30112058c12687bd0fba13b406383eb25923b6499c86ab1d0a1cfc69c804122fa0a4c96992610b7e57ca99cc4ed0f7a1f748f9925b0ef6539c64094b7018e3b641a7808925be3b4c8e583eb26b60ed443c906525920a5c8b887bb267242fc66794b7007652746994ccf999e4f1c39f871923da161c35f915b24fe439289ac6a10e7e1c32a4ed4b71f6209346594ed3a4b632043bd8ec50bc65bfa76cc6a1228e3b62a73d2df26c1496e43c92df296e4d84a2e92df23e64d840b194b7049a496c05f80c329220d5c1fb94e708fa470c749813324aa34bc14996a2a9cf47cc3ee94e70fba1a848f99147208a58eaa2ec3f7052a5124a2e96eea4b747ccb2091f30fba496c27688790f7a1f74a5b92df23e63204769873f1f62022435090bf02c609343dd87b708fa1ddc8e1804124aa04dca4e83b907ee45f407891351936045c6478c95276e47b47738ea520ca133c2a696ef0dd61bb47ae90f11f5233bc9b5525ba9ce47cc3ee86a1228e4114b1d4ed382c60934769847d1d2601041fb925b24a93b4e13a8ed32e861a840b1824d1d8a451ca7691250bde381c76d8df32d1e489c7d0925aa6f7199c9bd56718fba59c4b7c8e8ca7b300ec0e393d8a84b2ed46308c5d174653dca1252c987d6475aa4cd4991a614e0e88793831a653206a5b80410fba52dc8f9817119024b24b408cb7266e1cfc6678089049a0fac96985bf269e4bf416891ed0b5e015c04f8f2724c132dea5b96810d424b2465b91f3049a4b7c3ee936101124714b408e2b22f9) (ReplayFast.packedGroup 6 0x5a2c8b290b3288948eea5983532c3a52dc04484cb0d561a5c35083f7247609646758cb1255a07b40f88d331c7a36d401e804f05f2588c3ed8d872ba5588eb119577031611ec6608f5d0932574aa59d61d296e0224748524fa49e52ca781c3ef1e054f56a5b87db049a02fc9ea8f4903ee3ed2b80d7011b2d32c6658838aad17388cb455097a136293c3ed93d72f52434c84b8a26ad1752dc164961d0112132c12c968b2a9e509c9f484ad096a48cc7e28e08a7d34fa4732542787ee0964a13503d817e40f2b0ecfb1296d45563ee91552c3948b62389312a9c334dcb6550a59c161f7a936cea524da330c85256ab826643026e7c259026a5aec8329350a84f5a6ca13512f81e216fc7b94e239c4652dc843912e9c47439ca5b521587d65b829c7ceef1a664cec9c7938b1d4a48547118f50a133316462f8c6126754a7e126929e98db1f7c6369760a63b3bbc36b8089049a5eb41ab917f263a07b4109821509a2426480b8ef107ee373cb55979129c20c04236922c9de3142477884132e9d5e460bd80891b9e5e441498e83255550eebd686a12f5a0fdc37086ed0dd63bbc994808906ae50ec67a9473287634ec7db80bf018659b46975473a8e6453c9d38f331d9e4f64b76543b82c65eb436b8fb707ee02fc06186e10dda1bac7778089049a0d5ca1d90d92f5a3edc05d873f0e2237cc2a691ed0b0a1b5c1fb86ed0dd60224126835729325cbca4c86ed0dd63bec6d9572fa8e63bec9ec80412e5e5e42a1dc26d03da13448a7848f28764264697972d20d1453e1369757274e4f643ee978d1bbe491aa4cd0d92f5a3edc05d873f0e2237cc2a691ed0b0a1b5c1fb86ed0dd6022412683572932010c7bb972f023e453cbc88f7d2b4d453e04494732f213ede04483571f6e436437686eb0dae022412697ad06ae1a848e1914f07ee34843ee96cf21124e02690d4731a423b143b893a726d635c436293d91bd637b438890292f2158de04492012701436686c85130dae02241ab86eb0dda1c2cb1b947321ca5b8cbc850d9818e4362bd6c6e12f5a3bbca5b824d042a4c72bd6d7ad296e36cc74c5737ae6e346e2478d1aa2bf0b247e957ad9dde52dc044824d03ea5eb4a5b86ed1d321bac77d848f02f602241268eef22fe405ca1d81ed09a2457c84a92651e7a119482550958d52015c0279723212a34cc021829507ee4762bd6d4b723863bbc1268e99091e37cc69d85d12f5a3a9426896110ea60a5c8bf9017263a3cf4a1d915f24ca013c6ef8d332722492abd6d4b70112093477781eca8771394a1d4e998dae51cc3768eef296e02241ab8e990d561a5c97883f72892470cbd694b701120ee46ef96ab1b6a5b8cae992530bc64d9abd6d23d2f593a6637686eb296e546c37686eb1dde52dc3b6914f1df6277c6c5917f0dda1bac6b894b71df64f644e68b410dae38dc5968a511dde284c6b4908d220e53e49bf8e9916ca52dc9948af3221a37b45d1895d29ee567cbc98dc72eee2ed495c5473a96e3e0cbab523d8dda0d5c91e9473288d470e3bd91c2aa3743948e15515976a545274cc163296e3a64385824d24321db437586ed1ae25542b1bd4b71dde45fab94d1c31d893af66db8ebc9aaf4d6c66a926c99d7133c0f88ceb071532c666a91d49c271e9c3ef54198dc21f7ab02c7df0c225d849fb935aad6f0a7c19b8f369bdb09346f64d438806350a681c7df1ea24e3e27692df271543b674193d321d959e67778a1312ba426c8699678a65b3154996574f849a5d3c9c755b79f6256dc9945739a96e022426583530ee239dcb9b4e3d88fa38f283cd079296d4c1602b8051260a5ce43f5565f8fbe4b7cb2f5761aec21f7aa38c7df0dda18647a95099830242640a0846328e142660c0824d21321cfc681938eaec34b7cbb053738dae4dcaad3cd37017e3a0c14995a70fbe4f4c0bd96b726c2123c0bd82a505260b241fb8089262a4804b5194491bbe1344b02804f2832103c2368e12ad6f3a0c1498fb11f060934b5b8089196613442678cad19620a946ab8fb1049a0224b944d57891e0fdc164826704ee462c6ab848f19ee33cc67a96370bd6546c0dd4d578fd2355c39f8eac9aaf355c3f484031ef64c948564f7d9dde0934044813103ea32b47c1817b1efa32ccb5b82c919ee33cc67a848f09a232c40de81bb04ee015cafd8ca90bd659d2654c5eb2e4611640219252995b32b4654931c996332c4a1b4f839f061f6c0b18f830fb63ec412680892cee4b7c6598ea51ea240543098e932dfe590280acea51bb555a623e94b721760104ab44eef9f6252da7c1d4b70c223ec404492df197a18443338f83042a04d40f54f8384ba09347c152df89da21e43ee94b725be0aac79987db1f62124c0448eef246e4054b048ea5224940565d190150f7a3ccc3ed92df1da6293c4ef913710f24f0c88689cd0cce48dc72987bb09da4c6c3c59124a6372d9498d8af3165a52dc7d88a131ad21f749b6895d2136441ca7c959f2f525ddc96592e11c6e2d04846937f2c724b0c24982ab176a3d3c6949217257254549ac8d7929625694a5f80571f96459c4a4858d0e25485e3ee84930556485c9d487690e195826b0481351ed232b40f54f33a96e02243ee87bd1e6650d489b8ed3055621e427684930cce32d474683570f161b5c37586ed1ae2191c1fb95d328ba475c74784cf09a2)) (q (ReplayFast.packedGroup 6 0x3d3c6ed97551a4a48728edc5e723b534fe69f8def0d42360439c94190e323ec4936968521ae4ffc1638e23296e01041fc941920ae3c6423e8ec52062561a82bc6a10fba051ca5b804104b20fe4a0c90570b16526c74b8c8519ee34f43429309291a3ba4bae847b228e31dcb438d3328424d5cb559676a0af52dc020825920ae5ca42f78d71284634f414b80891d2e3ba48d5925102665052b94d4b70082388c12c8ec52e5211f4bae813502660be4adf80c51b714ffe3508d811c463c1a86bd4192d0a49b43508d8121ae388c9ff4d3f8d421ce4a0c87191b0252dc3ee8d3f2e8e3d3c75280891a4e1cac1fc86a11c464d44849971f026636f4add92331f11349e3508d81296e50647a780890e721c646938ea51ea648bc2769037234a53fcba38d3f0fba09641fc8e2326a204cc0a3970f0b0a161c2c6906d040e027c7a38f811c461a8485f8ea50fba1ce42f685ef02d2508c9828749228d4c1602081b5037a015c0c993050b6256846de92009f033e04762947b02c639daa3dc7dd028e010412c876b1d8a4f7482a97bd08fa081cad0809f1a66345404885b0ae1f01048be909324fa36e41ed970e9a7f52dca0c97471b9d345687a85851eed3dce03e80c11ee54b2e67b8cfb19fa3b7a9e1d2a5278553f612c81c729f93af6a5b80c11f795d7e12c8167008211d4baf4dcf8112373c3ef4fc998c63f2262bc0bf1f7931466288c571d79579e28284992bcd4cb6629932cade7093470596f2ac6b1cacb1a4f978e4e1c8417a884105ed4e0e7059382a3df39348f7537b817e4deaa44c667291131de1a58c76a39347243ed4f039e061f62bbed2df2ef93b5e96f8ed69cd739ac3ed4d578112355c3ef5267818e499c3ef54a5a94a1f6291dd23b1f2d41fe1ab907e9bdb37b43ed4f83a96e3e0c3ef4f1b9e364b2a966ce0b2599346670592cc9d17382c74550ab86a648ec855517f9c1645fa78bce0b1e2d4ca670593289f633ec4a5b55b9a4a656e417e507f852e1bbc98a508da11a4dfa6b4c9df1dde284c6b44e0b9f6252da726cfb1296d56ee3ef85ef04b248ec3bc965f1c4656ec3ee849b028e3934705863720fe346415686bd0d7e3454273938b1ed234fca3d52ada55a1f7a84bd0970fbd48f691e87dea87750ec3ef531da63a1f7abd6d7ad0fbd4e3e9c787dea6e74dcc3ef52dfa5be1f7aa2ed45d0fbd357691d8d5ca7eb4fd43ef5237a46e1f7a949d2930fbd4ff691d93fca62f4c5c3ef4e639cc61f7a6e1d23b1b85402e80587de9d3b3a743ef5357a6ae1f7aad1d23b2b454a9e95387dead1f5a3c3ef56bbad761f7a7f5cfeb0fbd596eb2d87deaa87550c3ef51f1a3e21f7aa87d23b2a1d564e91d9592ab0b48ecac25393a7261f7a9add35b0fbd5cf6b9e87dea4c34c5c3ef52e9a4764ba27c8d23b1f21481e90387dea417482c3ef53d5a4ce1f7a76fcedf0fbd3e6691d8f98a5171bac3ef4d819b021f7abaac6ed0fbd48be3dc87de9c7b1e443ef54b38f2e1f7ab42c6190fbd484636b87de9bc71ea43ef526d8c2e1f7a7f2cfe5250a3f9c7778a12a9133be4a444e4d893605a47778259247640dc7a78ea501120fac9a88dcf02660d3c84391711aae34cc8228e4d009234bc9368de2acef020c86f80f0a43352dc3b8876b02d24862accc4f92b3156e614b95b89cd709b473551c9a96e058c6f655558ef64a8c387523bac3a48ec3d594b70dae55d409b955507ee096426591c92cee02249089685267652cc14b837306fa4f8c71e86ab1bce0b1c98b809b09c248baa59d4b707ee3f4ca2786ab058e4a8c3875685a96e0fdc12c84cb2cee022462e9684acef5874a5b8089099632ca900d2010082493a91dd4b72c3a132c044921104b20d4c91d96771962480402094b3249d4ab60448dceacef0fdca5b523ba96e0fdcb0e94b724760934044967709960d4c1c58cb1255a34ccbaa92110076480474180f118e64a2cb0e94b709960224966816327a95d56b0e94b709960d4c0448cb124760934b3b838b255a34ccbaa803d01e231cc90092112516026c7de528b9bce4a2c930523bac3a0d4ca5b8089099648ec12c92112f521e6c3ca8f7523925b6c3bc8e3d1bce4aa4163931727f20aac3ee57a9ac3a52dc3ed825929660d4c04484cb2f520fdc1c58cb1255a34cc02795f92c3a52dc265835301120fdc65894b3247609641c592ad1a66475414b9385026e5a2c3c9874d2c460b1c71e568b8fb65a2c91d94b721ce5874265835301125ea41fb8cb1296609641c592ad1a6600ec8ea829724223914ab286c10d8e49fcaa585ef1ac2162c6dc55f9a3e23d0cafc87dcaacb55940b49738af535a2cb0e84cb296e48ec044825929660d4cbd486eb1eea47541c58cb1052e4ab482290411f1634cc15695ef080a5532af7c04f0fb642ec38695ef02d23e6c23e90b30ee15ea6527961d142625748cc8fe70fb65a2c91d90bb139a366488394f9221a277cacf97a9165a2bccbbb95ab211a4c2ca5b825906a602242658ba32a9633d467985ef27fe1db491b8adf08fa0104a8983f72cf6444c8f795111b5a519c16390231a162d9498b9009204157be3b5849b2d05552eb0e84cb2d1652dc91d9385026e0964a5983530112552caf7933d242a0fe47ba965519963c14388554ba96e4804aa5804f093642ccb278f432ad657f469c90f0aa971dc4aa5876aac47) (ReplayFast.packedGroup 6 0x39d4a678e4d1cea0224020965b190a4f04a108ee71d4a04dcadc8331065e4174bbe5509880a0aaca8486a90d4e1c2cb038ea525ce45c4956954caa131f7427382ab296e010485d84932a1204fc09a8f69286632e40b495690ed9542620282ab058e542427383ef1a663bcc041809507b6417c64e80f0a99f022483294ce9ddf52dc3ee8eef0d2e5c7c2f685ef2dd2459485992ad2af234cab53d48d0fba38f424996a6ad0b0964a5b526d9c4638f2b2fc76d21661dc271ed4b716ca38f4b2f926d2d0a4bc490384131dde523412c80411d2e4c5cb1a917d1e765b749cb8d02adbb1f7427382ab2dba4e9416482eb1bce42ecab64f3b9dde597c79d8ba316ca2cb4a468e3d24da5a149788def240e4c5c71b8b412c6a25247f28e471426289c7f4917d2f0253e47f8937f2c724b0c12c8e971e422bcc56f920d28021f74ace84e705563fb4877938b1a664b84a125635a91a2d9471e965f24da5a149788def240e104c38783f9262e3bbc12c8e972c6a161490687dd09ce124c15596b91fda4e2cb4193cf1a66015c04f82950b66513c31b876ca41b483469f4f3b808209645b28e3d2cbe49b4b4292f10e1e481c97392d71a061f7479d8493028e0aac7f694612d620a5c33d8f971ae25152b2fceef2cbe52dc12c8b651c7a1f74249814728be139c7a78ea501120fdc6e7905502d2593c66e933aa0ab3bbc752935102660fdc3ee814704b2010482a978d040e013c64487dd028e059c164847522f24554763962f20893226b8f933b2e3a355c6448de699bb1f7414a82a119b9597e5b2965f1c7b523471e9211296e0d5c1fb944901125d549458d711b16346c247816720aa360cb9b8d332e7a3a726c5d48d2eaa4a2c6b88e3d20aa362c7c190a09b1738f49089419296e0d5c1fb944900820224baa928b1ae22cb45798d8b07ee33d469b8d9f223a11f4a27956d052634bc80b809b1fd659143ee4d8badd234ec6c592df246e32f480b96369b17362c85d877b0d5648f4b7296fa9b172e8c6b48eef1426362c88389cd296e43dc723971f1ff62b7c4ef82591e424434513938f21a6071c796804f2b92563c0b1978d28022574527909717665674acf8e309c7b3bbc9089419296e0d5c1fb94491746010412c80892eaa4a2c6b88b2d1e42284c8868af324da37bc71e96bb214a4bc451390f71a6e391cb089445223a367c56f8ffb139a362c23e944f13be35a488390d32ada0a4cae48d2f249e500480b8bb512ba567452790972b3e38c2b08c3f706ae3bbc0448ceb2892346cb9b8d331bbe5054268938b2ace41fc09b84e5022e5844baf520d9c9a0b249068c5f20ca5a6a62fc21704b2021c62f8c59240e596c9e0841306f20dc4276873b1d6934fe726847507ee01049568e7aa91b476ca468d3f0fba484427392e7296e1a841fb91df1a06388c78392931c8a3934a5b82590082421c1638089069e45f437a8e9724fa0f647c783af05460aa4822956b28c53e3e1be8f8ea91b5234a5b80890fba0fdc02082591c4631b4273848923be3ca40a3935306ae4d2c39f854d211e51629a9c7dd18da139ca4691db1c9a4d4c7118475296e096497e808907ee059c24491df028e5d549458357269635c485290551d224e3c7808df92839423e8478d1529d131b6a468475296e096402087dd25fa02241fb92df1bde597c63693f728e232f4b02945d25165afc6b88ed725be52dc6f7945d07ee0224b028cbd27ee31b43ee948d25fa34dcb804ed79dae34ec0b390512e0206ac62694e1026a5e42b80d6bf08ea0964020808902ce5c048289259035634bc09a920126f6199c854548da96e1a841fb8f07291a33cc67b8d370bde367ca8d847d026a04cc9e9944929364b7c6f78cbd2d7e495491b549b8d4252dc1fb948d1a6e17bc6cf8cf319ee546c09993d3289204d467a825901121f7479484e7028e1cfc2a6949b271653a4699858129495236a5b8f0704b201043ee86a107ee523423e847908f61db4a76914702d25ba48ef81472b0e0d3c85a922b262a340c14b90452a3952368ed94b71e0e096402087dd07ee411c09b948d25165ba485293e502921a843ee94b723b60fdca469755251635c49ee8357289251f4783804104b2411c09a80890e7e5ef40208259208e04d48f392df246e32f48b89254a3cf139c82a82c7040e479c17c80951aa55ef6a2c8d152f7a022496f9237254e32f4a1a858d2d195ef679484e720aa081cbde963ea91b3c1c02082592ada597c27391df058e421ca4682932ad64304b3b90b0a3b7476ca5b825901124b2c71196951d8a4b7c6f7965f2ec251c49458e131bc635c4a4087810f061fac33086471e563c42762d1db1e521f72965c77925963ca43ee51dba96e1a848ed87791d8a53b497291f12dd256ea965d2df1d8a597ca38928b1ae1476e3bc873f23b6388c96595610d42383c3868e6323e2402c6ca94b707ee022412c8ea324da37bcb5d8e3d29361dcc3ee80430d62139c24d8f7727c6437c0b3814729fa4182751c73f1c464b2c3508e0f1cc647c48058d95296e0fdc04481671d46126c3ee917d286a3d0c7f58ef909ce051c8bc820726963c8a830d34b1a65476e8ed8f070d4241847118d2524da5a148528edf0d7a482a692cf071c465a5435090610f061e048ed85e71a4a1ca46ed93870fd6198c3234d259e0e388cab04ddb9c26))) (q (q (ReplayFast.packedGroup 6 0x1aa4b655395a91a52449ca86a70daa4a646b282ad08261cec9fc5395a72a5234a5b8259008234e4a488d7125e23594209873b0fba137415593a51b7535c669c8d7118c65234a5b8cf5207a5b2a9cacc63272a52dca468d3929221c9467e8d710fba0aac6988cf5207a5b2a698cd3929221c9467e8d71189a314ca468dc118c6199c9788d3122a61dacb91849b00ae5a0a67ed49119fa33dab91d4b72e4616242c0929d0b66027c62b5395a96e4e54a465727a96e0104a46825918c65244b93866706a60fbc78380c1272a4c3475e4f07a91a1f7426e94b71e0e096435091a7027a3bfcada93dd2201469ea489727291a1f7484591a709ba52dc1f7835318c6199c02092e50d42500c69982a31e32524439f86a1292d3c6678c847d29da531c69b80c5227241646ad805728de4a548c0914b287a335417e54c7a092531a880d56b083e4402972c7dd296e318ca46949125ca3c1ca8b85ed0bde356ca378c5caa2f41e494e9079292252dca8b860f0c1a3174a3785892d913176845825907de137401e8c5d18b63dcc8d391312b263e64ac2850307c246fcb078f0303ca046ca5a9046a5cb5c9ca485131883e4124ab5913098c71f74a018c631b6a4b94936804f0926524415597271fda42dc9324c63a96e316c77f948d2c3a085463184e129125d5c7a2825d2b293bfea5b85e704b205a4ada52e5858e1f749728333009e124c1558efea5cb4b94a5b526da80652dc9368d32a807316497294b699ef33dca014f1b9ba63af4697544ba96e010462e8c6307ee512a7b8d4b704b256d409a816923861db2adac1352b69583e1f2960f1ee154165a39504af335e6478d5283944e4a0ab09c3332c255246a488c510ef21a5cb2f5491a922587426594b704b20224748933d24da5244b0e94b704b2473c3ed8e6b018636dc1fb96e0ae0f5c1c6b85491a92252343ed5491a96e0104628949123b64e1409994b70ef21a5ca958cfb25d604d47398c5129224e14a5b87792a565c7c09a808927c60fdca5b53e3a7c642cc6ef4e739eea39cca5b86971f8e54ac24d9267054a5ad4b274e739ce6550c739872b2a56126c34b8fc72ee60a94b27d64f1aed4f8e9ad907f27c54bae34b8fc72e3e52dc6978d391ae24baa67dc133026e126c705825919fa33ec67b8d3d251644fc6978e831d4a3ef43ee92bd1eea355c822963aa70b4e14a5b82592726314434b8fc72e3e1de414b874d0be60bcc6ac53859c1652dc9c28c510d2e54acb8f8fc71e2e5244a5b82591eda38f462e8e0b01123a9426784d103ea084c82884ed20ca13b462894b704b20224a48941929664fd46339125035246540e48cef22a14196832863d2aa24f3479a92670826319a828cea518a21a5c7e394b704b252447a893f5035241441fb93149edb45fca5b4e3da16634ca8edd4b7006a31448ed86971f8e38f43ed80c300a60b2c7b651dba1ce52daa48d48d292231449e681692e3d4f369e687daa9235244628835723b65e0457987792e6652dc596910d1c16031c06180bb1426257434b952b2afa4f548cc89df1ad22d0478a95391c6e4f4c8468ba32d1e472c6818a27216659e4a7b9777176a4ae2a48d48d0fb5476ea5b91db29221f6a882d60f220a3d72628cc51291a1f6ca5b83f700824614b8e8e4d18a255d412c8089249e0a4c17b8ee923ea3f4c23d8db5065e5a8cb988e8b1cea34249e084ed1d6d493ea5b8e4d249e4d741fb8041230a5c74a0587daae63022496f91cb27823a94b9856a386ae5a8aa05d38104da04cc0a0940b1b2146169ae924f296e39346288ba304b2284c56f9185165a1aac6f382c72d1e04cc5b29219291a126c3ed8a5113be37b4a1d895d239654e484d8a27239a434c723826d0282502c9eb94af036a524493092a9061e2ed4894535d86aa52dc628948d0fb602fc04d935ca96b11e4a5a557598a23c5ca4687da98a352dc7268c51026a55d2628d4b71c9a473c628924f04b239b465890aa9cdb1f6c7368e831bd63be472684cb04b2010404483f718a2473c74180f1192a44bcacc8db51ba25c341b08fbd23f233ac04f94c919be390c2d7805721aa104c2428395064132c6a5b8e4d011209641fb84cb06a632c4ba88ceb249e34cc8228e4d296e0964aca804120a604746608cf108f63e6ca1486ab217533c667887e9090a593a678c49919e231ea927c1630fb605940b08169296e3934a4684cb1b6e4e140c5818d1c9a52dc12c80890fb652342658cb307ee32c46288041249e0e2cad1936516ca1f7472694b704b202243ed948d09960fdc658975107162ed43ed8e4d291a137471b94b715be46145278a13139a47447f3895d1b32441ca7c91cd04b202242658cb31a664f6c88683f700822cb48298db5055647bc02790f51fda3874a7486c715e634744ef94010726567cace97932f163abc6ae54e9828e53a29b2c08907ee0f741f0936524a542ae855948cab470d4c26595a30fb94b96936948d2c3a39d412c9594a92f525c3bc86d90daa53b49728d30a4db52341fb808909963f22a46d48d1c7a49b4b538e4d2d0a52dc1f787dd2a125064a468e3d296e5a9c9368eef1c9a5a1402083ef058e1f74044965b1fa650a4199829308fa11e423d965f0d521a9cb0390a51d4a533c9a88133218203c4639961f081637c2b2dd4b724da5a9c71e8eef058e0fbc72696852832) (ReplayFast.packedGroup 6 0x1f6c80b824d232e4e042319004a4d349a462c86ab0d2e52dc1fb949126521f6c7058089049a4b9c65994b729224b5c1fb93290fb609347058c8509a20e0c1bf83752eba3f4cb7294ef19c201047748f1702d25c741848305065e5054a098d09026e46e49519540a9df52dc1fb949107063f4c70584d1049a3214a778f0b19c60cbc684977c996732cc0f6973f026e0104adc5269a96e4ca43ed824d1c16321462c86ab08be1a5c230845524d2122c98982652581316635094b70d564ca43ed8e0b049a1a5c0448c59042a32cc6568e871d4a3e0ca5b87db1c16093404481f5026e3b9c80b8c8507ee4ff413282712316494c01b8d2f054a0a4c74d5253a96e0fdc92982fd08ee0a5c3a653fda7fa419a7c1cf832ead3166a5b93290fb609347058c850d2e1aac62c8db52dde48b4a5b93290d561a5c62c96ef0fb6093480b909f264636d470583f701123a7c973919d296e093480b909f1b6a382c64283f701121aac109920308da11c46a196291a6652348af9711070636ba8cec1f1233a0e0c1ba8fd305fe34cc6828fc527224e2437a8712a45b48b49e28213240611b46a196291a3634ca9e2d4b7049a405c84f86ab1c1602241fb81f1233a3a949e2948d18b61d329e2d4b71c16093404481f5245a32141fb8d33278a0a7cb1482952e3a3a241cd8ead073200dc68492af27a55bbea5b8db526521f6c705808907ee0934a4896ef1d7e480cae994b71b6a0fdc7058089049a377c699829f27da0a546828ead19ca4e449bc955709a20e4275fd4b7049a0fdc70580892dde52440f881f5070604dc7e98ebf1f6634ca62cd4b726521f6c1268e0b190a316463082172ce64264ab38ee7022a046464b94b71c16093484c8ea527f9325e64b949125ae517c74f8375294e3adcbd782710e761be48c595e90b55325ea5b93290fb6382c12690991d4a0ee41fb8c9720d23e4c2768f509f2752dc7059567022a085c04a8f931dce45fc6308c59049a32141fb90831d6e328413890ed006e463264bd4b71c16559c08a8217012a3e4c773824d2132318462c8c8507ee3a7c1c18c971d6d4c8ea5b87db018e4c8c1f790ae98b752dc01e8c5b18b21abc23b8e7aa91b52dc35582970d5a3f4a901d4b707ee53bc9015361a6c25242916d49109fa52dca48824d245959ceb3994b6a6534ca4a465515a652545298ed32926395eb699497ac9aaf4ca46ab5373a6524dca7c1d3291f054b7e99492deaefb4ca4bbe52d7a6524b5aa2fd32928bd4d6e994935aa3974ca48e55361a6524d82930d32924c14ff699491caa4bb4ca492e87de9ea34ca47a85755a6525d52908d32924214b9e9739329a6524ff4b835493a9265632994d4b726521f6c0bd850f09965c34996835325d14ca626587db296e022499496f307ee3e4465195b70d561a5c6618c911f221f6ca5b824d292258747ce95b70d56541426580891a3213e428295fb2e1a4ca46518db71e6e3314697809b18ad32467c887db296e0934a48961d1f3a56dc26580891a3213e428295fb2652328c26580891a325c346db8c5719221a5c35583f71f924ca409b83f72de6093483c808909964e0c69992f5007a1bc4adc4cc3a702330c7e99410ac3b5c349948ca31b6e04dc1fb96f3049a41e4b0e84cb017e331c7418cc3198a3234a278db52546520c37786f10e99520ea418f370e253e462658f91099652dc04487db1a3213e428295fb07ee56dc3558697265656dc34b86ab2a0a1f6ca5b970d2c3a132c0448d1907ee5bcc1268d3902fa05d4b728db723820fdc04484cb19223f24ae98d32a383315c8e082931efe3234a6c4d398fb652dc99495b70d2e1aac26580891a3213e428295fb2e1a0fdcb79824d1a724bc469d923b19ce010477492532e3a0a4c0ce8e83220a03c2995c47d00820be269cd4b72e1a58742658d39200a4cac69755b78fb6058cadb94b707ee0934a48961d099611f43bd944f29c640e414a829306e641149c092bd18ad541683c94910d421cfc6b255b78fb652dc9948137292241e495195b70e1d5636ac69504a0f341e43ed8e232e0f1f74b8390bb0d521a9c77f97092e0e599c9ca972718c65234a0194b727865c349c09049054e574c6e095e72776370c756950f1a6608cc11b84f9027a582cb854effa91a5c2463197072cce5c9c69d8eff0d4e1aa497885e7296e4a7ca488d3b1ab64a94a018667278643ec8ad856f2be2313c04581312c2657948e3910f28593bfeb83877b0bce1db2b84d7070ef61aacb845707acce4e54b938c6328065c1c2f685ef1dfe379ca46961d239e52da6f3cde72c2645746695707a91a5c1c84587dcae0f599c9ca97272806379cb8394b7026a470cada86a90ed956d69ca94b704b256d4ab58d3d2c825b2c63157079b6a584cb8395e30d2e4994029944b1a5d578ea469727272a599c6f395e3292235946f394b721ce54cc6e98d2f28aa3dfa669d4032e4e36d4b339264a2bb015c029805522ba34baaf1c28f2bc6334ab83d5d31a65471ea4894b707de1c9c38956138826584c8e3566789261f729cad61d280652dc69c807d272a0fbc16382592dde599c24d97070edd599eb3394b7272a523403e80c104b231546268c531e365c9c63194b707de0104078809f058e500c33380f3225e101499885b30e12015c7b88f30accf179cb33939518c6523483c85e70d4e)) (q (ReplayFast.packedGroup 4 0x489497787791c164ef4b5b92ff1d060504a3c4e0ba96e09b4705824d1cea34cca0a933d2efa559c09b8ea52782036483f874ca5df52dc99487db292205ec13684130e7e09348cb8467244a116c247924724d25024bab92ef202e584c73a8095259d5246a5b949124224ca43ed8e0b1c8e284c9238a271fd229446b4928529f23fc413689df24d209348868ba325ae47240b184ed12ba46e47d68e7926e6426c5b296c524c23fdcb82925d15be4a0c5798b411ffe2524790911325865e6497095152926507ca8995c71f9e404caaa5361a96e49a499487db018e1c32923d3290fb6491c9b094b725be093470581fd27814d86a5b93290fb649a49b09755018e491c386826d1eea382c126919709fa355c06193d3028205ec24796c71de20a7c1cf839d2bed3bc6778972d25be51340fd93c09aaf355c8e55247a96e49a499493612eaa1f6c0639261017e030c1268357248e09b48cb817b1de25eb424784fd2e5a42f4a5b826d049a382c642962d026650aca285247a96e0d5c934932926c25d543ed80c724c252dc3ed824d04da465c0bd8ef1091e13f4b9690bd248e490a6abd4b702f609b41268e0b190a02247528d5726b6426496683b3042607e4b1993d0aeab52dc99493610fb609348ba5269a65249a490894912eaa4bc469d9017a96e) (ReplayFast.packedGroup 2 0xa5b9269265252443ed9409049a45d4136919709fa14240bd92470112123cb96975726c235943888357263a0fe498a838b03be419c0a082931d055d5ea5b932929221cfc20987db049a45d424791970a1213f4136817b2e5a491cbab846308ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008640800000000004000840000000000001000a0a00000a4a00000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008640800000000004000840000000000001000a0a00000a4a00000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008640800000000004000840000000000001000a0a00000a4a00000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 47, 50, 53, 55, 77, 79, 85, 87, 100, 154, 159, 174, 219, 226, 229, 230, 235, 250] 0x40008640800000000004000840000000000001000a0a00000a4a00000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 23 ≠ false
    have hv : Q7.OrbitH7.ext p d 23 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j17.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j18.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
