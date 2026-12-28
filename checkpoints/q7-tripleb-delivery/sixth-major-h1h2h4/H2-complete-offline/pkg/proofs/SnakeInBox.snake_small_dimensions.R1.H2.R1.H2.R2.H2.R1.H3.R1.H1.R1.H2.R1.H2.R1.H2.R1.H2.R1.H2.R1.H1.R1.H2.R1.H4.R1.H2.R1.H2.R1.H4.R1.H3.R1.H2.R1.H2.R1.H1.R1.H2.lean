import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d236464889)) (.fork (leaf 0xe61ac31823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023c470881)) (.fork (leaf 0x1ae2644b893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce39471863)) (.fork (leaf 0xf61cc29833) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xbf57723a)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf61bc3686b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xa611421803) (leaf 0xda1ac32863)) (.fork (leaf 0x1822844e821) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x20220438841) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdcdb2362)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce1bc33827) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xba1540e815)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xce595242)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe21bc3384f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x10c147) (leaf 0x1be36c6b8d3)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2444788b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e234466891)) (.fork (leaf 0xee1a433863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22644a889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1d439865) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc6d8623e)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646a859)) (.fork (leaf 0xe21b43582d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de39c578a7)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e634c59873)) (.fork (leaf 0x19623c45883) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a433829) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd5da4346)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3746689d)) (.fork (leaf 0xf61dc3a873) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb6565234)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1a625449883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12b826)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ca19422825) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x72064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea39471865)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc357f23c)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61ac3182b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15224444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe05b924c)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3646a895)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x14227c1081f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e43b875) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd259d338)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x108a0f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb255d2b8)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16224447889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12a824)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x15222414809)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf21d432835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xca58d240)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be36c6985b)) (.fork (leaf 0x1da1b43584d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ba354668c5)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15a2744888d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe5dc4250)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1be3646b897)) (.fork (leaf 0xe21a432829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10ca17) (leaf 0xba15426845)) (.fork (leaf 0x1c22844f891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239454869)) (.fork (leaf 0x1021f43d875) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd9dac248)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xba56d236)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14a864))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12c8a8)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xca18c22825) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x87)) (.fork (leaf 0x16e27c4b893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc157b2f4)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61b43582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023e440879)) (.fork (leaf 0x16629451883) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x2023c4748b1)) (.fork (leaf 0x14624c41803) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdf5b724c)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105603262))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee1cc33837) (leaf 0x140850))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x122894)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x138840))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc738e3)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x15069928c))) (.fork (.fork (leaf 0x10815d) (leaf 0xe9dcc252)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1a433847) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x14620c11803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xea1cc32835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc8589310)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1da1b435865) (leaf 0x13683c))) (.fork (.fork (leaf 0x102145) (leaf 0x17a2ec5a8b3)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2444688b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe45c124e)) (leaf 0x17a2ec4e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21e434867) (leaf 0x133836))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822844f89d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1cc31853) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb8569236)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13a2644a893) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf15db256)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19a3144684d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2102202402803004)) (.fork (leaf 0x1722644b889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc4d82302)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c64859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1922a444809) (leaf 0x144858))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12781e)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea35462895)) (.fork (leaf 0xd219c32849) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e434859) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd45a1246)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021c436851) (leaf 0x1398c2))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb4561234)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a22c448889) (leaf 0x148860))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xeddd4254)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 17 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1dc33863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xda1341680d)) (.fork (leaf 0x1ba2f44e895) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1d239c638a7)) (.fork (leaf 0xea1942a835) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x121812)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1b42682d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1ba36c668cb)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2744680d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be35c63897)) (.fork (leaf 0x1d21e434865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xea1cc2a853)) (.fork (leaf 0x1422744c821) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021fc3b86f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdbdb035e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61dc39833) (leaf 0x13b846))) (.fork (.fork (leaf 0xde14427847) (leaf 0xbd5732e4)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf55e3258)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b6334658c3)) (.fork (leaf 0xd219431825) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x85)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec39833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc05792f0)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf61b435863) (leaf 0x110619268))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xf61cc35863)) (.fork (leaf 0x14e29451883) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14622c41803) (leaf 0x143856))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12681c)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c23827) (leaf 0x131832))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xea1541a815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x13866927e))) (.fork (.fork (leaf 0x103153) (leaf 0xcf597242)) (leaf 0x1722d459895)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde1ac3384f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d239c728e3)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1298a2)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 16 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1a233448851)) (.fork (leaf 0xd219c31827) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11620c05803)) (.fork (leaf 0x1b22844c889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea39452865)) (.fork (leaf 0xfa1d439835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc758730c)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23646a859)) (.fork (leaf 0xda1ac3284d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x17e2ec578ab)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe35bf37c)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a433849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4e899) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x124818)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61d439853) (leaf 0x13a844))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x11b806)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1a625c49883) (leaf 0x149862))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf05d9256)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x7506a)) (.fork (leaf 0x13225c4a889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc3d802fe)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c23646b899)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13583a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15226444809) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b23544a855)) (.fork (leaf 0xe21a433865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x15a29416825)) (.fork (leaf 0x1be27c4b81f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e43a869) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x123816)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021c437851) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb355f2bc)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16224446889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xecdd2254)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b635469853)) (.fork (leaf 0x1ce1a433827) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1d432835) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb615429813) (leaf 0xcb58f240)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1b43282d) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3946a8c5)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19a2b44888d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe65c5388)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21a432849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xea1942a845)) (.fork (leaf 0x1822844e899) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdb5af24a)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2023846f8a1)) (.fork (leaf 0x1e61dc39863) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbc5712e0)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16a2744c895) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf45e1258)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1181cb)) (.fork (leaf 0x1ca1a432845) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x5b036)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d2394718c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11e88c)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde1ac3182b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c62cc51883) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x18628c41803) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xba16c0e81b)) (.fork (leaf 0x1be2844f897) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc33837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd159b244)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb155b2b4)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x12223c46889) (leaf 0x14785e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xeadce252)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 16 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x12222408809)) (.fork (leaf 0x17a2844e88d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1cc2a835) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x120890)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1b43582d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17e2ec5b8b3)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19a2744688b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x128820)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d21a433829) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c4e821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23a472869)) (.fork (leaf 0x102a03) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61d439853) (leaf 0x125643484))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb956b236)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1aa2644a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf25dd256)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2402803004003004)) (.fork (leaf 0x1422644a889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3a472865)) (.fork (leaf 0xf21d439855) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11f88e)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23646b859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11462126a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e638c69873)) (.fork (leaf 0x15623445883) (leaf 0x147e88288))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d21a433865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021e42c839) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd55a3246)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c428831) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb5563234)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x12e25449883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xee5d53a8)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce19c31847) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2744681d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ea1d432835) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcd593242)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21bc35867) (leaf 0x1378be))) (.fork (.fork (leaf 0x104147) (leaf 0x1ba36c6a8d3)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe75c738c)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d21a432829) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x20238440861)) (.fork (leaf 0x1c22844e891) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1da3946686d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdc5b1360)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61cc31833) (leaf 0x128649276))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x11d80a)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2744a815) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12d82a)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd219431845) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x5)) (.fork (leaf 0x16e27c4c897) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbfd782ee)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xde1b43582b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc611421803) (leaf 0xde1ac33863)) (.fork (leaf 0x1c22844e821) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1e23bc738af)) (.fork (leaf 0x12622c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdd5b324a)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ce38c53867)) (.fork (leaf 0xf21dc33837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x101153) (leaf 0xced96242)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1bc35867) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e27c4888f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x129822)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e234466851)) (.fork (leaf 0xd219c31847) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722844c889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da39462865)) (.fork (leaf 0xfa1d439855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc758723e)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b435865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x17a2ec568ab)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1962ac45883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe35bf24e)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21c434867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23a473869)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xd65a5348)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xb6d66234)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16625c49883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12b8a6)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da3346584d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x73066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ca38c62865)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc357f2fc)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19224444809) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe05b9370)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea3646a855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7a0d416825)) (.fork (leaf 0x17e27c4b81f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43b869) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xd2d9e33a)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021c437869) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb2d5e2ba)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14224446889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12a8a4)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1a433847) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x19222424809)) (.fork (leaf 0x17a2844e81d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21d42a835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xcad8e240)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6585b)) (.fork (leaf 0xe21b43282d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da394668c5)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2744888d) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe65c5250)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b235c63897)) (.fork (leaf 0x1d21c434865) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xda19426845)) (.fork (leaf 0x1c22844f821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021f42e83d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12589a)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2023846f8d9)) (.fork (leaf 0xee1cc31853) (leaf 0x126645274))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbbd702de)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1aa25449815) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf3de0258)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x10f1cb)) (.fork (leaf 0x1ca1d434865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61cc29833) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11e80c)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61bc35863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023f44087d)) (.fork (leaf 0x15629c51883) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023c4688b1)) (.fork (leaf 0x18624c41803) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdf5b736c)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2844f897) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd0d9a244)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde1ac2782f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb0d5a2b2)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x11018f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xea5cd252)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 16 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1a433827) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x18620c21803)) (.fork (leaf 0x17a2844e895) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ea1d439865) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe214426849) (leaf 0x120810)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xfa1b43584d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2744688b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe45c1380)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a433849) (leaf 0x1338b6))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c22844f89d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a472869)) (.fork (leaf 0xf61cc3585b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd85a9248)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1e61d439863) (leaf 0x125643274))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb8d6a236)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2644a893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf1ddc256)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3344684d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22644b889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xf21d439865) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11f80e)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23646b899)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc59873)) (.fork (leaf 0x11e23445883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x12789e)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea35462855)) (.fork (leaf 0xd219c32829) (leaf 0x10960b414))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e434839) (leaf 0x13be70280))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd4da2246)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021c434851) (leaf 0x12163b272))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb4d62234)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x340580a012223846010) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xee5d5254)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b635c698c3)) (.fork (leaf 0xce18c23827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2744a81d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de39c71867)) (.fork (leaf 0x1ea1d432855) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x121892)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1da1b42682d) (leaf 0x13783e))) (.fork (.fork (leaf 0x101147) (leaf 0x1b235c6a8d3)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19a2744680d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe75c7250)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1d21a432849) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822844e891) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1da394668ad)) (.fork (leaf 0x1021fc3783f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdc5b124a)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e639c728e3)) (.fork (leaf 0xf61cc31853) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbdd742e6)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xf5de4258)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b63346588b)) (.fork (leaf 0xea19431845) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e639471863)) (.fork (leaf 0x1e61cc31853) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc0d7a2f2)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xda1ac3182b) (leaf 0x110619430))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023c440871)) (.fork (leaf 0x15629451883) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1de39c5786f)) (.fork (leaf 0x18622c41803) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdedb624c)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e635c69853)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1318b2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb215429845) (leaf 0x122814)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1c23746d89d)) (.fork (leaf 0xde1ac3382f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc728e3)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xe95cb252)) (leaf 0x2023045f8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ce1a433863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12620c09803)) (.fork (leaf 0x1b22e44c889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xea1cc32855) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc7d8830e)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b23544c859)) (.fork (leaf 0xda1ac3282d) (leaf 0x115623444))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1722dc5a8b3)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13a2444688b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe3dc037e)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a433829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x720dc1a833)) (.fork (leaf 0x14227c4e891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x124898)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb7d68236)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1498e2))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf0dda256)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a23344684d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x79072)) (.fork (leaf 0x1422644b889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c23646b859)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ba3544e895)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19226444809) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe0dba372)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21a433865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xea1941a825)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e43a859) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x123896)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021c437831) (leaf 0x139842))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11a804)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16228448889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xed5d3254)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 17 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340880d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x13a2340e80d)) (.fork (leaf 0x13a2544681d) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1d42a835) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcbd9031e)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xda1942682d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ee39c6b8c7)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe6dc6250)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be35c69897)) (.fork (leaf 0xf21a432829) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xde19c27847)) (.fork (leaf 0x1c22844e899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdbdb024a)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023846c8a1)) (.fork (leaf 0x1e61dc39853) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xbcd722e2)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2744c895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xf4de2258)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 38, 70] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a23346584d)) (.fork (leaf 0x1ca1d432845) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x6a054)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da39471865)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc2d7e23c)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61bc3582b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee3d479873)) (.fork (leaf 0x13224444809) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdfdb836e)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1b235462895)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x106605262))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4781f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd1d9c244)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde19c2782f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb1d5c2b6)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14224447889) (leaf 0x1478de))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xeb5cf252)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1a433847) (leaf 0x130830))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ea1d439835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc9d8c240)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c698cb)) (.fork (leaf 0xda1ac2682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc5b8b3)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x14585a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1288a0)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21a432849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x20230440841)) (.fork (leaf 0x1822844f891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239464869)) (.fork (leaf 0x104a07) (leaf 0x142854))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61dc39853) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb9d6c236)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1aa2744a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12c828)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233464851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x640a813024043084)) (.fork (leaf 0x1722644a889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239462865)) (.fork (leaf 0xf21d439835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc658523e)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21b43584d) (leaf 0x114621440))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da394568a5)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e638c59873)) (.fork (leaf 0x19623445883) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21a433849) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xda1ac1682b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a473869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x141852))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd5da4246)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb5d64234)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16625449883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x10218428821) (leaf 0xeedd63aa)) (leaf 0x19a31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce19c31827) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce38c638a7)) (.fork (leaf 0xf21dc39867) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcdd94242)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21bc3584f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x107147) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x11718d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe7dc8250)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xde1b435863) (leaf 0x134838))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd219c32863)) (.fork (leaf 0x14227448821) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da3945686d)) (.fork (leaf 0x2022043c841) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdcdb224a)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11d88a)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023f470881)) (.fork (leaf 0x13e2644b893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12d8aa)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e841f743fd8a5214521fdc7b70f190fe6506873b13b21d9a1fbc84904f50fd61848a7706090fce39d8a16813f027c3098a0c87e3144450b43ef91a619021f6c415083a029422c827e87d721f4127888287d328344ed876687cf1fbc43e43e5910a2adc44143e393ae20ac43e43df9212242c13d43dd91c6239c51143db8a9627ac50643c7911a0f1a1e7c8cb118a288a1e6c33b067a09e21e4c26310ca0f1e448828087871aa4485868e87831c2c5508704874f0414083827e873b28341138a5b0445098e430826310c90e5e19a833104f10e5619c833704f10e2e1e983d90713209c45e4387861e0c5413f43859d1a3a72166c2cd19c50e061668ce086f30b3466f4377859a33721bac2cd19b50ae615c8bfa86e70ae45fc437185722fda1b7c2b917e90dae15c8bf285830b045f6436985822faa1b0c2c117d10d6e1608be686930b045f242c5858a2f3a1a2c2c517990d0e1628bca86830b145e4433f858a2f1a186c00b177d0b3e1678b6e85f70b3c5b642f7859e2daa173c2cf16d105760ae8b4e85930b2459f42e385922cf2165c2cb16610afe1658b2e85772c8415d82bf16250b8615d8b0e85bb28242e442db8d461c2216ac2850be220cc2f342d381f6282a168ccf90fe233ea166ccd70002336201bca0b01ee00dc07e404f85d6013c17942c7968e2d242fe42c597860a1c5e242c197c22f8c0aac6af0d6228340aa8a12857b2f4452a8bd285732fbc1468bf0855f2ebc5d68a4f1709002e5b9800b05860b3c5d482af16be2dbc5bf800b059e05745d482af17562e445c98b8516f62db41688b5c855f2e6c5cc8b5514922d5a005c2d305aa0b3c5b882c316c60b345a982c9168a0b1c15c82bd05820b14157800b1d363a6456a400b80162b8a157c2af15e10b161628afa85830b0458442bd857a2c6215cc2b916510b1e1638b3685ab2dcc5c142d3859e0b0c0ae8b95172e2e145b98b7f16de2d84168cb4f168e290c5a442bb85762bf41418afe85770aec58042cf96ca0a245b342c382ba0b345a8415d859e0b4416182bf05762c8c5928b1d16222c4c5868b0102ba2bfa168c2cb16650b3e1648b40859b0b3416582c716690b361648b4285972cac0018b2c85932ce41428b3a858f0ae41618b2685730af415c8b16857b0b0415e8b0685830b141608af8858b0b141638e991d2e2b4a163c00b15c10b161578aee85870ae415f8b1485730af415c8b04857b0b0415e8af685830b041618e971d2a2b42161c00b15bd0b061578aec857f0ae415d8b0285730af415c8af4857b0af415f8e951d262b3a15fc00b15b90af61578aea85770ae457982bb057a3a447478aca857b002c56c42bb855e2b9a15cc2b905763a4c7488acc8577002c56d42b995d20abe5038ae48017280c56b400980122a3400542ab80122a2c00542a980122a2400542a780122a1c00542a3801229f40054007801229bc0054005800a28cc003428d800a28c40034289800a28bc0034003800a28b40034001800228ac0014287800228a400142858002289c00142838002289400142819412281450f427f940e280c50e427b940a282450d42799406281c50c4277801628040044275801627fc004427393f6002a138c989001509b6479800a84d3200400342658ffa001a131c7fb000d094e3fc8006849f1fdc00342458fe6001a10fc7d70005086e3e98002842f1f3c00142158f92002a108c7c70015083e362800684131b0c00342078d82001a100c6b9000d07fe35a800683db1a3400141eb8d12000a0f4c6870005077e312800683a7188400341cd8c3a001a0e3c61b000d070e30c80068383185c00341bf8c2a001a0ddc5e5000506de2f180028367177c00141b18bba000a0d7c5d9000d06a62eb8006834f175400341938ba6001a0bcc5d1000d05a62e7800682cf173400341658b46000a0b1c5a1000505862cf800282bf1674001415d8b36000a0adc0070b3200120acc0070b2e00120abc0070b2a00120a7c0070b2600120a5c0070b2200120a4c0070b1e00120a3c0030b1a0002095c0030b120002094c0030b0a0002093c0030b060002092c0090b02002a08fc0090afe002a08dc57b0011044e2bc8008821b15dc00441038aba002207ac55b001103ce2aa800881e3135400440ed89a60022074c3db0011039616a800481c30b4c00240df85a2001206dc2cf0009035e166800481a70b2c00240cf85920012065c2c70009031e1628004818b0b0c00240b385020002058c27b001102be13b8008815b09cc00440ab82d20012054c1670009029e0b28004814b058c00240a382c20012050c15f000902660ae8004812b056c002408d82b20012043c1570009020e095800080f7049c0004079824a000203bc0b3000901d6057800480e702b4002407181560012037c0a9000901b6052800480d7028c002406781420012032c07b0001018e03a800080c301c4000405f80de000202ec06d0001016e035800080b3019c002405780ca001202ac0630009013e03080048093017c002404780ba0012021c05b0009010602c8004806f015c002402580aa0012011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x284a2bac94d14250aae15585748c530a2431446a580020a2a34fc2a311f104b6143812c87c30a8c1f0469b851a1b1a34cc28500f91a5e141802685af001416b445188a2284a227c44f142511362268a1282d70a340b54069800601a2348c49514291a3e24c8a14892f125c50a427d850e1a3a110c2211419088e1118a0c800f001c13e4225844a283224dc49b14291a3615589f68d1700244fe46899346285a343c9ab142d1a164d38a168cc3269450b40f981f2282a07bc0f71415143e2878a168cbb1974505465b850a179a32cc6611415119632c8a0a88bf196c5054343801215f217bc45f08ca2882165c34305ee2edc1578bad175e2ee43368b9b173e2e245b982ca85ef0bdc34282f716e60b2c5c58b7505ce176c16382e3057e178c1708b0b146e2c32342cb8517122dcc16546838f162a943c744ff8f4213fa340ca1713b21cec2d146738186030413c46718f3a17ec322466f916e2ae445e466b985e1c546184669894a285207ec0fd14150b6e38682da8cbf126450a45e38bc62c7a279c4f31cc1195e2798e5e85ef0bdc5d242c7858e2d2a2edc5db16b115ee116822b04fe0a742bd82f28ca307d452b81f88c9f1fa4434464d827e02ac0fb464b9a920c5c6a5463998fe1de464046379b32224c6cd46358cae03e2318c09d0c5f23a4505462d91a613d445c880704f5189e45c821710c1189617580d305d9188e39181d105021886002827e8c3f32f43dd8cba8c3b32346478c7f190231cc5368c6a8c371d9c50646198f6e1e2230bc2f3146a0bba30ac1510f662832309c3d30b3118461e788bc8c070a8429c84148be7223c4458a228bd30a7422c84188bcb0a8429384148b4b269c415449d941a08a4112444b899605bc24e44498c1e1962193c449142d0c363568700858b129420a42c38896284a160c2830b490af6419882f04f50ae66a483271a95057645d8abd116d002e15e85e505720b041648bdf058a002c5b9815d16f60c341578b8c80170c3415782c317222e9c0058bc08bcb05d460442bd983630642f282bd181517961648bdb06d20dcc1a2c175180d0b261a285e505ee2e9c16482c3172517965de82f717462e645cd8bbb175e29445d642f785922e3c5b982cb85762dda164c2bb02ba2df215dc2f70bca17a416482cb0bc60aea2f4c2c7169917962ed8b5a8bc7178c5058b1d0b8e2c6a2f1cb1b00a62c722f0ccc9000e332a2efcd07000a3422295cdcf11d6373225dce31097638ca279c4f31cba14ac72d44f389e6285a17dce7d055639fa167ce8500123a1a161c15d17020b3c2ed82c316bd057617d85df058e05722efc5db16b905d65fe8bff02ea2852168ccfb19f20b4415b8a12843b087450645dd941a1ab43d9876e8bb72d5404f8b568bb32eb45d7867f0cf20a021fcca0d0d5a1ecc1fc45d78b5619022eac28904fd174e50b88310b21174635187068b9f000414a828a8b9b38542398e168b9320e42f785e68b7f217c55f886683ff1c040ff87048b7b07440cc45a3942e268c55f89a8844f089c50645a180ce01b40f9459f80ee01cc0f9459d942a131424d459b8f6e19622ccc38704fe165e02283f48ab7282c32d855b0b2b199c140457b845208ac117827f065215ec510459383aa075c13c458f85e6013c20e841501c2163a2c8c9b711f626aa2c7c0a504fd163651082670452088a2c5ca15095e05c424a4589876a233c3234587948a07da2c2c16f027606d40d04583845604ec0fc45818072038a2bfc3a704fe00cc071457b893e0cac179457983ae01f22bbc0bb141515ce25384148ae3116422d827e8adf0c1c1858a3b11e2282a2b6c81f104a0a022afc7e9119220c44db88608abb219455a88668ab7282c32d81c10cb115661c382ec8aaf087411180950aab08b413f45538cf619f4511455192b225544a98957050219d433b8a228a9738544ad8e168a8b228c45088a70502150e38e8a228a7f07cc51f81f6895312a450a453b827a100a299c45b027a1062297c4951429144e22d813d0835142e146845b027a07240b5423f98fe08fc64045098bde1902283c08d04fd0fde42583f689ff1b343a0878a89fb1e8436487bb0f1913ee39c873709f3201413d44f5909213d227bc6a904f513d640288b889d31e8427444f39cb639744df44eb9426131424c44e98d921edc3c644df92ba258451144b191da12c226ecc351895136e63f823119011366326864689af1fbc26ac8871536220207fc0ff1415134e364879289a32854262849283d706cc0f5827a899f14c40fb44c18d261a3a258c7c313f910be0df842e8927124c50a44919c8a0a9c723448d8d460a02200c1c70801122e70a8e1712ca259c14041018202282a243c2810fc621a207dca0b148e03ea04fc09f0c22282a242cd6d1b0111fe6ec82a31bb511a6733846888df29e428a446b8ee2283221dc62b087610e2154c2a91ce111a61548e6e88c725544a98a228893145c534850c887f252c509443d8cba10ee549865e887318ac32e44379426251c564894a8843108450644318e5e1a3a209c9e5082510be4eb83e507d6074c14044279c2a117470b42a99cd60aa473644258e861d0413d442387be268a210c9d908271ab43b34409908a210c13d44078fe2284a202c1df0501100e20c8a7508350ff650b81d907f910061348280846f31fc11b8c8087ff) (ReplayFast.packedGroup 6 0x216e62e8c728fa71f4c50a48598bf221aa2d4c5af04f5083e2d482c08403083c10086be90af196454d845e890f0f241e385f9090d214650a84a70a5d213e50586650c0a1972426c52d0a1d112e253844a908f1fa44e588609087182c32d47ab8bf61eac3204837941a1ab430789e50c351e563d08794904b0554353481f8bf21f6240dc0bd017e09e2408c4af00720baa406c22114b2088a401c27b0fee0b023cac6c90f29048e3a186cd0fd61092090c12302422882400c6d70f111ffe3c48aa30f1d1ff625781410ffa05cc0cd47fd895e050414a87f303351fee2d682c08ff3096c3c747f78daa1b4c13d47f58dae1a423f9c17104f116c625885ff0b621922366c6cf0d9a09ea3f5c5af05811f961768a7305e11f7e2f889cb0fb1130636684c08fb31fa43d847d791fa23fc13d47d5894a1f4a2ffc95712b20a022f3c5ff0bcd1f4e3488a6109351f460a084b70c051f3e14986a482db00ac05f816d0d2d1f360f281e304f11f2e01787c88373068c0dac1b5037209fa3e4c2a1096e0baa3e3c257026a066a24ac49509491f16481890504f51f0e10d821f0d4d1ef66b78d7885330a5c14c87b1919221823c8c6c90f361e423d6c6d50f111e7e12681ee8f0712942ce4735894a1a3a37fcdf51c0d0dde6f48dc506ed1bee6cf8db08df335d46c746f59aea3622379cd4f1ac90b461688d388de3349469c45e19a4a34fa2efc5e10bbd1bbe6428c988ddb321464f45cb8b9631ba370cc5918dd1b7662c8c7486d70dac625417582ea309a34acc0f184d187e0ba8c2086eb303c610435b85c61bfc6c542e385c61bec6bb42e385c61be46b342e385c61bd46a842e385a2187c69d42d185a20b8c1ad837519d90b461688d2685c71a5417186f319611a5631186f11935188e31186ef190d188e2e586ed18e1172e2e586e118b5172e1b586dd189916365348525141a147c2c6436b86920dac61b434982ea0d246114175867e05d460840278506012c01344f38e36072431144bb8daa1edc3c444318da623fc14386a90d2a10c21c2c9f10b950aee15d8734858f0aec5cf82c709762ed219fc2bb067e0e145d04491892213ca381c70309e51cae248872a8f031c0c395477f9c26388a3b8ce111c451dbe7098e208edb3844710476b9bde38023b4cdef1bfd1d9e6de83808ecb365c6d6475f9b2a36b23aecd971b551d6e6ca8daa8eb335b46c147579a8a356a3aacd471ab91d4e1b88d30859b32941664751994e0b323a7cc7d19211d3663d8c908e9731f4649474798a63192005c00b18851d160058c408e6b2e7c19f42bb8e6a0aec5bc473596ea2e2a167ce75059d0dce73982ce86d339d473c43459ce639e2164c2c918550b861648c2880170b240058c2c85970b8460942c98e6a0d141b9836905960b245ee473585c2305a396c2e118290b3e73b82ce855339a415444f39cb213ca395ce5709e5195e72a86568e4f394c32b44919c5e1242381ce2d0921178e71585e28bb738a42f1452b9c4e176a1c0cdcb07010de66e4837888ff371c23f852b1ba511fe23f8dde8dff35cc37dcd630df3353437acd370c3f0b44691437199ea0dc21b7ccf306dd0d8667783608bbf33ac1ad42d186ea187c2ef8ce905a233f22efc5df1a15187e68a8d16859b32e41664341996e0d02173ccb305cd178665782e286eb1bcc1ba85e1195a187c65f45e18bc23332379cc970de3320c377cc6d0ddb315c370cc490dbb30cc1b5cc1f069305d4606433f97660b1a0bac4bb02ea0dac1a48bd517620cfa0bac175180112ee5ce838596ea2e1a15fcb0d057d0bee58582be859f0e1416782fb1d050b3e1678e8a870b0e1425d82fb1d0112ee1678e888923124472184bb1c7112462488e4c8bc7178c72084bb1c6d178e2488e4a8bb7176c71f84bb1c69176e2488e4887030e042958dd6870311fc6f1437986f214ac6ea437988fe37821bbc3770a5637421bbc47f1bb90dc61b8837705a234121bbc5df1a250dc668a8d1e86df0dbc1b882d11a050dc62ef8d1086df345468e436186c20dbc1688d0086df177c68743619a2a346a1adc35b06c20b4467f43618bbe34321adcd151a310b36166835b0c3e331a1adc5e119a90d061c083410c3e33121a0c5e119a50b9e1bc82e70c3e330a173c5e119a10b8e1bb82e30c3e3302171c5e1199d0b86170837105962f641b042e182ea3012163c2c706de0d6c1a08bd6858f05d460142bf85ce176c16382e3057e0b842f146c79c76133471e45ed9b86370446743d991e20f645054543911e222c2a183c68a8b22942a245a58a5214f42d245578aae28322bcc285013a15e22f3c2850bda179a2e8c70d0ba101f6142808500f91b163db87888b930a1405b809d00f916f614285c88b0f08ac09d85870b05164601a85bc89830a1c2604553850a15e229dc45b0a7515462c88a168963254c4aa85530aa10a2e0008295051510ee21d8a0a80130024258457d850a179a21cc43914150f0e14383c285ab1cc416a43d1899200241e885690af919263218a970c911b0e06980e1083114560ce8a53033d144650b851514f6144207dc0fb01fd02d614480b48d83145450b450d8a1a285a28bc517142d111e2238a128d7f1dbc50646bd8ed6283235dc76914191ae600087d88d6f0a9c4c646b5928e284a359c94f14251ac64a48a128d5f001440146a7928a))) (q (ReplayFast.packedGroup 6 0x157251ac9b7106228d4466435788ba113c247848102720d5a098ca130ad620c42788131098a111c06588cd117a0f642cc862e946b224c434442b815a28d42154a37941a13c4282822b09fa089251ac7e1145f26dc4188a2e94671cec4ec89ac945f224c3a949c7825a27d430a89c6945300e40cd442b8ad620c42738a2f0856087c46688b8885702b441884e71466086c2528139058a106c06b8a2901320554041827f0e6a000c266842b087e284c353896512ce263c14088a70ea528ce2b58831119a22e2517c1390d7128a6282817102591ae615282c486bb04e40f84357825a10ac20d40df80060a02056ca29091e12bc06f85610ace139c2788505015a28a424784af01be15ac2738505006a0a1c1ae83570e861a0a1abc83d0c5a0c541ab40ad815a0d7434143838542163a1bec7ef0d7102b6399873b145e283413f838306fa12fc51080ad045201e40f9435d8f420d72514c4af145128c65068225148e0882517c131025a02540f94a2d826a28ae12b81f0945305c43474a2791a622e21aec13504b604b41ae81f0944b0efc4084a1d827210521abc2ed06ae0bba50dc7330f361a0a1aec08300f201240d0808d06b9097e12f81f0815b1ccc39d8a0d093a08a405681f4938f271c3ff49b98d920fea1f4c305008a282a1aec07904fe035c072841700f205544dc8733107a283c4d688fb142618540a883e9141a18343d687c481bf12bc06f43598ade19ba06fc56b09ce141406f828706b20d742fe8171026a10540968a1d1436055441e862d0cde196c43c8a2509310ffe2db83fe944b133426286a6943f1ecc3d64a1d82e2283a50dc12d02aa0a1c4cc890311f6284c30a89f50c36283430687ad04f5283e4ed89d7141d286647d8a1193ae26b2504c25b14111e463d98790941f284c4fa8a0c941304d402443598e86268431640df89ce13c4282835906ba0bcc02780df04fe281e50287330e762834098822b028a07dc09686d7110a096c3c64a0582e204bc09680950d061e743d481f6940704f422d841e80d70b4c03580f69403282c07e80fb013601142b841d1985e30c40e481d104fd27fe36382c9187e30f44b486948b2b19942ca40a1833602840ce40a383e2028c0fa49fd85360bca4fdc109021628824fcc4a50c0524be03a806f03dd108e50b89d90845245650b852d0d82145c0ee8394910b1eec3d98224871b233c1ec838d11811d9e70e85db0e4d1d4e497886285f70bec48a472d85f62212381c2fb0e0517b62f6876686ef37942f683768a570bec295447f8bda11fa363c6c70e59177e44b85de86c3225c1b0436f912e0dba170c8970ea50b2e36382e0857f1b1c1654175857e1b1c0ba42c98d8e0b22171c2bf112e1b1c1718d8885a30afc363889705a1172e36382bf0b950d6e15f88970d8e0d6a30fc2bf0d8e187a311c2bf0d8e188c64c436b8d8e0afc1b543498d8e0afc1a4433f8d8e0afc19f42af8d8e0afc157474780161d1a3c0c2fb0f01124617d84908e570bec39545e385f6178a2edc2fb0bb51dae6f2876a8ed337943b443798bda0de21c0c5ed1b7e0e024fbcde51bd523866f28dec8a9b238434643d58a9a130c1ea826f0ad20d0a4fac151025901260cd80490341054e5098153044927ce26d8c8c8ab7282c0a785c30ab527c639b87390f66284c35687c304f61fdc0b1830c93df26941f08a2093db218c558886493c3282c05d80fc93bb035c13f4931919a24c24eacc7f049a32024e8ca170e76276c34449c78e7628324dfca0d13b21ab435f49bb975e19b45d649a982861a740fc41c191220704441496d9c2a252c70b496b92d625b41ee49a7919a22e24d2c311062628824d1c22d045616644cac38705620c2a4c6c2a506da17f443040938122024c430498b900e232445c4989942a12bc0b7868e92ff022c11681f8858f14e4163497d8c96355a4bac64b1aa525ce17d8e0f121e1dfc39585db12e30aa4393846912dd1d1635d8aa70c3509c6138854480171b1c3a2800b037a3072005c2e100151b1e5e8814317a50bee3638a14857f0bec01e82be92df39ec16746098c12196a4b4c66b18152586262844692bb00ac253894f8282066a4a5c97112de0a024a3c5c50581094e1298574928b012c49bc02b0d2d24d615289318bf62182497ca9710d115f6304857c925b0a5c495c2b30d49094e12986a69253129c3484927815209fa48dc9d711ed0c7618e827e92331c3414049159c1e1dfc442890f9c3a387c2138e031c110b1e04888d0857731fc3bd8c80855f0aec15782c6920f354c480cd291a7923e670a89711c2d06f661781bd1861150e2a1869f144523de1e384d507ca1fb4302828084131a8c2ba82090e110b0e50982c314ee113a47ac8910c0a220a479cdf71c1123c61a2837282f30c34356817891d730bc3918c3091bb315462e46a1941a1a84384820708d5235e50686a10d7e081c38448d583860a02468c14103e1231e2948518916f31fc3be8c809157050420d48a590d2074c43048a3813602d2450cc2f0e3630c244fc9d70a9e284a43bc45710ed071e44381c710f905e60bc8708913b09f413d489b9b22369a03fc07f0d3122666d38db8912f33941528ce682db131424d404d809a05b215ac2b50d4922560768a209113383470e48858f02176c1548727068a11a41b9487788aa28823bbc7770501) (q (ReplayFast.packedGroup 6 0x29ec3418aad0e6e1ce43c68a0713ba22e44678a150ace268a4b7ca15095e2812406c8151a4108fe622874713fe3144630874f059a0b843ab84850eb617b436386951cc62834635880d18ee30746468375194230ec1a08c4f06de31746968c731a8232246ab8c9d1ad60b9c6be83611b2234a46d38d3d1b72354c1bc8d6911c235e43b58d8d0eda368c3c08db5055211fc4b789f708d237f411f4a098f1a1e2c3dd8aad0445281e51384f9900e13e24eeca15095e2774502c6d70d1d277626584cd098a27c44f28a12938f37cc6fb49a3934a285425789ef05da12fc0c4868e933b01d40f94999919a230a0d1c1a314720682161ca1308b60534161494b83e201c40fb4917941a31a431c876798e6322211fce0d0ecd08de11f82371441228e1d388a28aab08ac2aa490d866614b428c4511942e15240ec85108827104c50648ed907620fc13d48a7866e0a4c4954885805a0baa1f6c4250f110a7e29c829f07d90bde084810b05ee0e9a30ecc8f0c3a31a46394825919220c44c584f504f51ea641e88e90cdd10f621e8a0a8aa3275c2a847a585260bd2365c6cb0b560b0238ac2bb116e0a02203c8d30b6e190a15bc2b7080d1b461778a7105d918561ef8a10839f12942ac41cb8396073c510446d816e02e413c445d88ba11ec509827f12ca037a215c8cf11790b5e4708dfa82a305c4138410389ea22e44038424812b02442af4079826a139c2b5842b0a0a13c403c8095132e268430a899b08da281c081850509e215ac273842b08da02544cd899713421b4439d8a0d0c2a09fc00181510bee1cec50686d104fe000c0a881570da209fc00182a5119a0f1c435410382e20a1c3a1862d070e1cec506812d13ea0554509895b095e0bcc17788cf117a0f64081802504fe0b5c180868e8da30a94062829b01a61d4c46688bd0ade133424784c510da20940964151929617fc50989f502a2123c22746158272129416289f908360a9414e875308ba11f413f88cd04d2284c001886112ce09ce2fb8280812b04e413981710d0604b43ce87a90f4207dc04a84a70836282423d827e84e723343418135136e05c4096846d0f321e9c30a883d04e518560b882870f5a0fdc50789ac84e722f430a82731426238c231446d826a11b2215c56b09ce1414215813508db267c4cc899d13260a1c23682c5054a0a8449888cd131a22e443081f1043e17bc12d827b02ca1e2a236c171120623ec5098287025a27d40aa846d0c2a283413d860d0c351b3604885fd0f61151607b8a4b01f1127638a83c088e71cec223c9db135910de26684c51426275c359442b8856139c2828473050e10ac1fb84e70a0a04d421b81710f42271c2238a13025a055435887ef084a1a0a21bc171086e05c44cb8a05136e129c20d80db04fe012412d8682886f127439d899b086d12760b88a0f135911ce0b88135141e0a1c1fb8473135a0b144db44738e7610da223c99b0d0510de50684af088d10ae282842b132e263c257813502e204b40aa846d0aea1334347442b8a0a10dc282873b133628340b88135095e04b44fa8155085510de0b88135107a10da236c6150f59111e096815513ea284c2ba89870d1d10de50789ac88571a3c266857486af233c45c42a387b223a44d18a0a815b284c3598aa10d6101e609a856b1062233445e80ad0e7628344cd899f00f214140b8812d13ea05540a28a130aea1ac41c389870fe215ba056c079085615ac0568831050e139c2828139119a22e445e8171025a0d5c0968155054610da1abc1550b7a09ec0b281630f161e243d0879d0f521e9c139843703e2281425784cd099617f41ab81a10e0e157438d87250a8910de257868e854713342628879086d04c602280fa81330e1c1774079815a139c28280791326267c09c88310262026424486d10f16286c3d281f10bfa224c432886313da233c48682a50b1d02660988831025a271c5098ac5094a105420d80d7054a02644b3896504fe000c14088a70ea504c60b8812d0262096c3414131826223342578271033600f40654131906207c40fb85fd012a0d5c48688cd10c1032e3ce85fb0c8101e6215856b015a139c28282a3119a14142b580cb00f2020c4e38a1302aa10ac056883109ce22f41ec84470e861cec4cd86cd141a05141c3810302621e843c644478f421a0a151c171026a11b441888cd117a0f6445c8171025a055415187330e76266c2128447141a059412d814502a21e341c3813102050a8e41888cd02e204b4151844704b61a0a236ca13098a12bc347444783e207dc04a8357136e224c2fe886486af129c02489dd08290a8e3ce868284e312bc5144177800609fa098c9970f0a1edc3d78a0b008a09fc06b82c512a6255451789170d1a0f72081ca13060a0c2426687f10d4d032e41885610ace139c2788505026204d4096848913ae2334081856b015a20c445e83d91172141409681770da2123c244842b0e76265c2128a371316058c1c38357060a032c13f8025008a0bbc50582a50f6e26e4476886907821e8c3868270820726b43ff89b7136a1eec3d988850836111c24e810308e60a8c5104447935a1ffc4db89b10f721ebc20d895f14450d5e2b788bc8263139c278850514260d5c50980ad106213c42828a35054a1fa4098812d0912123c223844f019611b413f8003009e252c46788a70bee) (ReplayFast.packedGroup 6 0x221258bc3bf162d2c8e15082c48fe705cc3f94b158b0e2c5258ecb1d094a2852590c6ef0bbd137e1348a130fda02b444388e309bd2c765098b1d0fda02b258fc27f0066073a58ec83d0d0e284c0ac814f0bfe259458e883d04d209943a94b1d8542149c20e4b1b807a190258cc2a105e52c5e01982f4962b155413f808f03f12c4e29382a108392c465b981d113ba0daa587cc5509b631743b34b0d8a5207da585c141160d2c2629488aa84d3093c13480ac960f095c4bf488194261fb4056826909a921fe4408ac110fd0d265b98a0b173226ec1a44b058aaa089a19fcb73067d2b5e62f8c7315ad0996122826501590af646482bd11712c0e4a68d4090bf236c2fd885e9157129c4554b018f7226143454aff8e5e1cc413d4243870e090c4d2433f867e0abc4dd8b9a95fb23244344afb8f421e3257cc4af092d04864fd812108bd2ade2fe809110c510fe21f8ab70ae92bde0b98171079920de50687bf106d2bd63238645142200f412d819a91c30ea44704af38f3a1a0a578c7330d052bbe1738c8919392bb651e8df695d323345744aeb826e1052574c5fb10d50b9e44b82e68bbf225c2ef4341912e0d023a8c8970ea10b3644b82cc85a3225c1684ae791a6230a17dce03142611fc70682fb0efe37dc3968df30a963872291c523055513ee40384fa888f20f42234ae5942a129c347420d841a080c3284ae391b616dc3204ae19a8625f256fca17107a1a2246ec13f08b6106a31ccc8d0c3a18e446e4add8a7207c256dc8cf076a22e44184ad98b8a1fea54ec3db0a921ad2350ca0d0d422a7446b4ad789b6322256aca15095e1fd2569c52505552b1650986a7158a1ad23c8c7290f2110b6701842d1c0906fe44881bf110523c644b8e0314261b746448c9d05ce34a469e8d531ad235e46c68da3147a11fc706877f0dc21bbc2ef86f10de61bd41bb8df91c1223c2550c7bf0d5a1dca478ce1f0bb6124415488f108d2195c2958e191c36152c6f986fe863b385470b896715410ae66a48d4b05720c72555c9b71431134650a816d14be1342385c70b0e12014c26683028787096c320427d87862aac13e4ad18f2e1e8c5114acf919e23244084acd8e1e1c4c1ee4acb800a0a02561c08b01c52afe262845287cb0f1c4f5860707c92af616284a501492ad611581f6956707dc0f9825b0bfa1902052c0a508392ac62128a1884e709cc1e44aaf8e762a324ffc08b13fd27de44689f692c325845094aab942605544b04aa782aa28c2551c22f0452288251dc09b020119ee506822b029a28c2183c30b14760c1a2b6cd490ada352a33ac6750cf6122a44bccab04b632a2164c8970592299461242c9859230f2532cc2f1862299460e4aa19c2a117470b4a9f92b217fc2fb83c8952f06a414049499292124a057c1f1015e07ca4fac1d513e92a560488257152307c4533ca6703dd2a3e26684c50ae90e961d283b707562882546c7b30dae1e22545c4a5052a0baa544c807041d2a1e50b839510992a160b98944950717bc32d4a6d90fa2aec43f407584fe1554047806780ea01dc03380b4948b302c34a8c39187606f460e83748b8f233c43240538b8e014c50542c1807a0b024fbc7e70ea527ae1e382810fda221a470c3b314411d3e0fb8a4503f11d2e3a7874b18fe320463b8c6b14da31a23b5c8c91062230a3b4c643039a19022f6c5ed0ed50e061c0876a86c30e043b442e785ce0d82165c2cb1879225e1648c3e8ed723843b5447f91c237f21b8c47f1b3e36da1b7c36f112e0dc4699498786de34ba4a6c36f1a5911fe23f89f686f336ec1bc4949899a28522a7c9eb0a9e28323f8ca13129a25244c387f10605228e00f88a284130824509492d866224b2530c8db14c11ae63f086b895031edc3c9415393b628344eb889f02a5156e0a5855a928b02e44a24a7f8e6217c432d47358e6a28523eac7d5142929f641f884288bb11f422e47838f06285234ac6c70d2929e646688bc94ef282c04d80fc8e8b1d145064a7593ae1a1a538c9bd0d0929be4ed868494c317ec5304a69936e285a530c7e9139621aa52ec14103dd1e563d9873b0f292966252869094ab36e41bc4a5189720aaa527c5b70b720baa526c2530501292e4d282f294930f4c1d24389919a0e22523c5ed0ed108fe11f8140864b152c509432186420c94510436b86920dac26e81bd1839290e47488bc9483233445e4101941603f451d810080cf019c03681f4947f368c51ec9f71b6a11fa51bc01f002e1e343c587bb155a155c04d8a0c946b1e8437d4a2f940a1e22514c1110cda282a03bc07300ee07d203ac06f00ea07d2508c645151e191a48cc711123118be00f80170aaa02d404d862e940b1ce439b827a93ff007c00e80170aaa228a4eecbaf175a04444dd8a0a933b01bc4ce49a3938a1a3244cc25b0df71e34556878a8db3364444c83788b43109c2458a12864b35241928d4a8643352c1908d4886ef1bec1bb423f94f6210411f88bd119908fe28084e509de29ec2818ac11346233445c808b0bfa01c40fb825b0c82192c0478b73170a01bc5d6833f0b4228243228193101a0a2450a8d8512de13145098e03091622e40fb85a104b62824712859f0db2302c6558c951a6a35bc6b08d9913aa31546d78e51047e277434149a38a0213940f881f300ea08b4506825b0496094412c83d90b3e)))) (q (q (ReplayFast.packedGroup 6 0xbba076cc890dd9013e07684b7076607640898541009e292c1288b0c86530ca42aa4193819619c40c98c048d5f0f1c2ff86af0501301e21288d6980b272c5bb45959416053c2ca4c0380c207c2444c6a911113006293839516992ffe2c3852d00e918a6302862891a314a44684bfd9122219a5fdc4dd0db92fe64e58ae88ddf181c43c89ea8b97172c26d86ee97ef171438047e797461be2357c7ed0fce1aba3a2c6ad0e8929165228b5696b735545ad4bf58f6a2b4a5f9c7b30f112f5613388768a4314f443044b5975e04545d643b78a7a149c4304261896a14841db826105552ea65d68b7b822e2ea22eacbd50bbd11f670a8e17091611f423d85d4847331fc640823916f52fc65c28c0b14162e644dd836a97df0be41784bed805e0bba11ecc7f190208f411c838697d711fc7064be985d62f9e01e864097ab2f0c377477989ba1de2478cb8518162f5426e800511e12e8e6908d350c962e8a5c4cb890c8111764b3845c97cb34f45e94be3922e136c6444be18a0a139c0f84b3580722cd25efc28d04fd2f76650834095a71ca43ce878e8767158c1d98ad297b715c45a84b0d82822c325ecc7b3140a1e225ebcc3916ad1c56475871497ab2e1460584dd06d622842ec49fd861e27f2279c4f318612f4e6a98b5a86af2e841ab82ea86530ca45514bd183ba078413c4bcf87760bc25e6c1df10d52f2e0168e16979307cc52981f4978f137462f4bc5924624844304bc389ba1b8232bc917191213744ea81d088d3195c2344bc19a5634f25dfc6e116412ef66a98b5b1af123be4778b5a96f326dc5bc4bbb8cb2001438a4bab985e30c40e8828916e5245e62f8916966f0b5c7288baa91ab235450942e785ce317c64e891798d2245c6398b369773363451f4bb7993a0b9a5dac4dd18be31ca040c0810d312ece2aa81fa976300d418a82ee9757383470e89718bb625c25d4c11914412b4e12c8ad294730e4c1754907920e2d6a178c2f314720bc2526c529028212dc20a448d891a15d2444c20914991cb625b8b3c8a8b1db416b88890e5900b623d847d04fd009e01680268237282c07d8545023627ea544c25d078a2b4a50ec5c1151127262948a1c938727244e18a2294ff182c53f46f38f6e1864554878c85a30b4432586f2974f0edc1554ba58a82147c3604ba38de21bca127c7db06f90916127824510d12e861da82ea973f1eec3804b9d874e03ea126cc7f049a32025c8ca130fda2e425cbc7b90d152e561ad863706ed27364e68686809f08bc11488e1009d2e4e00185549723259435a4b8f8fda13525c6caff15e52a0e39c8a829717284c3518967087d0d961a68365169925d660e89749713064c32249079a6a34843258906970f23343204a838c1a2a0a5c1c25b0f2525d630f897497030f1c2fb855c96ff06cc13d4b538bf62d4a5bec5fd03f12dee126827e9557077409648d790562aaa46ac8d70bba094c46a861a92eb13744b4836a91df34d46958d3d12e915f6477868a828b17bc2be412f828a04ba5bcc7e910c12dde5a48b7593ee09ca5b9c71b0e460a024fac13513e92dc644f85490d0d2dbe12d87a103451c160b385a70f0a190232ccc7f049232022cac5950ab6170c54d8658834f23a4461412d826a04b20b3c1a90c8e059c0d38704835305a40d48704909b285c199884c82d705340b54b6d8282295a01fc029007d2dae16886f296d3257c4b18a2296cf0ad413c4b658fc224c25b1c96505012d860bc828081a3034440847278e4e11a2597c8cd104e2cba5afc51b0a4228825aec53d13961052597c8e9117d2c4641388e914f1295e29e89b7082925ce12d878a91e3295c58842fb965e0bea3bccb2f0ef223c21b5ca5716e60daa44bcb2f12e51cb6597872c8de71de437947598ef21d62242c779090905d65b9817485c71de45b98a57112e0b8a168cb7314ae0b422e5cb7314ae172a1adc77914ae2dcc44b835a8c3f2dcc30f462396e6295c31142af96e60aba26eca5709b91d1e52b87468017295c0058c5318cd0aa659782a888d32cbc2344b5b8ef235a25acca5718a12d5e52b8c4e96ab1de46b544298852284a58dc53d0a521982027c2f3009e03842aa45bb8b762c6c17945bb91b616ec3204b5391b6211a5a8c1410a52107a5a7c5fb0f3a2d040c9864096831e743388b410c9100fe01f8696969b285c28b8a6b0a1d2d2e17f80fa9637237c58d4b4994261a8c4ac843e968f2cfc1e64a4b91c2292a3bbc1db0d051dd63ba8776968b09e4339802f004d2d0e04d80f8968300f446f82ea826f04dc0964b3f805e030c0134b3d828214a420a4895828a04b2079c419112a1054079841896770ed44084971965e1cac4b841a38276068c05381f696730a9430b4b379916315437046ed8dda0b9a59ac4b703352cce1c387e496631fa457e412f825e04b256ec14115b92cbe5978a131cc6279c7324b2f9cc6153c73247799abe21046b0424d8ef208f45064249849a092413f4b2d904e23344324a57988a076c62349f3942a12bc3e9473d941a31ac63b89f283b71cf40ed8a0c883b107452b8418965715543284aed9b462bb2594c7b70f192c9e01a83150da12c7601a8558962722d4456886884d30b5c706426584ca09a458988270ea52c4e50a8b1d142e284c58987ed01592c4e0ac814f0bfe25942528b12964b00f41754885877e) (q (ReplayFast.packedGroup 6 0x302c6908d350c9618dc15f82c918c231dc6468bdd129a35046ab8d6f156236446d3800b0e960da43ab87590eb636bc52a8381184a23345888b75173623ac1578bd706ea0e121f2c3bd0a450e1662e877885bb284c4db8c0082ff02bc50a89f3183a3254257869102e6162c3fa83ef1c4a133431b82dd141a31ac0ec8a871b0a35bc0ec8e51095e05fc6d78af70a1e14a20bfc64b1a42136c60582bf059231546308c77191a2f744a68d351a82355c5588d911b4e002c3a583690eae12143ad81d9184a29541c082fb147a05042948da31b1a35e45e98d3d1a522edc5878bd7122e30bc1ba817f02fa0cfc17581f101ba2e12186ca1307fa2d441ed895b015a1f5c48889130bde218216eca130f660c3435689e502f2058c3e1870913e22024405838505ba183c550820711d20f921f7c4c514290f164db844686cf1c5c38c8a2286c72c8415d89d50c462ebc5d685d9022a001432c43558f3a2a021a5c2af06e90bf66ab8ab083eb2f8c32b8c8909ba001438a410d8a4a0f1452840f58a3e27ea078c2fd169502be50a8481167a285405780f10e66131446b8a1281e328542b580f5015e03c456784c505c6284a078c0f5142a15ac5678b59141a1584240848f021a204430b83bb01e20cb40fa42e38206235a07ac0af01ea1ccc57940f5942a15ac2628a13015e233407a810311ad03d650a8c9518162e1419f86950ad6132c60e8375122e2d646358a0d161e2edc69a82bf0592318c39e8bdd130e35044be864b1a4234a469e8bd315ae002c3a5836f0eaa1d6426d8c55098a284c2a580af11f6380c25f88cd117a26dc2828e251b5e1584266810d0c6e23a44eb8b490eba2e6c13288f10bb21b845908ba31af6364c6d38a550bda1db46c280d98c96302c19f869506ea245c5878bb71a4234a469e8bd31af6136c62a8d8d1b4628f423f8e0d1c3a176c24882a9059e11a42958e191c1237e41bb86f505c635bc5d58367061e0bc2058c805049d02be0578a15091e095c1388140815f28542b580d918362d646358a0d192a38942b08481091e043460582bf0592002c5c28a27067e34d44c588050d2a12fc2658c1d171a0dd462a891709b6318439e8b0f0e9a2f745db836f130e35043aa897d0eb232544c58a27100a2e346058b85067e1a5448b8b0f176e136c62a88c9117a0f6469a8a131c0636bc31b88e914162e6c47886e1164234ac69e8d850eb6201440a88130c962f4c56b8637171a07643f488c90a9636446d38a550bda1db4376814116a214a4706895b08fe28f46d18d8d1af235bc1b380b102820d541a58add03e602bc12d80f5154619c432440b187e21504058825b0d060fbc284885d03d62ba2058c1a103e207dc2fe836301622a8c338864695d31f5c4994671823227ba06cc67115d2272c50a8b590902185c506856b05fa0bfc5128811159e034406c8af30bf603ec39886270fee1bca574c10d142a1584240861701e22d645068811077615ac567848f16ae07d630b803904ae028450681d901e204341c3808b117a07d427088e91416026c2c646719836284c2a58e0316b22854712856b099a12046058b85119a0cfc45c88bd099630741ba8c1f13962bcc3ce85fb08622d3c06586710e62044c0b087d704f60c5c3f08ae903be2d243574c1f8c9634d46908c0b057e0b240058b85067e1a5448b8c630e961cf41708757192a2f744a68d411aae1d642b58c6b141a36bc62a8b0f176e34a469e8bd315ae136c728863711d21d745cd88f10dc22c845d18d7b1b26369c52a85ed0eda1e0415482cf0e4e176c70e8e0d08fe28f46d18d851b19306e2628a14980323ec5194b59942a12045ac8b3c974b01140344b59942a2d6426684cb17492f3e62a8c5d0dba2f8a5d2ca130d5a15ac4f28ac50fde2dce50989e50f66233454187f7117227c43c44b59898a285257ecd931b4d144629485109533232457e8a9910cd2d5e1968bcf15452d5613381c5838a001a196caa3065a0ca2121c53d0ea50906121824113492b6604d855692e3055c0a482728c47302c5908623116e13ce2798c2e8eff30bc5b98c308ea311fc70684271c3a1dfc4b8436f8ea20dba166c2cd06dd0b863a882e086d30b3417042a985520da21a2c2a906891d665aa875895af2d546bf4ab196aa35f2165c2cb16b10b261648b588683328c1a0491798762d5a47fc83d1561228e6008a168b03096c2c04563974a285a25cc6d515b105b60b68a1487670074451429f803e006c14f42618ac6098205cc4b90765009e05c80268d57201c3fd443f887e284a260c73711fe1aac26042dd80a60b722efcad7122d172e2e585de88eb11d423b83a6973b282c4fd89e08603283439c860d0f66104a098ca0b020e04c20f1ca0b07a602ec50b81e503c629ac1e682790a2e2324352853d090e0c04156828d1739083e2e0820e983302142e44c1784ce040236ccd850db10f2e1e58aa296d32da470b4c1591b6032c2d68afe85a7011408a82d2982702742fe8698982314a42874c0f9b4e36146c84c0d855a1a92604c25b0f15301604485788103025c04046238c46177a5e5c47708ea09fa5cbc16304f52d0e3d3879908c5292e5e58e1492bf257c70b4745941628a45a146ed8a96301c70e8e5112e1089650689e50f661d12036c21d00da08922ddc9df172d0d9e296836707722a8c5e441138b76) (ReplayFast.packedGroup 6 0xe92291c1f902f6001a223c1d9145a0f345a6410d80fa076450a8357142602c402780af021a14b41718091145a2a1c0b984af0a5d0436086804f141623a446488bc86e714b40ec8a85072a143a086c04f06ae284c0578a1505c6132425f807d0162076412b87e90a4a013c1ab8a13015e285417184c9097e01f405881d90a7a111c52f85630a46022c0ec8257007204341b989fb0a7e04ec0bd83870aa60bd2292c6cd1662160c44989ff0ada297c29185630a4a03c401c8373070e07e417a817b0aa515b650a80af095e14ba2a9c3bb1442099c003452383b20dcc5e44447942a02bc257852e86e7095c01c810d065a0bd41dd8aa285c7232417141e583ca17221abc4c514290916257852e81eb224442c407d81ea284c5068a1501620d5c1b287b30d5a013c46487e9099a02bc1b9817314be05c457b87f5064e05e438489e9158a0adc352881b04f2078403e8a87068a027c4528245088d0dce50a80af06e5111e35d820705010486029812086e712bc2974357942a03d402788c9099a0d5c45c417f8fee227207ac4c5142903c629280f4816302bc50a804f02fe03c426284cd1426076446487e901620ccc296884d068a275c50c88fb061a1d0c1328b4906e60a0416087f7143a23fa058ca131192111c4db8a1911f62ddc25787f5143a02c42124447888e2bdc2578690888f0764287852887cb19cc52440f1941a05fc50a84cd015e13145098365088e0f9450a84c502fe013c26680af01e1111e1998a0d14261ab43d9884d088e0c9c0ed81e103ba27a4562861b0bba0ad40e182790bfe0a0c2ba83010fad03c65098a0d0f6623243f482c106021fdc1f78a13141a1ab44f28ac50fda1c240bc82810d42081c25781db0d7614bc0788af7068a21a2223c7b315aa05e21f7c5f717f90f9650a804f099a13141ab4365936e30021abc80706ae284a1b1cc69141a315460e8c0b170a0cfc1ba836282ff013c0bf8a26861b17dc448886a858323f4127422582e227d20bfc04f119228542668807100a1314509817f14c210c4065827b0b6603c416a417f942a013c26284cd015e302c15f82c9183a30945c2833f06ea245c6318c5518ba31e430e8a13100a201c005874b0fd20b04186836518aa317463c861d1426201c71285f70bde21543eb8d6f192a2f741668c5518ba31e430e8c9517ba284c69a8805100e36bc31b88ff111a2d240bf877f0ada2dcc26d8d8509ba1d5c6358bcf090a1b845db875b1642261c695822486cb1ec429688ff07ca05cc0b88915150e0e5453583ef06e50b065098805100e23243f483651426201c71288c90fd226dc64a8bdd059a111c0b981710582219c48a8a8714d60d5a223c4af0d210d96598886b0a5a17bc3eb827b050e0d940b9839506e503c650983c710e621d4078441392e607c21b1c8f10dc20d8a1f7c3010fad0f962578690861b201c46489b710a60f9452f891102fe0c3443688bc87cb12bc34843739426201440388ff169a05fa1b2c4af0d210d5e18087d702fd0b065098805100e17bc13d86a910ba35bc3eb85f7192a26dc6cd8c551a6a36bc5a4817f087e15b426d89570eae36145b9877f090a31ac26e875b161e1b845db8b21130e34ac112cae1156208920bfca13100a283418084fb0f661ab44f287f702fd03c63518ac4809f03c401c804f142a12bc1ab419396861fc20bfc17911a903c64668c0b170a0cfc34a8a151c4a12bc69084cd015e0afc164800b13e61fd464a8c1d06ea245c631874b06d20d9416089cb0bf61e745a080cb169e0bec0898193007a2834635873d05d605fc5ee85c71ade24c4131894d03be1f843bf828109ba0a342ef8bb71a52350c57087550eb22ac42a983870c6e28a43ae80f1044a28e46d742c186ca284c0578a1513e612bc3fa84cd0582076c0ec8a0d0f66279435681790d42148c20942c1942a02bc2578691088e00041b28a130fea233402784cd06e62bdc1a283ef0d4a2abc47d88ff05f228345a482ef07ca2dd42e082c08aa71e743db8a8103fe171457f45238dde2b12223c0af142a27cc257836514261a440b987f50b16233402784cd04f207841b98af7068a0fbc55788fb1186235c5068b4911d20f943188b75141619cc2a985fd10c21c143f088fe87df143c2944373919a22e21b2c4c514290d1629e89b70a1d03661a28372809f285402780d90e66235c2628a1285f71ccc3ce868285bb1a8c35a42259ca234d43258d3d17a635e46c98da714aa0e0417d8a3d1b4636146c641938e521ecc3c9417f895e28941b28be881b302bc50a80d9099a162c257869102e607640bf8a87009e12fc26489cb119a24c40ec81410a52244c0c9881104ae04345ab80dd03f505fe2628a1481b32854057804f13e628343d98729095e1fd426686a1098a284c11281790d5a279430382810fda2b12027c0af142a0fbc257869113e605fc16e8a0d099212fc2668c1d1c4a036457b81d916a2013c46343e5976207641d682f105d60c3c1c2c18917fd036650988fb136e275c1328a0d18d62d2464a8d851b5e302c15f82c900163154630874b1a420da469a864b0eae136c63b8c8d17ba25346a08d570eb2076431b8c251426152c70184af0eb60e145128b850bb22c4419f8b9b06ea0dac48b86e1161e2c845db8ba31a5234f45e98ad71b22369c52a83810eda036412c83e4870b))) (q (ReplayFast.packedGroup 6 0x157c41889b70fd221a433785ef0f8a21bc4d641e9828607a42094a878ad620f4513417f94c22a9c0bf417b82f609fa4c4c4cb1311025e36b868e80ff025c03f4a19894e2baa190c2b904660c821d9c3b3046a08ec5104645907a2862254c4a90d1d0f0e50988fb107a02442fe88b9117a239c47183c3020628644d98a8709622d0c3224a879426275c0564979968602b21e1c091011e17f42578b2704fe068c39d8425141a05841e185868347023c13f868304b61e845ff897903452a063fb86c485c70b8c14a4a7f84822f224bcca8d14191ac612881f685c7140c35282b70ad6139c53f892b13ae20c400084f10a0a12bc5b6872d11f60d9446b82e311fe25e450689a702c22ec460688cd117a2c442aa88e311ce282c4de8a310bfa05543208b430d6129fe281892b1425131e26389888f831aa40bf42e386ca283441882e30f8212bc6068bb114e3095c2aa8067027614fa4bcc83105c624ac5094573828215ca4b6c4e70a0a01e409a808f10110f1639d8a1f0789118e231897912d9255e4ab8a168c73317439e8c790c7129be0aa86ad043929ae2fd88cd0c890dee150837a80d7282c13c8673009601aa0b5c57104fe15540b54a618fee2fca52eca171062198251dc14114be14e420a817302e20e5c1b682970fe628b63398578945716dc4bd86e487630ec41074a298e62196a1f3c8c307ce2e5a24bc4a1092d27d62fb8bcd0c8927ce5b48e1493d302144a3450991b614224f1c5711155194e006839501121a6207bc09f0ca603da4ecc25b14b926fe12d8141033526f60ed87331791268e50b89d715bd257612b895c92fb31545068c6b09b62efa3a8ce050ea2284a4b6c8cb1345257e00b80190036184a4abc54907e1253e09f845b082d128e27c8ae68583183c033425d8946159412e82c0928f0504515485f942e0f7c42f41a7904e069a052c0a50829243618280c7060523e63d0878a91e30adc181479f81161e7a1b2c83106c92396242875a91b3127c18986168ce3158433848d5876a0f3410748bf89f222e2120c30f062a090218fc555063e2a8a3f8ca8504f11e8e4138792848f1e8c3f84241848e090245bc8271382223c59843d78a8e0f5c1a1489d91f22e044b6425f84b6097a18bc317060921d61e38b8f050121ae50b8733137a177a033c55500ce09fa2a9ca0b0e8a154a42fc9d70b4521663d0878a90ab285c39d8a6e90a714fc0f985fd15c5211e26589888fe323643f8481791d2205a40fc3d907a622f240bc4f90ed5202e50b873314e1097e533825e8aa3285c4158550901308b40f947f1936a1a323efc23313491f0639988d68f2723a4337424b900a2bfa123c24b048e09fa3bcce250bb516c62d884b10bee284235ec6bb0d7a2ab4506476783c2143a3a9c9cb12691c660ed879280cf022c03347178c1621f238acad10dc91c160b78af88ddf1e6c57f878a8ddb04fc13f4697919213e445f468b98ba1d9c5db467189562a2232bc6950cd62f5a323c7b50891188e505810514750f1639d87c50789183e115860e81a7031406983068c3b257c70a461191ca1842307c13f0a7d177e3428ac90cc11726505810514ed16ce3ce878a8b2b32241a042498ef62b2c1244563975e2eb408a85628adb0abc5fa8b9a8ac727745e5810c8aa7045413f452580ee09fa266c4cd1429148e55d885e89db355c3ac44218fd22cf21abc82706ad09c612b82708403283450989d90d5a10844df817903860802223c8b713aa13ca0facc5518d2283448b885b03e90d8e1b18272886334d43258be4871f0f1c39085f286e7239c4f187c10d150d8e3f1875286af283450a8245142e1cec4ed868516da129c50a425384ae253a100c57504a60804140430d94162e6c1b142cf894e050429c841e858314d45d342a985520b3a122c04f094e2cf20ffc53d137a2d320f1c30d0bfd077e0ec890c821b2ea45d740f58fe61a42058c14b0b2901f66d18378809f2854265810d06ae02bc50a80b103be013c266807d07620ccc1078a0b0f6e284c21889cb11921fa407a8a7f09f20b043fb827b143a251c2e281ff102e1aba03eca15021a0d5c05780b100fa077c02788c9108e17f450984310fbe13e44e5881f099a0b043fb827b0506287424385ff16921a8c47d824502e22bdc0fd8a0b03c614342e48b671539083e05d8a4883f71edc5fb41df815e285402780b100fa0d5c0868a1303be0b8c2968b4d066e0ce43f9852d03b21b044e587e90d9a095c218820f14160dcc09a81fb1555077e26681de83f708140fd420f919229fc47484f91181077e46487df0fd22a644e58a1310a2297c3fa843109f20b04460827b10da083c24386a310de2b120c7c9871a8105ee01885148243077c21e410d942a02c40868357142601f402788c9015e05ec50588e9024226dc50c88c30e861d0427c4121942a02c408680af009e01f40ec87e902421b341a28af7095e14ba090c0af00fa285402780b1021a05ec50587b711d2132425f852903b2158c12b8b4d088e2bdc1c783a1005614bc34b80e3095a04820bdc4c9097e076412b87e901762a141e98523136e1b34292851f01e213b41d2822904ce07e4003817b031d148e1e980bb099212fc0ec82570fd2158c2a98af7068a143c1d286cd01e208a413385228aa712bc297418f831e14ba292c1d9145a2f241e68229045e) (q (ReplayFast.packedGroup 6 0x132c0b784928827285c5e8884c814312bc01c83bf0ab2028451282930fe50a5e29c82970ae5101613c805302a501ae1e9806a8807284c2288a5b08990f160a0853914ce2b72196c22d0659077e014854903bd0f0e50585c50b350df60248926865f21dc20142ab8aca0aaa196c08f03dd0cae25786d085cb1e345548788850f0a1c50b42e383b61cec399858314190ab65828a0c8517285c41e828790aa2b1c4e8427d936e2972135c2b70605098e2528b18842b393c3a8847f0aa2271c44b41e985660a2a0d1c387048206760478bc8832b12f426189fa82ff1f741be41778e7e182207cc67b01f1057e069830f0c2d054e26282b30605044e506826b02a5012e1838305008a012c13f82ad04f103e6262859900360672077c0cf0aa9035e023802501f1020627f88f90e8618b202dc67b0b3100a602d82fb00522c242538b3d01b60a9427385050ad615842b3808100b600a42538b3d054a17f41b68831119a21844cb868281032f244a380790102233441888bd07b22f2424786d7155e0fec5068a0b0aaa011453f8304810323344188683132e27d434180170006129c4cb899f13361a3c26684c51426099422e848c80f31554506873b0d05016e17d80291612129c59e80db0282139c282825b1296193413f80810ad60b8c17d8029094e050412d8be116122cf406d850509ce252c326827f00b220c42fe82a50fe6123c02d805d119a218445e899707b22004063807881031e8402440798f7600da02cc25b0f4202243f98048805307a401484af05f6139c28285610ace035c02c8bc910620904177868f015e06540cb81f080b3035c0f4856b02fe00a425782fb09ce13c428285610ace17f402c8831136e233443282630c4e2ec4077856b106217f406b817f005212bc171850309e21414010801f061e01e430b8bed022609e43d0828500ba013c1e2808081df057c146813b16de039c120853f01de2bd20afc27f0116057c3d0804f0d1d057e51b86410d06057c21240ef97121012073c6170225016606b81e90ad605fc01484af05f60b8c27384f10a0a15842b38089011e01e413c802f0da20bac467830f005e0a0c04780910bfa12bc0d18a0d02ee28c402c85150f4213fc3648a110d0619041fb878d042a265c4cf84250dc61b7c45e88b9042e1a34499896b059d016602c850681af09f417d84e70a0a15842b38bc90482141427382fb179205fc17185030ac2159c0778035005e0b9406b81e9095e1a3c2628a1306c9035e506822d045208bc2aa8079018a035c13c8579119a034c1c584bf0612039c4f741a38e760c540d1427d906226dc136c8cd131905de115826c81df07a4257827d005212bc368856b10620a9417688cf136e21842f788bd07b22294434850509ce0bec5e4817f05c6140c278822d045601e4077863104f221b4141804b0f8a0c141fa8309086e284c0628177153d03be115822d07b203bc115822d0006006c0228599060a0c2450982b711f617fc21b40ef84fe034c062886d10de13342628309158a284c0258a6f04f203bc2bc427d941a0d9427541e98ad605fc01484af05f60b8c28184e709e214142b085670fe605c4247896f155e283404e81e9010201745e4822d04fa06240c28be084fb09b417782ed119e20c445e80d307b209fc022830484db08b4196832b065e09fa040ca0d013a306432980810d3217f441889b7119a21944c688bd1762067450988fb142609b41c3811310de21b4473897883d304ec11581f704b628220cec67b032709fc1c382b1060d05fe505856b1621050e257801700322c72063c0970d8900a62b58a87100e20142128ab905c613c428285610ace050c142884b117a0f640c988fb03d2282c014801f00f209e4025868311fe238c47387990f4e2d0c4d78a23054e24344eb8a8f086e055435682b7060228c418c8308805307a4505819311f615ac5438ab90286212c45e83d905c60a143f98413100e201421282fb0a0a238c47380c70d060c0412d87a1168625b45ff8279008a00a40ce40c7950e201c402842502fe15ac54381931572050c42588bd03d2282c17182850fe6104c17d84e709e214142b0856704fa0f0c24c84a107b22ffc02283050606031c3d9831f050d0f0e0c98301028509f61718143050a1fcc54384a90ad6201c0c9880511fe26bc4d98ab9109622f447388e303d2282c47d8413084a1e3c3c487ff0f322d0c13e8a2286330c645514287888a28c213ec9d707b20b8c14287f305f61414180898312da2ffc13c80450052067418288f11046254437386b6833b120421b819d056e016418441e98ad61ea20c9c2e302860a1450984c50fe612bc347417f84b61a0a0a1c56b08262a1c17d82e309ce13c428285610ace2ae40a1883d1179050e0f4898f136626bc45784f9100e1f1440284250f26282c13e817f0286239c47183d909f2201c3e28805084a1a0c354819284fb201c40284f90f8a050c50941e9915e201c40284250f8a18542398a13141a1314341825b054605040fb40c7900a2ae424c84a107b20c0c18288f1018e0c7c1e18bc882ff0a1c02581e904f1050e26283d9050e109453086830fee283433d825b0f320f74153855f028605fc13e822d056209fc18f85968abf07c40fb808904f2012c181830505620c7a0f4c08903d21f02209c56b150e201c40284251572) (ReplayFast.packedGroup 6 0x210a2b9c3bf00721f222afc291181913ae33288910c51119e52c8a14826704cc44a441f8a4e1794150895b083d118626680ea85ef0bdc230846713f507562578b26833723ec275402f83b61b1436484af0d06096c36b81d5005e066c0a041d583aa075c0ed827900022a042f78a7c8ab70a542b9455789f222ea2a9c7b3145d11ae00f8021070e0ac4262830683871afc0e1861a81f311ac07c86ba8a9f05640a481570a7a14a429c82731056285a29dc2a51675144650a84a50935143629e8529106211ca24fc12709f2127a283c5c30e220f0216ec96705b901ee410872100f513c60ec853e88eb11d44fd44d391da05fa263c3df1345130e4a589e2826f09e409b4429975e10a45d644bd942e149c4ab44ab9426152416144a9932a09fa215c3ad0855128615283ee88df15ac237449f8d9e1faa24cc67513e512363d984d2890719243b48a968903236c4e289770f4e1a32210c2a5084111be19983b088c7129c29d42c784ae0b1a22fc8dd14e6253a228cc11142d110e2a789e714250bae2e382a505d510f650588e9087910e629485a5142d10de13d85c510050b2e1658c2f05920afc6058a63186110be09487c0885319b42a9436391b60d8a035c06b141510662638a1488031e744ec43eb8f4226fa0bfc8fd02fd0f9e3238a0a87c71c1450a43db930a16ea1eac15912e1093e414824e8737285c237850c872726ac50b407f816e01fa0bbc84b02ed0df64c48a1481ef1eec07b42479302091a124c77d04910de60eb8c18868b144450b4329905a2a0a17fc657148909d653a8a1684d7006c00b81d0844f008400e81d0835b05540d68706843700e43e341a188360df40d0407595ba016403a41f38616010c18141ed8bfe0a040dfc7ed015900b60a081be804707b40168a17074222d41d18393142a03ac0f98141094e1a443fa8023155e05c4506821b03b61d0c3a084f902861324113829517de173a113c2790ce6017450583fb04b607e40f885350af5086e50b83a10d8a282c33982950b9e2db420c85df085107ce1d18a1501d600b426285511425031601a80c483db00b417d8a1683bf0a4c5f787ce805b0e8c268802c838319ec4af8a0d15b2184a0dfc4b70c0500b60df802d11660e8445688b5074628540758451099a0914152858b095e2b54339869114161fcc30c87b707f60a1407c80d70ab60a844308b13038210e410d821f0d66082420041c18ab6282c50988a510c218ac22f85c504f607b444441bf805a22d41d18a15095e126c122829481d728542498a5f0935035e0ed853d132e143a03dc9830d6d00b6016848080f30a94049402d81d6285c3a0874309f2076c36480d7141a285403c83a1115a22d41d1839b07261e843c687bb09d2282c03d80bb142219042dc8161084a000410d821f0ce61a1c29e8345094a1e0c3f28139093602b418a841b05fe1d14016407b80f6282a075c6c90f4203ac03c88ad171202ec1fd8a0a83671e845c440eb81ae283403c88b3115a22d407583a10746076446383db11ea15dc50888f9038203e60ed83db13361432075c0eb07461f52075c0f901ae283450a8079074222b445a83a3090206cc4cd899f132e21840ef8a1304ca0a0407584cd093612920d9c1db169a14f4426886081f3285403c88ad07260a9407c80bb14161e841fd40f98f4219042578a4e81af1b243d086fa818b0c543f2408393822714511407980f2285c24081db07420e8c287852880f303e403c84371436120439d8a1503b61b2464a83a3073602ec5c287a109d21e345cd87bb00f6020c06280d703661d0427c864b1a6a348439d8a0d09b6307433582cb18aa31846358c77191a2f744a68d411aae0cfc3638c2517ae2c3c5db8d2908622b5c005874b06d21d5c3ac8e25142a22cc45a8d851b221d94257849b0d2213342e98df30bee18dc6d3836101d627ac0a785d90c3e13744be8ba31af636346d18379042a0dc437a8a3b1add03e62748a0a81d71b2435185d10f86058c21240d7942a28342ce84c512be0f54221849f09560c0c18580eb06520e72062ca15142612bc2ce408387260e6c21b86c90902076c39d81b30e8213e450a87a100f61e343dd80c1141a22cc45688b5074628dc07c8a1301060064010822b0aae28c404f80eb02aa21f41f583e704d613340df40838d921e8451b80f914261e343dd84e9070e035c1c38005018a014c075821d14de06fc26689490106012a062c309018a0bcc25240d784fe011418482b710fa027c06b41bf8e0e1744388842f1231035e1c3804501ae0c142ac8483092901ee506889f146e03e44eb8a1280f30e8c26884370902266c4cf899703661d0427c8a150e76283450d81db0d9217f445983a1116a0e8c1c98a1304ca01e445984811336284c580899f142a0e8445683a30cd209d434880ad056e12342e787b7141603043f940798a5219a424d8691037e133448c848d0f761e143db8a0b00f201ec10d8939084a058c383407b8d4e0f8c44381550d46027c1e38227000608b4231855480f314a450980ad151e0adc35185cf13d619cc001807b139207cc14e807888c70a742c7427589022554231827509321232231c9530d922b443c687af08c512663c287b7141602ec2d8448d8d921e843c64437942a10da240c6c911f111ce2ef8a1688a305bc265849283db07b45bf44378746))))) (q (q (q (ReplayFast.packedGroup 6 0x1d140ba477d9ab22ac23bdcd5915ad1d666ac87588ee7355c56b40d3930e034a39fc9871a851b864a680d28dbb25346a1434199160d02363cc8b176d0b2e1658c608d2b0b2c631400b8596002a164c2c918c119b61648c628caf0b24005436b86d61b72309c36b0dc118261b58c5e867f0cfc34a44c7867e1b1a157c2af0d2910be2638a16828f051c2174497892e2852096c1710259173e32b8a148b7319b450b41b98372285a13ec27d142d127e1da861285bb0b7450943358252127a060c0c10669051641c81448aaf23a42e7403f818600fa251c6c9123216e20bfc805107605fa166cc950f3a0bec50b856d1a42128c2ab8b9b055e1b1c16482cd0e521a0a2abcc9517ea0b3416482bf0ee6302a166c73f0599128e3ce85570f3a1bcc34186d30daa1cc447488ed0945155e5cd82af0d8e291422c86830e621cbc2ab86091582281a2abc6090aad1dce36486f287cf1d2c1f342cd859a1dcc5ee477597ba0b321f3c3e705991dce631873c8eab283463584db0e991d1615786c68adb32541b4875500161cfc3a2874b18c231543b9856d0f6a1ca43ff456d8ada29123b9cb9b055e1e44522475585920afc3638c0b055e13a45cd437f941a31ac26d837e8ea30a7430b474598d6283400584db0e991cfe0058c630e951c861d380e28e2f14f429483928e0f1b4c30c470591a616ea19ac335180902662528abd01311bee4cb87888def1b5c428460f83b2183a06fc0df0aa9004e009800d17a227a21e7c3cf07ba2302310c9dd096a18842ec4519805214f428c41378fe604da378c0db08291ba615282448dcf00a443546e38fa6126c3fa84cd02f1135e41484d680af1b5c32f40438086015c07d46bf942e14a40ec89568d6714b4353c3f10052146231fcb5b1a6a1bc231ec3b5041d18ee2688a128be3076c0ec8bd1141a0004530431b8be20c6a29bcbd1075f0a5452641458e7e0512155c53704b20ebc155458384ae160a315c3df142d0e6e22189d7073511062228441029a0e1c18345bf82ca058c1e045898ef608c45064581819e2ffa210c4a7084115f669a864b0ead13c614e827e89271edc4ef8492892f12fc24b4493930a15f218dc58104890bfe09d84f082ef05dc3d08c0a84370c6c18c417785fe124c0bb8a170f42162419d833d043628522c4c49302ee285c2c4856b1429166e083803101c5162624982ff055e2e6419f8b850c6618f431d80bb1492162229dcb79136e14ea2c0c2a510c114862df8865054a2db225cc807097105de0bb849305fe0cfc5c2863f0c76285441e84e905f618ac29085810b36201c26e842514f9166e14a8b3a8b030bfc19f8b850c7618fc2498177142a0abc5cc883d09d20bec31585210b02201c26e842514f9160605d825b0bca00bc1da8581010a1fcc2cd458184b616042c183a68a430cfc5c282af1732000440282170bca00bc1da81430aaa086c1bc8085066a14845e4421b895e0cfc5c282af1732086c3f8462b907a18fc47488c28c4b04145614177942a0bfc19f8b850c7628340bb84930e7618945068aaf10a114ee29d88608c4b1efc3c4856b14c212ec42484231426131433245e5807212bc1da862489bb1094540421b8fe6086a249c82711d20bfc19f8b850c7e22f222ccc1d0cd61a321f3c63917b90dd62b588bc86ab25d437042e7919a120a15dc7990f4e288a0fac1f304fd079e50982b108b2100a0dcc5290d81034e3aa8d351a810056605801514162e641578a450d2a0b9c5f887b701a631540ec8c5d192a31a46398bb703ea32241ba8c1d142a05bc0dc801b0162079a069c01517320abc52282e71416302c06980151416076c36286f70bca1a9a069cc1d0dc60dd426e8c3101a623a41f340d39416076c3748354802b1bec3598b9b055e291460582e70dce005450a816f0d7e31540ec81e118ba32546348c73176e322415d80d31816006c25a81b90c55034e0f38659029e17641b58b850926140426587f101a63032249ca1502de124a37dc1d914191b9e3598b9b055e29141738c0b183a1b8c1ba84dd04d623ac35f81e68dcb110c2ee41b984ae196401881b88d671acc0ec81db106e284a249ca150996124a371c1d914191b7e19f83748d771aec43346b38d66076450681db15191b3e15288668d7f1ecc56946bb854a2d72359ca15098a1aa200ac00f002a2f42354ca15095e1a3a353c1d91419079e62a81d918ba32545068c6918e62edc5dd8c88837331fc4ea81e703711a7641389988d33277425a8bdf0bb11a366128bd685cf076464a82e68ce720ac5b8466d91f6268a304ca150ad6182204ac5fd012919a64eb882b1359199636b8ae48caf05cc572465390c627b429d426784ce2e72323c82710d118ae5c2836a86ff31dc64640b5821e0dfc05a4629896a2eea30ac975177d112650587bf08910f865bd83e08c27233c41888bc8a9b1e9c2a64609942a132c1f14607906229022c3c587095e050c4fe827e8c07284c26684cb0d6a1fb43fb8b608bef0a043ba86070ee5179647483e68bbf1a8c0fd45cf907e1c5a2a3c53714a10a3e1478c0c868713241a144d384f613e426944eb8bee13aa1a1c5470685171e50b8741134516ee45d8ac1117116e634e86e48aaf234c2ab45b18f6e02c22d2c857141504fe09f8ab48b37050459a45978a7a14a423945798886283c3604577908a) (q (ReplayFast.packedGroup 6 0x37cc31b875d15fa237a1ddc31107760bd2476cd9b113512466f9849091bf291c52a88c59be6284c702842711890dee293837a91970d6c1b847c3941602ec3e148c79af222d63a68a471b1a1d7c52a82690ee21f3c15486350c6e22d2456ca1502de132c39a48a59b1a1e0403e88a4913f1d7457e83611159223e3c0889e8edf1dbc1544491911e243c2ed863509220aa20dec635055105d60de81748a8b1d6c44d8a470a89231616b8b368923124445dc77105ae109c70148b5947e176c6fb890e915f37dc44748ad8eda29543c088a584d2227e1548e1d0edd225e3b682690f02387406c876f8bb61c9a1b8cda306e11bfe37f8e1a88ff11fc3b7489588fe383a16bc2d70edd223e16b8e0e8ebf364c6d4474d9b221d7a32bc6570e991d2e32b874a8017002c3a547819c9e1e02395ce4f0e551c9e72787268f9f39443c046819ca21caa31ace510e4d18261ec87bb0c6914de2fe865a895b14dc50b44a38f36128a191c681142d086e44583228157086c05541478256051a1b5c3310f9d06ee0dd8a1285570cfc1b541dd895a0aaa096c1dd02590cfe19f86089113022c33bc1d90a522eca0bac17517ad19d6242875c81ab035407e40cb919a032a24cc4990cee19d2442c2a11109221e0a0850d08291d56005875490ff1fdc30c48758ace15842b147df8fbe0e1a3f2c9a50fc91f4e3e9877a8cff2ebc33f8bac8b1300e425b829517410ae6640858918fd0086010801f0571180600b80190571113e221844e8bd718042f58a288a8b2954728854490cb2fec41d48618c7e35e2111cc250445210e635884314190e7618a839c87c70f8c50a444b8ad6112a42ccbd30ef50f961d683e490af063c422484d9a521df229bc53708a1210e5e388428f972f1c5fd43e389960f8a3bec73f0ef91a061ef86808ec72854494452b807200f45c3446985421f2c3b1405588d2389429540478082015407d4025804a011c07d484984f21fcc4ae45718ae210720aec8fb02b9186e60e87750c3e186a2eaca0d18d6136c2ea467d8a520b0233ac6750b4219f44f947918e7a18e43c88c54908b192c17e468b89b61a2a421cc731077136c5774487904e121a0f3ca13098a079a3b2cd2b1a6a23bc69e8d790ef6364c3b283610c6e369a419c50710e920b650a817110a11b7669486dc80a3014c028482991be0eb443048239a561782410c4a716791fb63098bc313ba13ca3f5c8db16f11b963e987588a2f2d34287851703b61b923eec27f070e0e723eac33f08b2302a1cec3b507390676116819c8eeb30743ba477d8efa1f4e69a8d3c8f87282c1e981308da3129413186d1119e2f9a3b1c27914311d86252868e8ea30c3c3a846b5934a0bba347c30f053a0bba320c2a51531186e5e389690c11175e3a188588adf1eec3c643eb894e0faa2abc25b04ae1902178c29d05e112260ed87bb0f11110650986b505ba2d8a19fc33f17ae245c53286de873b00cc3f2437397f62bbc363831f89b61f0211aca3d0c6e368a111c1bd17ad087629c8a9483770acc4b0416594261314201415d936e20ac519405180a21c02031c063142a1314075406382ba0c7c031809f11f6285c0dd87d7044605943b187610f59059650a85670ac228542a48283098a250c49d882707120df44d3816502c617c438082350f76111410e430389f21c12111c1bb0fae0c7c4a1893b04461b5420c870102c616ec46642238f6628320ddc06306e623ec50b81d911f6285c50a8063013e06dc18f83030f121eec3b185490376131411182a314810dce3068a0c8647223c1b3838e86072854262896e82bb250449e8a0b02ba155c3eb415d9276250c5058a1511f60c8c262806302b907ee36a81fa82bb285c54d8a150d52122450a815d02c60c0a191ca15098a03aa18fc8fb142e28542b584d0863314f432342218f42175a031ca151282250c49e893b11fa018c50686bd0442186c39c831902de1fdc0bc8709040e1f1a18cc7c30d51088603187b31419018e03187b311f6285c1108a150ad623f40318941128624f449d831f02de200450286d70e0205e438481630b760dcc43f87c7118a232c18c431f8f861aa218cc88f06cd08ee1ca86b284431f0c075406389a223ec50b81d900c502ae11d83230aa9018e50a88fb142e15ac3e1831f00c623a418c883314f1018e50a86a91416285c2a48941128624f449d839d14da0f64110809b00c61fcc159846b088216640558a30844324f44a08a6d0dae05bc2b385610a9208d422282a304410e7650b882702de15241f8887d07b21b5c2b3854908d61f4c04d8631088216643f98a31056602aa18fca1511f6285c2b588cd0b750c663e18a15128624ec3eb8163095e0c0e50a868f02de1edc04b870084770c6418f423587b2250c49d856f0606014c38087bb073a0874220823504762692055c0ab157d1f4e2a487d3060e0c142228053173e08723e9c54906260c442c647c7878e21fa3e2c6d50de51ace2a481d90d6505762b5815c8f87131450a469b8b121a6a3e0cc69178503d650a84af01e9133e5108aa3099d1efe037827e882f106c53984168f6b1cec3c44793941a31ac26d8c730b290abe1578bd7122e29941a547758e8a309448b845918160d2a3a3c609178e19ac60545238fd2272c2918b5287cf1d1c1f3466d8cae19b43a5873d0ee9180e262860282eb) (ReplayFast.packedGroup 6 0x37cc62e8c1d1816050441083af08c21b7c1528e2508ce1d9c07a81731b5e078425688cd0d82361441a806107de110c31b8b2f179207c40be8b83185e27c41b985d5141a034c695822d090a1df418e854482030404109888f1419084e0478a15142e14a45a6810104ca1d8a080c4d1011e285c50a8821054a233441383ef14261bdc5848529075e118408087b30d5a27940bc87091722110414082070a2e084c50b852903b20ff41058bc900c203d2109c6a10d7a27c443c869c8203023c50b83af142a208415288cd104e0fbc31b8d6f170a131c62a82c90faa18e464a8bdd07ce317460e8c0b0dbe24e406984851c06284c58480db02822e6c2948df3141a1fb40ec83fd169a34ac6c2877d020236bc71280f50a8a0184404831c82030764505852907a62bdc19e83a1167e0f3409b8133040a08641098bc9020200dc3df40df851a117c1e38242811f1e0c04784e901bd0446505811114ed06fe5d78bad13ba12d433c81bf083a105c14e86ec837f27745098b8b08ba06fc2ec40df8576023c3d080df133e1a0a06fc08f0f421b2415d878d0f66283450a8b0908c2037c41042319a5208c215dca15092a023c4668a130d92175c1c783df044217f450a84a5093612fc264882b0f421a0c4c883d51c4a35bc5c284c718aa0b243ea8c9507ce18e45ee857d090a34d43ca8a0d09b631746358c7315de063c42b878d0f76076c505881f173618dc701866b1be630740a0818b00ba07e42988535045a043418e861f0baa23bc3b28d79112e2bf403e86f905762e8a1c7c08f0d9220ac3ca8a0d0f421e343dd868303b6282c466881f1426275c50a871700bb129450581410ab606340c587f303e204fc4a5809d0bfa017401b83ff0d1e09fa132c1410316156c3f98065180508c669a8d3d129101ce03989ee811f285404784c501d5023e04786f70e761ecc3c4408f942a129c0a08a0d011e14a4584882b03b2105437b88cd08c210c406f408f942608c448486f7071e023c26f8b9a811f31545c287d518ba31ac6398c1d18161b7c64a808f098e0b2431c8793142a0e3c69a818f1ade215c11886370e960dbc06984851c06284c6f987ed11de1d946bc8afd0575037e152882b119a0fbc06d81d90a522e2c13286830f121e643dc80de8863264c4cf897310ed0aee46d882b12161bdc253852f13ae18dc7128df309d60f7c27c85ad143a230c47388e31b0a363403e88971c2a385c30e85a112c60aec3b4438f942608c450a86f7094e14bc4eb882b192a389423088cd09d60f7c2188b9b0f6e124c0d38b2903f6177c2df87990f4e24fc1c784d489d70a143a187f30872156a118c82b0462236c50989d7072626d44d886371ade31545c287d518ba131c16486390f261d2c1b78c6b18e6307460586df192a023c06984851c4a380c6f985a30e861d0469a8857031e13e440b88c3049e2e6c3fb87ed12a21d94477861d1af2225c57e807d1b0a363223dcdf31ade31545c287d518ba131c16486390f261d2c1b78c6b18e6307460586df011e034c24286371a6a215c3ae8a47141a136c3f688ef1af22bf444f8a551c2a385c10a847b12ca259c51f8bab0bb20b4437c42319ade31545c287d518ba131c16486390f261d2c1b78c6b18e6307460586df192a023c06984850c6e3484426875d142a284c4eb882b0e2e389470184a71be6168c0ed843117361edc4838d7915fa0d84118825b0f1a1bda118c637141a05046b78df318aa07dc4a58231094213ac44b84f300fa17543f344319ade31545c287d518ba131c16486390f261d2c1b78c6b18e6307460586df011e034c24286371a4221343ae8d290c96283426d8e03142628542538df30fda10c46bc8afd06c234d45d186f900fa225c10a8e151c2e12841b8847b12ca27745d5835a89bf12e421286c484e709ac25a82d084cb284c4eb882b132e09944c68273172626f206fca1313ae20ac3348973136a2c3426f80de92a3238c47383dd05761ebc3c6494f936227324a6c5fd1655155e2fe85568c2b259c4b28ba30bb21852223cc1d170a302c36f8446864b1d7451f8a47064925263258bd289432334525831d09422ec221ac435083518a632584ec8a1708ac285459597020a02223cbc312d2111a1a0cc55170a1f5462e8c73098e0b2431c8595068218a41aa494189b632545774767942e12943488529075e03d457b8766927b28542b58ad4863f165418f834092732e6c1b9829f175e2eb44ee867909e524ce31b8a3f042924be3648afa92531f5462e8c73192a2bba493c6df173613a460549178fe60682087c1411156278c4978251021d21de4c688d0821f0964087887691ff17bc2bb48958df21d7c52a86370eba28fc44a43259bee0c9244aca47042918a633f862889e312944ee84b509e215c21b1c3c706c5223e3648a3490cb1b4c3c44447970a111c5e147ed941a136c6358c55170a175459084479142184c3f681590bb10cbe6fc8894864b2254155c47f111d0a7e223808f10ca25a415541dd8bb2184a05ac427064901d625381410a72096c03a408f9076111a01fc56903ba129c14f8225052e050429c80c10fe609e401f89e30aaa026c047832d04a202d419748f586e62bbc30f84b50cb1111e6348c73141a2bbc22383728fab131c3ea473d8d2a1cf2478c315162d1136159844c8edf1e043b748df9af2))) (q (ReplayFast.packedGroup 6 0x35bc42b875d148e01442948b09021a278a028c6d91189012e50a804b09b62e6c5058025142e2e142638c5505921f5431c8c9517ba0f9c0478c5d183a15ac2b385611b5e1c147128d350afa014427d8c6b18e62bbc0c78629005a35bc584882101b601a460586df0fda23bc6c2805680d305040ec85290f422b8c20388530bfa02ac2aa88d1008a04540cb819100d1015e7018df310ae231a028cb85098e315416487d5192a0f9c31c8bdd011e009450b856b0afa34d47128daf0ac2159c02581d909b6380c5cd8a0b0a5237cc62e8c1d0d06096c3d0813f181605042538b0910422c3436f894b01b608bc1908939034209fc0e8818f151a12d42ea862918d62dac69588ef1b0a35ec3e988b48097284c0128a17011e2834180803f0ad6285201fc7b30e0a0c0c27d8864804b285401284c5094e015c01f86190e861d0440b403f804a13142538c55170a1f5462e808f098e0b2464a83e70c722f740f080290096307460586df00ea015c0288e05084e37cc6c28637057631ac639894101a6282c01f8d6f090a1d6c5cd87ed1a561df444d83610eda23bc6bc8d8d00fa09a470e872b05521c9c71285da80a3275c01284c5094e31545c287d518ba023c26382c9192a0f9c31c8bdd03c200a40258c1d18161b7c03a80570aca15a40a0882b00a21edc30c878d03b61d0c12d81230e2e106c08781f680a32e142638c5505921f5431c8c9517ba0f9c0f08c5d011e0094014804b183a302c36f807502221e643d3825b14160f4c01f89d7098a129c02b882b0746010c07981db0e861d043c284f90d3a239c07d853d0e2e250c49d870900a2086c486894d165903ce1d18a0b07a615a43c4850d0f7603ca088c1e118aa2e143ea8c5d011e131c1648c9507ce18e45ee80250052012c60e8c0b0dbe01d434187431416131425380570ade0f4c01f89d70ad220ac46d83a3008603cc29e871707be16b43558a1d0c86014c1b18111121a2f7a087c10f08aa0f2a091c943127607ec1ef410f894e050420d80fb021b10cc0f940fb8282130a079ca0b094e050420d810f140101d660584c5105618dc46d8427192a37cc62a8b851b5e1ea409388bd173624e47128ae51a6a15f40818665155e063c3f686291a5623bc3e98075094e0504415885f0a1a221c14285bd0bde106c15288710432219a03ace0503ce227c03a87bc8097078404780250096079c10986c909d21e842db84c511b62b8c34186430ade17f40ed8a0b07a605041d1804302222cac0c8816a8097084c2748a0b07a615942b486c905761e841128141098a1a0c572818b03b61e84571856f0bfa07e4171822d0156012c1fa8307013a01141588445055901d6469883d02060a5c23185cf0d06164c03a405f94aa36146c68324804b023c5098a15048600946b785650ad200a470181e109b62e142638c5505921f5431c8c9517ba0f9c6f98c5d0c6e0cb46358d350afa31cc2428aef031e215c02f87430e82205c5058b9b021a023c02f87410e8613e434e88e7102e2e6c50580251ade2e142638c5505921f5464a83e70c722f742be84850c6e34d40f084db18ba284c50a8243065a31ac6398aef10ae1d744eb883107320e8c25381410aca15a40148e031be616dc36487a1048e2bec712856f0c92126409180530dfa05a407d8d850232045c44d83610eda1e0415487270bb63874134807d1b1a35e44778b2106aa067c4c88363051a10a414e80f3121904366058447164223bc3b28d7915fa36146c6807d04d21dc47128637183a1e0410a82a906e21c9c37a85db04e6387470a8e170b9a11f423c810d11d60b420cfc717037d048e3a186cb02460f7c127405f9a6a2e142638c5505921f5431c8c9517ba00946b781e109b631740478a13142a0cb46358c7315de215c0c783e70afa121431b89d7094e00a46f98c1d0872168c34188871156389448487a101b6067c6058a0b17361b7c3f688ef0eca35e457e805f0df201f410a83711b0a1bd202fc7a11816096c0a084db18aa30745c282730aaa0ba420081f700be1ff20cfc8ff10fd00960478a15048607841cc83a3072214e450a84a7028222ac20a80db06be0db41e2825b06e61a0c3a18741137a205c2aa80250086011c247819e86e7096c50a85650ad213a42db818b1416197c1e984bf0d0619244de822f01560f84551432d80521cec15d83290daa217a169c90b0b8d086629c84a7028225cc10c42bb8e761ecc3c44219882a036c10c42659be62bf437c8a55147e09a46fb8771121e1dba121c14111a613d450981e1048612e43db84dd084a1e3c40087f9109614341f588bd007a2a442fe84d90a6d090e5cd808f0426129c01488d31b5e380c50981e1192a1c1441e8e25100e040c21786830a1a0a1412d88871156036c10c832908f508662538141052e0cb448b42138d9213fc2eb830283c3283439d87b3142a1e2436b8129011e283439d8a1500521ecc3c486d50da6284c1fc84090c1a108a094c4c515c9010e505804500860c12093c129024e18b20bec7ef0159040608882d304fd023e047802c80b3096c253814103b61cec56e874f141a01642aa408f8f0604043db808f142e1bdc509852902fa1e84283871908a21b0441a84430a22133416d88e911ed05f650a8b85098e315416487d50c7232545ee83e702021edc0478a170dee380c50985291ade) (q (ReplayFast.packedGroup 6 0xfc2079c7b315a503a644d8d8d14aa0e0451f8beb0ee21f3c15486350bb6387405a40df865200fa055c18b1815023e50e828080eb282c474884e80e713345a4406f8ad62d3202bc4b3082a106c06d847104fd012e2528570805f08a4358400598aa2e6c1578c5d18e6282c5c2802f15de1b1c0028659096a184a017c2af18ba2e146398aef0d8e0ae40ee4025942a0094265816f0d510096017804b004a28341a28a170a5207644ab808f1622050425b85e9108228342a481d9141608fc52083d900b500d61c5805a804b00bc50b804b011e009450a8529094a13142b38561012e223c3d988990f12050458481db08ae03ec0a18315006a06640e5804101d20fd2025c08f005e012c50a8a170ad62c42025ca15004a325462a8b850faa31740258c6b18e6283426d8aef120e00bc50b852902822c8c6b78d79011e15ac6d7864b098e0b2431c8bdd1a4234d458187731736017417086e109da30746f986370eba2bf41b08a5500ae37cc0128c9518aa2e143ea8c5d009631ac6398a0d09b62bbc483802f142e14a40a08b231ade35e432584c7059218e45ee8d211a6a2c0c3b9863715fa017417086e109da1d741b08e03011e15ac6d78a5504d21dc446682c5054a209c1f788bd096e07645098d851b1a28fc6fb8e09121e1a0415486350bc63864250848b0b3e26740d985fd0c5d015e60586df0fda2e8c37c806a809700943258d21170a131c62a805d05921f5431c82e1192a2f743708d35160613b4047802f142e317460e888f18161b7c49c8907009635bc50a8e250ad636bc6c2805680d7285c6f98a151c4a15ac2488daf15d9012e0a0852916462852017c04b004a192c6908b85098e315402e82c90faa18e41708c5d011e34d43ab806b192a1edc5ee8b0309da00bc3e88d6f05fa01bc5068c6b09b601cc6398aef120e35e421387b71be6285471285690aca13144b786190f1a076c3a1825b0c6e1d7457e83610156048c06f853d00e9037e262814103ee043c45540ab9c0a1db46c288a480eb20ac13a406f955e01a60948a14805f012c047806b004a31545c287d518ba131c1648639192a2f743258d2100ba0b8469a8757160613b469a8d211606284c0378a0d0c9632546358c7309b62bbc48387730c6e1d7450a85650ad238943db8a1300de283403984b702820e641c888cd092600bc4748051018a069c2aa80750f6e385470b861d08fa258c4b386670b86198c30580690daa16fc3c6871d035e1e9c2a14075815635bc1508539162a2c9403a40ab8c6e380c6f98d7915fa0d843b6878105521c9c2ed8e1d04d201f46c28d8c80eb155c5e4406993ae20ac42f83df0e2e01a2039c1410a0a139c415893d0f1a1cb437d825b054a0a740fb8be10aaa17f441480c480df1cec50a84bb0ad60514191406b9622012e0258a1480bf283439d8a0d0f66080202ec2c90e95012e01284a50096131404b808f00ba15a42b282bb141a017c6b78025094a012c04784c5012e017415d8a0d1be62e142638c5505921f5431c874b1a420b8464a8bdd0dc2136c62e8c6b18e62bbc694873f0dca18dc32582fd0eba2e6c505882b0ad2159402f806b06aa2c842f08bd31af22bf41b080291c4a36146c6807d042a0dc45d186f480d712944ee867f096a13c42b882a501bd017e2528a0b0a720a844fc892d075a03041318383083a04e41888bd500d5017602584c500ba1f446358d6f18aa2e143ea8c5d18e60094047804b098a017432584c7059218e43a58d2105c232545ee86e11a6a2c0c2768daf00522e6c6f98c1d05fa01bc012864b170a131c62a82c90faa18e464a8bdd1a4234d458182fd0e960b8437084ed011e012c505846b1b5e18dc2138029173637cc62e8c1d0cd623d44838e251af22bf402f406f9816111c36f86c7120e35e43f68ba31c4a225202ecaaf0e690146252829d061e0bca025c025094a20ac016804b011e0e4446680511c4a2e142638c5505921f5431c874b1a420b8464a8bdd0dc2284c1968a0d09b631746358c7315de34a439f86e50c6e192c6b782fd0eba15942b48e0300522e6c5058df3183a34d44838d7915fa0d840378025094a20ac016804b011e0e444668a13065a28342b2856913ae1b243d085d711f215bc0ed8141028615ec02e85310e2e0f7c11085fd03f209440cb87e480bb05040ed88cd14160f4c41584a51156017420a865f054a13344de85fd131a219c0d9899117160f1a037cc0b0dbe1fb45d186f900fa09a410a877106e21e0415487270bb6387470a85cd0b42158c475835a80d3385470b84790b9a05040ed84a500d203142bd8a4b137a1ac4037807280d30ea44708aa30d610146144854f07de0a942c7404b8c6e380c5098b85098e315416487d50c721d2c0128d2105c232545ee86e1011e00a45cd864b1be631746d78e251a6a2c0c276802d1ade0bf43ae8a4700a2136c025873b0652287c217404b98d631cc57789071af2227c025826480a32834180873b143e0c8a025ce150c2a385a012c08f004a285c02580511429012e0258a1480a315ac3d1404b8096009450b8b85098e315416487d50c7232545ee83e7011e37cc62e84c50ad636bc38288d31c4a20144038d350afa19945ec8a0d18d6136c35f8c73108208fc5778375031e0f64314863700a213143328025142e20144038bd9141a1afc1a8882080a3) (ReplayFast.packedGroup 6 0x86637586b683c307845054215904621820c2c6370309084e1e483c70d75080616e8416818b031411e82f1047107ee2e88a9305b507de1348771034e0aa431a81c1046a23ca01fc225047500d601f8a0b006a28540fb856b162106f60d981bf037907de50984d083e70f1c38e821a83bb23cc0e0408998aa02220e9c3bd04b2151a0e5c7750e8a088a0e0ce1f0ef106fe70e8680836738743bc41af9bf238220d3ce250f9d067e712878083373894381419189da1d320c7c4ed0eb506163ac875c82eb18fc3bd413f97a635ea094c25b0f150226044829e821f1ca408741018202282a093c9ed03b9048e29f8ab280a3014458f411583222852037c06f142d01ce26280728227053428540ed929e285a044c1750e8d01664d789cf135900fe509803f142a00d402c8a0d098a1aa40b981710475016650984d1142a284c262803f006a229c2b585670ac203cc3d9852d0d5225bc44c87890fe6076c39b87390112016418181f1030a0caa074c7f30d51016612081a3027607da01fc0351426285401f802909a100fe02c80f31b0a01646b78c55004a00fc50a8a13006a15ac268403f9b5e2e1426382c91c4a18dc3258d351c0a2c4464a837d065230743ea803f111e317431c83e71a42302c5ee875716061b7c24282fd12721d6c48380e881a723344138b8916e903064fb877e80bb272c4178b6480b71f845c64059942613441be8035141a284c3258c6b1ade2e1460e87d50eaa1cf402c805d1b5e2c4441388cd17360e2c45c8d350182017441388cd1172016c2fd89cb0196189c0b08b8c80b7285401a8a0d03b223341c5805914261524235805b047e1afa060c025095612dc3ce85fb019614ac40a880d0d1e0b842cc875713ba0934242861b0f2631cc58182fd1ade32545778e25120e237a02ec0350ad6285202cc0350052285201ac059006a282c588403583e6009450b8a1300b2389450a883d08d60a2c5068389098a0a8c01a89050c962c445cd8d350c6e26dc26d8b85098e3154164837f18d636bc70284190faa325462e8bdd0cda31cc2be8aef031e13b402e8a17107a192c5c28a151c4a11ac012828b141a0e2426282a3006a10643ea84c7095e32543368c5505920dfc5ee857d1a6a136c6358c5d18e62bbc0c784ed0336240c5888b9b119a18dc6d781db0206109448387730eba03045d18b2103f6111a060c6371af62bf452a8381126636146c6405d8d0a06fc43d84471b0a16f4590875b104a23bc5d187731af6072c0934035942e20f43258b11173634d41c488cd0c6e00944db828b141a136c5c284c718aa0b241bf8c6b1b5e0174330868716e2067c0ed80351a42044c6c289dd05c2186c1aa8c950eae31cc3c980ed04622c845818773174613b43ae81cb1af6045202cc0590c6e35bc50b81f3004a26dc4158855170a131c62a82c906fe03045cc8a0b137605d462e879300ba0dbc6358c73141a136c5098c9515de034c24284e918160d243f68d2b0efa1d7471287b71c0a23bc6bc8afd034e048c60e8418824735bc5c28b99141626ec0ba8c5d18e62bbc4778d790c9634d40588a17105626dc4fb86371a422e8c37c807d0702233403a889d0efe232c09140c1942a07cc50b802500b226dc4158855141a136c63589f718aa284c5c2895f08d615545d580c103e6009450b8059105626dc4fb8a13142a11ac5d58855141a257c2aa8d6f170a131c62a82c906fe32545ee805d06de15f424283d3098a34d411284af09b631ac31b8903033610642ce896f183a1f5462e8c7315de063c422875d0366076c212813f170a23bc48385d50fd6236c09486df0bfa074c60589190f42062c4d48a2a827f35e457e839f119a0e8c09f81db0fd6304c0d7413f827e2e8c2ea86df03f6302a0d9c1f3142e00944db882b10aa284c5068a15095e16740cd8173098a25bc23586850f12110c3dd81c10b260e7c0f440c18cc21a1c5b881db022619ec49480c111de01646b78d791a6a01646b781f3170a131c62a82c9142e00944db882b10aa0dfc5098c9517ba283426d8c6b142a076c4af846b0aaa044c494818f108a18dc57e805d06de15f4242875d0e861d04466813f174620ac09484f90365030660e8a1703e600944db882b192a215450684db18d631545c28b210baa249c06041fb8316061c5be8220827f389431b86f900fa0e046c286f506e20852060cc55170a0d544ee827f03cd016650a81fb141a284c09f822500b203041004059941607cc50984af027e0eb410982190f6e1e3450b81a713fa016210cc2130c3108063f982008427284c0cb420181822d120fdc1f3004a285c41e828683e7285c399879d0d0507862e2844883bb0bac43141cb90de3614476413f852604fa0e1c5ab0f5505d60ba87d4837f1e8434141279772049a0bcca0d13ca070c26684cb02f21a842ff860281d335e40744145942e05143444127824e02d20d9c86f0ed506be3a184250fee0a0c20286aa834f282c25c8a17107a23a45738805084a137450b8a0b11d21edc2bb860b08761e3a0cfca171062040c13e4197898a19920c8c4c501d505ae4d989770a9905a650b89d711f626dc4158392828b2b1c342413f866224aa094c9b70c9d049e52a838102472fac155411594aa36341c0893282230cfc639410f93ca1ab43d985f681fb1eec07e410d8dae1e2207dc51d0a82)))) (q (q (ReplayFast.packedGroup 6 0x95c01c87fc824f1ecc01486f70f6900b601680f31419030642c8182805b2854019802d1416049c397873109f203040168a0b0dee1bca093c02d0066282c3db88c911d2209c1ba88010ec503062b587c5057902d64288173024d00fe3db80290dee1e22016c033005a232441384a7007e1b4c36480b509f21fd404b82d5015e0dd44388640816b00fc413803311921bdc2b588b8807f02d4172402d805a030436a8033007e05fc5c6403f950a00fc50940d584de0d0a060c46f018200ca05ac033154a03040c887bb01b202d455287b7006615ac1e980bb0f86098403f80eb0ec6188c10781ff097e0eac06a87f30abe09fc1468265037e209c464873313ae26b450d8a1d06360f7a0dfcb4d0a362d7c4fd8255046607120d4cd3510ad01f61b0807c832311bc0198aa50181060e44d8a5504d206cc31a82a9037e1db4523864b0321049e41688a281b3159c26483d6816b02d40198aa501831c142d98807049502d6509856b09a101fe2b58af70ec501b650585c303521692019c03305f6285a019c0f300662854257803900da1bcc36b825280db1b24379803280d73074060868c806702d46f98a1500fe283450580d90ac2159c28081831ade29ec6d785031a420b3464a88ad183a2e6c3ba873d17ba1b843258d850c6e2394523806b016a37cc03f80d914f636bc50a8a0d141615842b38501030618dc69082cd192a22b460e8b9b0eea1cf45ee86e11ade36144728a47095e1d4427784e50a06210432586c90562226c52a81cb0442233427e8afb14820e2c3d788e300660b5c0d382a90c6a06cc1348e030a2601a42cc8187086a01b2035cc0b069601ac42188a111d60f1c2fd8af30e922cb2035c637109a226c52a806b1b1a2ef469a8900816b01fc50a8a0d141603642b085670a02060c4e584af0ea221044568b9b0eea307464a81f718160d2c05a884313ee2eaa05ac07f142a283450580d90ac2159c28081830c6e34841668c95115a30745cd87750e7a2f743708d6f1b0a239453d8daf0c9634d405a89cb095e139428188410072027470184c50bf6233409387530716224c46c881117620eec50182c5095107de03f8a15141a282c06c85610ace14040c18a7b05d1060e54284af00720ce41df8337144a0e5419587f3069e0d1c1888313076604bc2ac40d99a420b3464a88ad183a2e6c3ba873d17ba1b8403f8a0b142a2a14257864b09a2162c5098e0311aa0e546d78d6f1b0a18dc47281f71be61d442888a4701b207dc5068a1514162a1403f858b072a18dc69082cd192a22b460e8b9b0eea1cf45ee86e11ade361447288d51b5e37cc5238851095e1d442688e030c961e6c0c3818303162bc41398d3516060bf444d8a5504d222ec0d382a90c6a06cc4448a4a81b3302c1a582fb1a6a2c0c17e889b14aa09a406c88bb147e069c6c682a9177a18d448081b31086385470b8965175507de50a8a0b150a01fc2c58395108212bc5068751119a095c0a08753176201fc42088cd0cee1d4c06e8810813b2134480889b177a29546c6809c8397284c7028427039507a61a6833906a60cdc234419b942a2bdc233409d947e027203ec76d00fa066a03fc07f01e628320decafd14aa0e040fb823b037902761c08beb08fe02720e5c76d033709a404ec1a7013901560cd8055055101fe03f8a1481a305cc013409d836618d4154407f894a01fc505809d00721bcc36b8252813b1edc36482e480ff129401c807f013a1bcc36b8252813b01fc41382d110d60b6c168882701a221ac1568a41119a17ec2b085670ae6272c04e855d126221b4437891f122602b204eca85007212942a484c503d203a43e6809d016e1a9c28d840f11b21ad44fd8c1681a301fc413857301a2129439987f50b65034650b851103fe0914152893080ff1b243cd807f0f6e1e3203fcd85115a0b443cd8af1142e0ab46d785731ade34841668c95183a2e6c0e587750f222f743708637104e192c158867505d637cc52382210d9212943a8889b14aa17ec46684fd15f629043bb838b0f5e238c01982d7034e0aa431a81b304d2380c26281e904fa03a403f85988067129430e89c3006624d4068862285d715cc3cd8af1142e0ab4174c9cb0d92209c2fd88cd13ee01741ea85bb178a1bbc0b084a285bb34d43ab40d9915e22ec0d380d90c6a06cc0e08e15085a23ca16dc03904ae1cb41bc87fc85a3284c17d86be858b03741d942b1992a072c3c88bdd05fa34d458142ad8ad618f20fbc89b14aa07dc6c6864b1779046e029811a8557192c5de429f80a6127214bc3b500722cca0f2c40d080503560f2809d01a90a2e36487b7106503ee07d8a16850f0e5c1d8424f849e2852019c31d149617e44488033024d09f62898533054a0eda139c10700660c545d241f588d61662088c7d5183a187c08840e181c207d2088c11112d22ed2132c8c9090d096631b8afc80af015c23a423785661fc2062c0c5077208da128ca15051217d41c386d083c700d43f081e282671fcc099424f898a1aa20e1c8cd038500264e98008849b06cc0e0823b11e5091e70c823b0dfd06f66c6875f14aa0e0451f847f17d606f2121caf30e9224c211ec269036508ee05a8df280170b2c00541cb83961a5211cc7cb046b20ec3e086c68463226c31b422988ee2692111c4cd062d088647383da843731ac50684db0cad) (q (ReplayFast.packedGroup 6 0x3d403f405d807e28340118a0b150a017407a8af7079a008c505802d07a615ac06a87c308de07644138257026a04b4097897f0af209fc29e806f0fb217f424b81f901e207f403940f5804615ac08c820e80e7080c4f0405d8046283454280bb03b2095c2b58b3b0bca12bc1da803911aa01741768625025e0e1a02ec02304ae02ec1da80390c4a0a942218a0d0ad607644138af7064e14644eb8a1301ae15fc4668092807f00fc19e833b0ad603d201fca0d022e282c47483c300ba23a441e887d007e10943f78073142504661da8022822f0ab401140f98872278a067c1db03b211ca065c25702de16140bd40bd802e007400f8066804700d401281690ad6008a026c025020e04140ca853113c500ee0f380250bca129c0a0806f0d8601e450b853d0a1a209c3a0874309f200ac01d841d019e205c13a8a0b07be24241e983090fee014c3fd403b804a095c0378a1700f2209c435850d03b61794464853d054a024c32882910e861d0429884a7009a1fcc09b820d03fa08141e8827509f2009412e89090d22197c01d8399097e2e7203cc4a702821bc4455404d83ce01bc50b883d10d6079c012806f142e20f44eb80bd03ae0a14253875104ba27a42cb85310e2e23243a083df121213e440b876b14160e2c3188379073e16b424d8803097e046a015c4a70282095c0b98945009a00ac4ae80bf1416069436489370f6e0a7a03ac1e71426129c12b8b0b01962cac2b8853d00f100ee07c8437007601d2088c18116d9043e4db89f6820319440f7853d03b61a12004c9850011017e0ed81d900bd03e62d4843681e718cc21e40e78bfe246414086a30d35036e2c4827881af28342a4867a818b052406240cb83ce0b02060ca170e76276c4188144814f029c29f40b9951a1aa2052c1351036038a04cc6c90dae09c203ec4af0072066203ac4a704a5004e294801280e7285401484d0804b016c012406f9612036c4104055835e0704123805480471344011405f891a2832011c06f06fa01cc56a805b02da0f4c50a8025006a000c02f8365141a035446b87430e82076c4668221105601f42c580b9095e053c0a588fb13ae01d42fe846101d61a4425f80990002301c2d385c1100622cc0118a4907522a8c4de84e30b1a28c404f8155035a220c21f82e711162d0a04cca2d01e901d602d8025006a2e242ae87990f4e1e142f9898302cd01ce039833b067a03d202fc05b00fa28542c584af006a009447d83ad07ca0a4c147836b15aa1184075869105f2017c17a81d9070901ce037805b004a01cc01a88fb13ae03140df86a3019501ce03780730f661ed456a4073806a0884037883d075a016c01288fb13ae285450684af0b1601cc08c83e502d6234c149836b056a030407582f9015a071c3d284b111c600f45a1864280e7016c0ec8a15095e009403a807280df01bc04c807d8b1601f2037c37d00de28343d98035014a285406b84af0dc5035e4668a0d0f6600d435689e50602016c50a8025018a17fc25780cb11fa1fd423080eb02f22b14384860301ae1c34103835701f20a944398646819700d402d80250bfe15d423040c5904e233402d80250187055c0ac85948183016c01281bf16921182052c05b0132009401a83ad0a5a2924061891508262d342218293056a2834356846115890266052809900dd029650a807e813300d450689e50602282c41b816d00b60094474807503c217fc3eb817d140901f650a8af7168d01be50a805d8a5201ba02dc05b00ba17d41448a151122233441380cb165a0fbc2ae803d0a7a0a9440c809880b7017403e879d03222854060856b15e61cbc181805b0322285425282a10a4e029412840c1942a01740a48157006a05640878a0d0f3a2bc405a405b9122233441380cb17f216ec0b0805a80fb20fc2f5405d8182209c0c88a1515e6017460a88050fb6289c498856b0336035a02ec19101822bcc46685fb0196209c50a805d0ad616ec0b08b8d0e92189a02ecb8503220df43ea84c7018203cc64a866d183a1cf45ee8d210dc21e742fd852b142a01743b08df318d6283401a8af1119a2e242458a6b104e18dc6b784af01d61a443fa84bf09920714379815b057222845058b9b1b0a1a64472811115de213403e81171816070c0c382430a521ae45c6405d818203cc5068af30e621e7453585fb0a56032c41388cd142a12bc291805d13961d4c5c687f701a6039c59287c502c21e34146830f071a16ec3dd8a39020103065c284c7032228540e580f3043632542b58af30e621cbc1818d2106d2076c6358a0d1b5e00a43ce864b006a0df460e87d50e7a2f7437086370bf6233441380cb0a562c445208b890b7605841958d3514162e6c2458b8d06262c0c10f8217018200d45c687ef104e233457981db0322272c0f18bf910de149c3e480ad069a255a060cdf303d2031425e8d851202380c06040c585422e140c88a15192a159c2b084af018a2bbc088887516a1072e0798a0d0f3a285457880b480eb282c3db8074838b209c46685fb142a12bc1e3821310ce061c374416d8b62282a08cc58b06660eb40e281df01d5045e50a8b8514162e6c2e58bad13ba12d434c8117023209fc4468b5f0d9e2af203ec16d1c06348431b8d6f042a096403e8d851b19071619983e480e7285401a849b073601cc0dfc1ed0069064617d8a168307) (ReplayFast.packedGroup 6 0x12433783d90f5214a4012802d0c1e07644eb802900960a7414a82df074e23242888103099a04a43c480670006011409883090c1211b415b809f027208043e3404b894a2cf2024c529004a00b430781d9005212943a88ad5074e01241ec88e9009601041c3827f0c2e04c414a80c9019a0d74236404b804a14a4016860f03b22c2c0284049804a14a4016860f03b2127c58580508083026c4ff807704b6033407e878c807f36146c6403787b2076406b81f4806700a4268402d805a016a018c99f0c31007637a8beb06ee008a00cc01d00320a54025402b942e0f7c13a40238ee20152003c023104e001c50587b70062285c01b8033167617941da82a50286095c01581db0e762834538853d007e0a341718ab701620f1a01fc0370062285c015873b141a076c01183b5028600cc2f2827f161500ae0158a13095e001c50584c5018d00ae01180370066095c1da81430bca00c450b800714161edc01581410b1202643c481db0e7628345958b0b010a1f740998278806f00dc5098031142e001c505803f0c160b4c40b4037898a00c450b8007141600fc2538037018e06dc40b40378e821c1a018c023005a095c2b5800714161edc41380371612129c29481410dee2cf4152807f00621e2439d89970f1a076c506825f129619343668296806f008c01682570ad614a401b81db11a2012401181db058e0102024c07f0a1d01062fe88270046233429d403b8aaa095c17f8066806f001c50587b7127a1e22018c4510dee076c3c440078046001c50b856b0b1615ac54288d4800f019403780230176209c01f84a7000e0e441cc805d006e0134373825702820de410e816913ae00ec03480730bfa00c413f828d008200ec0ed80cf00ad0106160853d0a1a1c5c32981b712120f1c1ef812f0fee0a0c50e80da8063095c05d80310092069402080f680e7050412b859b0aaa0402034c22d01160402024c257125e012202bc53d004602ec01c808e809b284c034803780ba001c2b28569094e01944138023006e015c17d825702820de401d87f30b1201d40838109020a0e9c03981db009901d6011806500ba0bec1bc87f30b12232401b8a13007e027c003839900ae1b5c4138153008a01d40ed84890d8a278202bc0371426001c247817100ba019401183790fe608dc0f2892a806f01bc2a8802300ca017441380070dce0de43f985891192050412b86d70aca0e642b484a7017600fc04f803b0152201c4618655014a00dc0ed807301fe014c3fd40378282008c05d8827007e027c3d685970f7622ac01b89e10b92015a054c827000e017401d802300ca0de43f9858900021b5c2b283990ad201bc05d803f013e109436280a90256217a054c3ed04f61eec0d8803713c217240544073820e042c1d382c11656133c29e85fd08e20a6420e405d80de283402e86d7017d0176506806f0e76287c01f860d10be01a45094007894e0174039806f094e001a02eca0d0f661cec02e40a5824a047c1334073822a284a032c39f00de209c032886b01d6284a032c023104e01bc1cf8065094e001c1cf81151425001e003869080cb05042538a0d0e76276c342853d14ae02cc03284a70fe61a42032c06513d101be03f80230ad60464107403f807e285c03780d50e8201cc45883c307ed01ce011803f142e035439982570e7628343a1874103b601bc50587b7014a0b8c115813b010a14fc29e80e3004622a446484650b12014c3f9812f00e609e2071c093054a205c59d40a5804600fc50b80d50e66095c39d8a0d0e861d040ed806f14161edc47488170786197421284af076a00e4000855901162c1c08e80a481ab01bc50587b7004623a432e86330d0502a605483a680df00fc50b806f141a0fe45098197017f0aec50b40a9894e04f4054853d00ae106a054c4a708e6284c2318533054a1ec2047c8ab0282129c12b862504fe02a40d281990dae23e2037c06f072200fc50b8023017600e404780bf03b61ccc5838a530c4902fe05d80390d06096c312408f804601bc1cc839f007e0de4047802300de0e7c1bc8257007215942b48391007e285c41e80bb02d226dc5098225046e1fc4352816505ee038a047c141013203c450b87430e821ccc0ed803b0046095c41e88cd01aa02fc29e854f04fe2cac03a8275131a024c14683df16761f8c04740f18046050404c8257007212bc50b883d01761b1447c825300fa060c0238111009611cc509404d94260bdc02680f9029a113a071c26d01c501be03780f081d7131407540f1822a284a037c06f141a00fc00384a70d210356011873304ae1d0c3a081db00760b0405f40078046285c003873304ae1d0c3a081db150a275c41e8171050e174c01d80bf058214f438b83df00462c2c36b8257165609fc2fe8085051a1fcc2c488c9143a0f2205fc7c3102e0e72003c023150a0f4c50b89d7107a02ec34285b90a7a03ac42884a70dee12fc264880118121b143dd87c310162db4311825d00f222ac2aa82c104fe11d4054859308ee001c05983a480df00fc50b87b30e76129c02ec8010d2100fe01f805d0dae1ecc3c6802301e6017457b82ad004501762b58762807f15ac01f805d15ee02fa02ec03f0ad602fc011805d11d21edc037846500a601cc50681d9007e110c2b583cd026a283c1fe40bf88860c9c4eb863a80e705cc05f893680df))) (q (q (ReplayFast.packedGroup 6 0x23a4029802107fe17bc3d08a2b0d26035a028c8c1100e03ac046805100410236012811907fe17bc3d08a2b0d261a5a029c02512f61b2450a88470fd2232450680eb0f661ab440383350b5e1c240298223103901ee01a807b11d200844478a0c80f7284c464882701b100de50a80371419014608c87a28077233c4648050804300b40ec82c71ade361450a8a0b095e0464413802d0a52004c01d8021098a026c11282370165008608c8a15141600b462a8b9b0e8a0b240148639192a2f741be802503b20b1c41388cd0a52041c2fe855d111a22443bf80ff016a222c07e8925123a270401d8099011a095c58680130c6e0f9c2be88e5183a12bc6d78a131c06088401080d1021e2464073800301d2045403d85b50e29043e64a8b9b023200b462a8c0b03060d2c30b80df0ba902ce06a80b3023503fe60e8c95005a315407a82390696223c60540fd895e03f412b80390ce202fc01285fd0116024c3ec82a511b2185c35a89fb070e1f7c5aa40fd805a0764012851f045e00ec5e485fd01261f6459c40eb941a0c04075409584160252075c0250982134a072cbeb0ee2093404f40d9942a0dd426840d19a6a2f02065c98b0aa502d669a88568123315442d80eb047231fc640826b11d6092202fc1b5019500a63ba8846804b00b401280290026285406c4029942a009408c802d023e14a405a8a0d021e31540148847183a0b2c1bf80911c061b243258d3500be209c31b8d851ade37cc6d78c95008e2f7407a80b110ae23940858a4714aa09a407e88bb1a42027c46481b3063a10841f740b58d9228d2048c11f023200b429480251622223c1c48a0b141a043c01b405f942a211c6f981191b5e00a431b8d851ade00b462a8c1d059603fc22c8c9507ce18e45ee857d11ca291c05a8a551136223c07a81a880532854012802d0122047c29484a513f20efc150841d027223c4014802502322854252888501a21e8c5054029872a0dec07280290f42017a08fc257004904761ec88e907d1046e1ac86168233001c50a40ff857e1d1407f8c0a81c3038418541179a6a027208ac4a50ea102660a08098814f095c09d80a70331044641383dd1179043e0ec80bc821718dc60740f99b0a03e2084c8590309041e0a0825714ce251a06dc08b01b5023612b89211246024c4684087810e02340cc41058c6e19d2026cd6f0099012e066804a81ff13a45cd4021814a2ef4010860101d103f64808bbd1b1a28fc2f68beb013a1dc411d81dd013d03ee52a85ed016903e60c7863681ef001c6d740b59be6284c7028427016903d65068c6b0d1503ce42d80ea81e30f64474813081d7325457740e983b219f2071c257026a054206dc22d03dd03660c18820816b1db411e809e803b285400e80b4815700b417d8a16813f02ac04f819e81af234c45f40d581d22852061c14901850346068802480b7016c1a040d38a9219cc50b40cf8a52143450b40c780b60c3205fc26f01b1001602d80048177286c50b40b187ce15f201fc03f0069022660e861f011102ae05582a8815b00d42a5802481571c9c00e86348153276c50b40a5803a06f204ec01d0139028e00e80fa8013002450b409f803a069a04dc01d0d7d025600e83f0811f148450b4081803a06e203fc49f142d01de3038a1680eb020450b4073803a228a037ca57142d01b60818a1680d72b6c50b4069904a285a033c3ed142d01965648a1680bb242450b40598e86285a02bc831142d015647d8a16809f242c50b404d977a00c2024ca170e8620e423940478eea2e6c0bb83fa807f05a401240339056275c36487b712360f1c14583d909ae135421282b70bce13dc385401d803a285200fcad10f2e007a018cd850c6e2ee2014c0a30a49008e2368720802f005c0c9401b87b20f4c45e4017802e006c2cc401f84ee184200ec01d141a049a00ec007005a136c0ec8c551b5e00cc509801f11f63254701802900622e14263864b13ae20f416480471ade031408789b702ba2334588863711ae0f8c0358c6b06fe34d45cd8103183a0f9c42d8bdd0eae34843bf8aef109a240433a8bbd04b229541c0802318aa36bc70187a1088e00fc5908a3f1746361400e402380460e2446689b7107a00b44368869165a0a942fe851108ce23440c5804e804702b44ac80d30bb217f41aa8b2117461be451f8beb0046119c46880ab1729011e0148ad50066284c00f8221107a275c47d80490e861d04023404980b21b1432286830f1225cc50589b304221eec06c80490cde289c409880f11c60f745a18983043215d2024c02d00520764296819d03a620f42c3842b07720f741538aa31619011e014883d0c5a07542578047107a18b401681d908ce05040c6818b0d1e2c52023c5110542091201dc1d9062a0c3c01d4031805a14a40ec801f107a00c40238095128d011e01685290c1e076400f8b0b094a1d445058051070e09fc467849f0c2e09cc1ec82a50822011c4db8093019a07c2018c83d11d222f4466401f8092282c3db8031003e005c012802901161bdc3c6825b028219da018c04914160094026844b006101363d4802d11d2127c294860f00a100c602680290a2200cc5098049141600c44eb805511021edc266806d04120a0430288e90242220a02ac9a10c31013601486d708cd012601486f70091012e06481f08093001c41e80331426) (ReplayFast.packedGroup 6 0xae000802a80cf00040804065800202a202fc001011d0176000807e80b7000403b4055800209d2029c00100e90146000886a809b0004239403d800201ba01bc00100d900d6000806a806300040818a16805f0004034402d800202ea014c00100cd009600085d280430004032401d8002017200ac00107e5004e00080568017000402a400594d2000608c80011622282a000c37d000a00746908119005a31546d78c1d00160b2c0008b850faa192c31c82e100262e6c01480311c0600545068c6900b634d437086dd120221640c2802514aa0e04072804d104e119c1508735111e02ba00ac001023200b462a8c1d05962e143ea8639006e00c4701800b003a3484170864b015a00146d78d85006a00840148a1508ce02fc50a8561005a14b40ec801d05421cd425f8141059e00bc00a832b04c600f446783b91546048a010cd6f004100de64a8bdc806b1b8436e80f8806300a450a84c50d5100a60098001006200a464a8050805300746908005000204640168c55183a0b2c5c287d50c7200d436e8daf005229544118175004900c60008119005a315460e82cb170a1f5431c80351b5e00a452a8005003a34840188d6f109a042a01acc9517b900a600080290dae004c5cd8035142a00a426286d7006e233450a802d03b21524413808106ea22641518b0c806f00b40148827119a134406c8037011900d65068c6900b600d45068052806b04646d7801d0c9600b462a8c1d001634841658b850faa18e417086e1000a1b7407c85ed141a36140568d6f0c6e34d4480804d192a11fc04f81b3065e0ddc37a888f0069014e50a84c5003a00b425282a1017222640ed8b0d11a207540388bda80a3283444780c6806b031c5d140318052285426288a70d660ce406a4029803a34840028119005a315460e82cb00022e143ea8639192a2f7436e864b1b5e34d448088590052009452a4029800228540148a0d017e046401681d9000a00746908d351202192c62a8c1d00160b2c5c287d50c720b8464a82dd17ba1b7442c818502e205cc2578e031b5e17b40728529028200bc02681d5072a0a8403980a3059e158424789a50d6a0c1c0c485808053001400e8d211a6a2404000864b023200b462a8c1d00160b2c5c287d50c720b8464a82dd17ba1b7442c8185142a1b5c0b881731c06004c6d7802514aa0e04072804d072a223c44c8119005a14a4002801d1a4234d4480864b1b5e0ca4018813f174617c40638095161900966c28230804318dc08b40158452068a009c1191621000608c8827000223a446688bc800332540168c55183a0b2c5cd87750c722f740168013142a005408c802d0072095c25788cd004a131404b802109a2093c06a8a0d0b760e2c54680010f66223c5ec81f503b604ec053808700a213842df81ba804b0094509854b1c06007400a864b1a4215b437080051a6a240436e81090c6e285408c82571b5e0084506888f014235bc6c2809c802b00b450a808b0072095c2578029111e0052014c02104a6283454681db11a100560108a0c800b00940168c550052282c5cd8035181600541578053104e001464a837d183a0d2c11c822711d6228402f8257119a030c5ba84f30a7a02f202fcb850c420222002c029173600d460582af005a2854505801d095e31545068c6910b632540488aef000a0d2c4ea8039183a017c0b785150356057a029c029173600d460582af005a0df460e834b00a601ec0148b9b006a302c1be8c1d0696282c016801d0a5a0abc00a8a1518aa067464a8239044e22840e88621053602245128b8480f731a464a809080a731545068c6b09b603ca01ac37d005a31540148b9b192a1dd444780f48053209c08c88e914f1007608c8705005201ec4748a15095e00943f488c91026201c40a880500fa008401a8141003a107c3d083ff0d921e2c0f58052803b23a450580bf005a0764296819d07b2209c0a0801d0542048c2b082cf015e08ac120811d01de038203ec11901be283203dc1190711014e42e85ef15d100a608c88c9104e22f40298035023200b44138221004a12040628029116e2324471836703e62cc42ae853d0bfa17bc0a08911124a16ec06b8147101e20540ed86af03e2053c12d848280a704644138a151192014c26280d912de23a404d80211419014e0148119004a22dc464882714260884029870d0e261c4438783c7166215744e28083159a0f3c407869f039a1aba029c1410232095c0148025116e23244138a1500fa1c6c391871f0e4a0f1c59889c50221014626284af0b2201f40e48192805300b462a805118160afc1648a1500f623a45cd80290c7230c46b7837d183a0d2c3e5831f00a602d464a823480a704640288a1500f623a425780530072008450682530dae026a029c07b023223244138025006a05fc02987f70bde1574438865b0f0e16ec40a850880a7009408c803502fe209c03d88e9141600b40298e0309a2032c506808d006d014e08c8827192a00b450a8025006a05fc618805106fa01ec474805318aa302c15f82c90e962e6c0148639183a0d2c3e5831f06de15f46b781050c6e36bc06585d501a20aac6c280a48137232441385bb100a032a046c23f013501ee08c838880a7302c15f8c1d0d1a00b462a8b850dbe1f2c64a823480a3046446488270d9201ec0288119004a01ec364882707b2)) (q (ReplayFast.packedGroup 5 0x9c01d84a7000e000c01e80310099003e01c838700060bba006c03f015600145098053142a0024000802700760072000c03f001a0002005c03f000a284c0048a15002e0214000803f002e0014509804f0156014c0a0821d142a129c00c8039001600fc0558141043a0014509804f002e006401c8a15004e0374545400b8ab2002c06480f100b900060078011150a21240008a0a803317f450a84a7000e004c464866f005e017c01b88710a6d002e01f8a1500260014509800b000e00ec13f811500f200c40674017807e285400980051426013c01080ab00a6050412b8007020e019c29e822b009200ec01788bd070e007c4748a0a800b00fc50a80ab0046283400b801b004a006431b8d8503ce050410e8d6f044a002460e8c5505960dfc2628d3504ae001c07b80130cca32540238bdd01ea02c442b88e5021603ec00289130052102c2078165159e0acc00e8093117a164c13c8a0b07b22cac05b8042805300fc0a082570026041c06d803b0125009626285ce8037005c0118a0d142a129c009801b0586110c0698717000a144a00dc03f002602ac0118a0d0036285400b81e7000e00ec13f801d1416009405b80f100b5009601f8a150046283411280450fe20e2c0a9401d942a001c0098a42803700fc0a082571616036c0ed8b1a80331314013814d08b6113200bca15098a173c01f80ab004628340298a15098a001c0098025142a131433280ab004628340298063003a250c49d80290f6e282c00b8019004d005e01f80ab004628340298a15098a004c01d801b002d00a601f8a15000e004c00480290e021c240b18113007622e2012c025007622f41ec88e9002e282a012ca15098a129c0558013004e053422d82b308a6110c012871711b9008e50a80150f6613140868ae4803f00fc50a84a50c2e000e01f8023119e285404c8295003e164c009805105420a741528033074e000c02e801b01e223a413f89ff0082224c18c4003807e285414a846d00ae00fc50a8847013202dc0c1802d052a11b409c801f0b260a7415082a50026008c46782d90192012c066803500362cac29e8003008a0124434830500560f1c26681630ba1015e1128a1280a700fc0458b0b020e076c0674023807e285400f829d052a00cc011803f142a007c14a80990066004c02885930072001c5858053039d008e07181830072095c011806106f100ce50a801300a2009e01f85930b0602140998278803f00fc0b9802680132854423400180021edc3648507142a015c3628007001226e402c86db0782171431580ed003e260c0fd8033142d01260008048807f000401f404f8002013a034c0010181) (ReplayFast.packedGroup 2 0x1f80ab0282095c50a84a7000a284c0018a150002002c0028a130282129c0098295007a0152001ca0d00ca00543d980690bba033c3cf807910021ffc0d04001807e02ac0028a1300a628540048001094e009c0068a0b001e00fc00480ab002600340a080051426282c0298a150002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008a040000800800024000000000000240040a4000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008a040000800800024000000000000240040a4000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008a040000800800024000000000000240040a4000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 74, 77, 79, 86, 98, 101, 154, 157, 175, 187, 206, 213, 215, 219, 234, 250] 0x400040008a040000800800024000000000000240040a4000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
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
