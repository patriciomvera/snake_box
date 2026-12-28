import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c631461883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1c22844f891) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e635469893)) (.fork (leaf 0x2022043c841) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62d4598a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be36c6585b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2f45d89b) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1a232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e2444788b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x72064)) (.fork (leaf 0x1ee2dc59837) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21dc39867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x2023846f8a1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1ee35c5b897)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a432849) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c71867)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3646a855)) (.fork (leaf 0x13623445883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc78881)) (.fork (leaf 0x1722d44a835) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1d439865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63cc71873)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba3546685d)) (.fork (leaf 0x13225c4a889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762cc5583b) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc35867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da394668ad)) (.fork (leaf 0x1d22a452889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16228448889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021e42c839) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e22c457891) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d2394718a5)) (.fork (leaf 0x13e26c4781f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1ea3946a8c5)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21a433829) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1c629451883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e636c698c3)) (.fork (leaf 0x110a1f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x110a1f)) (.fork (leaf 0x1e62dc59893) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de37c688cf)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15a2944682d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16e27c4c897) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f62f45d83b) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b43584d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f23a472869)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19e2bc4780f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233c66851)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622bc56891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e639c718c3)) (.fork (leaf 0x14227c4d81f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x17a2ec568ab)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1ac2582b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba3544a855)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x20238460881)) (.fork (leaf 0x1722dc53897) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21d432855) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622bc4782f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b22844c889) (leaf 0x110619430))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x2023f44087d)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3346284d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15e2b45582b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23646a899)) (.fork (leaf 0x16625c49883) (leaf 0x131832))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc4c839) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021fc3783f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622b448831) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1da3a472865)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1be36c6b8d3)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c632c61883)) (.fork (leaf 0xd219c32849) (leaf 0x11a804))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de3a4738e3)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b635c69853)) (.fork (leaf 0x18622c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762dc59893) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1e61dc39853) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1622b45282d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x111195) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b435865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15e27c4788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb215429845) (leaf 0x610a212422843084)) (.fork (leaf 0x16e29c4b837) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1dc39837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ce394718c3)) (.fork (leaf 0x11219b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1da394568a5)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3646a895)) (.fork (leaf 0x19623c45883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e478881)) (.fork (leaf 0x16a2944a835) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc32835) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e634c59873)) (.fork (leaf 0x1622bc5382f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1422644a889) (leaf 0x134838))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f62ec5589b) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1ac3384f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da3345686d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x12e25449883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822e45b839) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e234466891)) (.fork (leaf 0x1021f43a86d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea39471865)) (.fork (leaf 0x17e27c4781f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1a233c668cb)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21e434867) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239c63867)) (.fork (leaf 0x1662ac51883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1aa34c62855)) (.fork (leaf 0x15226444809) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2e45a835) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de3446784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63dc79873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xda19426845)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b633c658c3)) (.fork (leaf 0xda1942682d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1722a453889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1a224447889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x18620c21803)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e234467891)) (.fork (leaf 0x1021e43b869) (leaf 0x128820))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1181e3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d239c72869)) (.fork (leaf 0x10e1a5) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19a2b44888d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x87)) (.fork (leaf 0x16e2cc53897) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1d432835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e29c4782f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b627c4d893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1be33c4f88f)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde19c2782f) (leaf 0x122814))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1762bc5588b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1b23544c859)) (.fork (leaf 0x16a2644a893) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x15a29416825)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b6354698c3)) (.fork (leaf 0x2022043f861) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ea39462865)) (.fork (leaf 0x1822844f899) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ea3cc728e3)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c631c61883)) (.fork (leaf 0xe21a433865) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1822844f821) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x12622c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e62d459893) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e61d439853) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1da2b45582d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d232462889)) (.fork (leaf 0xe21b43584d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c54869)) (.fork (leaf 0x16e2bc548a7) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19e27c4888f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x101153) (leaf 0x79072)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21dc33837) (leaf 0x12781e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1f636c5d89b)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235462895)) (.fork (leaf 0x13623c45883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023f478881)) (.fork (leaf 0x17a2d452895) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1d439835) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622bc5388f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1722644b889) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762cc4d83b) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3945686d)) (.fork (leaf 0x1d22c454889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b235c6a899)) (.fork (leaf 0x1a22c448889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xba1340e80d)) (.fork (leaf 0x1822e45b8a9) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c234466891)) (.fork (leaf 0x102a03) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e22c457831) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da394718a5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13783e))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1de39c678c7)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca354628c3)) (.fork (leaf 0xf21a433849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16629c51883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x15224444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e62ec59893) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be3446784f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1da2f45682d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x133836))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239454869)) (.fork (leaf 0x15229c52889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x14224447889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xea15429815) (leaf 0x12620c09803)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c234467891)) (.fork (leaf 0x104177) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622bc56831) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x14227c4b81f) (leaf 0x13683c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1722dc5a8b3)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ca2b452825) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa3144a855)) (.fork (leaf 0x19a2444688b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x85)) (.fork (leaf 0x1722dc53837) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21d42a835) (leaf 0x12689c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2ac5388f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be35c6789f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1da3345688d)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da3746684d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c678af)) (.fork (leaf 0x1762b45588b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b235464859)) (.fork (leaf 0x1a626c49883) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x7a0d416825)) (.fork (leaf 0x1822e45a8a9) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ae35469893)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239462865)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x1f63cc6d8d3)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a433865) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c71867)) (.fork (leaf 0x14e29451883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e635c69893)) (.fork (leaf 0x18624c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762dc59833) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61cc29833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63d479873)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16e2644b893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f62f45d89b) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba15429845) (leaf 0x640a813024043084)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622bc568a9) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e6394718c3)) (.fork (leaf 0x14227c4d88f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1de39c578a7)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde1b43584b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee39c53867)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b23544a855)) (.fork (leaf 0x19626c45883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x2023c470881)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19e32c4784f)) (.fork (leaf 0xea1cc2a835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1de2fc588af) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b22644a889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2023c440871)) (.fork (leaf 0x1f62ec5583b) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3446684d)) (.fork (leaf 0x1de1bc35867) (leaf 0x121892))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1762bc568ab) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b235c4c859)) (.fork (leaf 0x16625449883) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xba1540e815)) (.fork (leaf 0x1722dc54839) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233448851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x129822))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822c456891) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ca38c62865)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x1ba36c6a8d3)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de39c718c7)) (.fork (leaf 0x1c62cc51883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1922a444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de33c658c7)) (.fork (leaf 0xf21d439855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xde19c27847)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19a32c6288d)) (.fork (leaf 0x10316d) (leaf 0x120810))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1622a452889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x16224446889) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1322240c809)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c48851)) (.fork (leaf 0x1021e434859) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822c457891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x13e26c4b81f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ba354668c5)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b232463889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1171a5) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13e2444788b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x4f01e)) (.fork (leaf 0x16e2cc53837) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1942a835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x105145) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1ea3545a895)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c436869) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c4778e9)) (.fork (leaf 0x15e2ac4582b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f63746d85b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xde19c17827)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b635469893)) (.fork (leaf 0x2022043c871) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762d459893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14227c4c821) (leaf 0x11f637270))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xb0d5a2b2)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 0 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19631c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14227c48821) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b635c698c3)) (.fork (leaf 0x20220430841) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16a2cc51833) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xea1cc29833) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c4688b1)) (.fork (leaf 0x15a2ac4682d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b232462889)) (.fork (leaf 0xe21b435865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c64869)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15e27c4888f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x7506a)) (.fork (leaf 0x17e2dc53897) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21dc39837) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x17e2ec4f89b)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ae324638c3)) (.fork (leaf 0xf21a432829) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee39c71867)) (.fork (leaf 0x16a2a4528a3) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19623445883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023fc60881)) (.fork (leaf 0x1ea2e45a835) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1de37c678cb)) (.fork (leaf 0xfa1d439855) (leaf 0x12581a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63cc69873)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1422644b889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da3346584d)) (.fork (leaf 0xe21bc3584f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da3946686d)) (.fork (leaf 0x1722c454889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1a228448889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722dc5a839) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233464851)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1622bc48831) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1d239471865)) (.fork (leaf 0x17e27c4d81f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1be35c678c7)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21c434867) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1de3a473867)) (.fork (leaf 0x15629c51883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e636c69893)) (.fork (leaf 0x13224444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be3446788f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17a2b44682d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2ec5989b) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x19e3346584b)) (.fork (leaf 0xfa1b43582d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d239464869)) (.fork (leaf 0x16e2bc53827) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x12223c46889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11620c05803)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c64851)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1e639c718a3)) (.fork (leaf 0x14227c4b88f) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x17e2ec578ab)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae31c61847)) (.fork (leaf 0xde1ac2582b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea35462855)) (.fork (leaf 0x15a2444688b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21d432835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1de2c45782f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19a3144684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1762b4558a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16626c49883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x14227c1081f)) (.fork (leaf 0x1f22e45b839) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3a472865)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x138840))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1ee3cc6b8d3)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c32829) (leaf 0xb4561234))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d239c718a7)) (.fork (leaf 0x1101a1) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e635c698c3)) (.fork (leaf 0x14624c41803) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de344678c7)) (.fork (leaf 0x1e61dc39833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63d4798e3)) (.fork (leaf 0x17a2c45688d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f636c6585b)) (.fork (leaf 0x13e2644b893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac3284d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23a472869)) (.fork (leaf 0x16e2bc538a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c63897)) (.fork (leaf 0x19e27c4788b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2402803004003004)) (.fork (leaf 0x1ee2dc53837) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1cc33837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ce394718a3)) (.fork (leaf 0x14227c4d897) (leaf 0x114621440))) (.fork (.fork (leaf 0xda19422825) (leaf 0x17e2dc578a7)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x104169) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3646a855)) (.fork (leaf 0x15626c45883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023e460881)) (.fork (leaf 0x1ea2d452835) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ea1d439865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2c45788f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1722644a889) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x20238440861)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1ac3382f) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15e2b4558a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x13625449883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e234466851)) (.fork (leaf 0x1021f43685d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1622b454831) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1be27c4781f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1b235c6a8d3)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433849) (leaf 0xb8569236))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c53867)) (.fork (leaf 0x1c62ac51883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x19226444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1722d452895) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a233c4784f)) (.fork (leaf 0xf21d439865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xea1942a845)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b633c6588b)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d22a453889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x14224446889) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12222408809)) (.fork (leaf 0x1822e45b8b5) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e234467851)) (.fork (leaf 0x1021e43b859) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622bc54831) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1be27c4d897) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a232463889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x10f1a5) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2b44680d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe615429813) (leaf 0x4e01c)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d42a835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1de2bc5382f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17627c4d88b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1de33c5788f)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x108a0f) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762bc5582b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1be3746d85b)) (.fork (leaf 0x1aa2644a893) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xea1941a825)) (.fork (leaf 0x1f22e45a899) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2022043e879) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762d4598a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1c22844f899) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ee3cc738e3)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a632c61883)) (.fork (leaf 0xf21a433865) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1c22844f821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635c69893)) (.fork (leaf 0x14622c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762dc598a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de344678cb)) (.fork (leaf 0xee1cc29833) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17a2c4568a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f636c6985b)) (.fork (leaf 0x10f195) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2ec5989b) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b234464889)) (.fork (leaf 0xe21b43582d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3646b897)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x108153) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1dc39867) (leaf 0x12789e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e639c728e3)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x17a2d4568a5)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [94, 89, 77] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a432829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ce38c63867)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235462855)) (.fork (leaf 0x15623c45883) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f460881)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be33c6584f)) (.fork (leaf 0xea1cc32855) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1de2c4578a7) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1b22644b889) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62ec5983b) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1a23346284d)) (.fork (leaf 0xfe1bc35867) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d22e454889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b235c6a859)) (.fork (leaf 0x340580a012223846010) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822e45b899) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c234466851)) (.fork (leaf 0x104a07) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822c4568a9) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da39471865)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1ee39c6b8c7)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21a433829) (leaf 0x11b806))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3a473867)) (.fork (leaf 0x1c629c51883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba35469895)) (.fork (leaf 0x19224444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2d459895) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de3446788f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124898))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63dc798e3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x20230440841)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b43282d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1622a453889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x16224447889) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x14620c11803)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c234467851)) (.fork (leaf 0x106a0b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1822c4578a9) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x10d1e3)) (.fork (leaf 0x1be2844f88f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x17e2ec5b8b3)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae33c63847)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239c728a9)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2b44688b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x7)) (.fork (leaf 0x17e2dc59897) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1d432855) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1de2bc558a7) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be35c6785f)) (.fork (leaf 0x17627c4d893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2bc4f88f)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe1bc3382f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1762bc558a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23646a899)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xda19416825)) (.fork (leaf 0x1822e45a899) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae35469853)) (.fork (leaf 0x2022043f879) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x112a23)) (.fork (leaf 0x16e2d459893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1d239452865)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x1d239c728e3)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21a433849) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16629451883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e635c69853)) (.fork (leaf 0x18628c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10ea1b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c6384f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x17a2b45288d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ae2644b893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xea1cc1a833)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b633c668cb)) (.fork (leaf 0x1da1b435865) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1be35c69897)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1dc33837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1e6394718a3)) (.fork (leaf 0x1be2844f89b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1622bc568ab)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde1b43582b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3746a855)) (.fork (leaf 0x1962ac45883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x107151) (leaf 0x2023c460881)) (.fork (leaf 0x1722dc598a7) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ea1d439835) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e2c45782f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be36c6789f)) (.fork (leaf 0x1722844c889) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023e440879)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x15e2b45588b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13625c49883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1f22e45b899) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1e22c456891) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ca38c52865)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x1ea3cc6a8d3)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1aa33462845)) (.fork (leaf 0xe21a432849) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c718a7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba3646a895)) (.fork (leaf 0x11e23445883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722d452835) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21d439835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762cc5589b) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3346588d)) (.fork (leaf 0x10616d) (leaf 0x120890))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1722a452889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1a224446889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x1722dc5a899) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021e434839) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822c457831) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d2394718c5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1da394668c5)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1d232463889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15e2444788b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x5d03a)) (.fork (leaf 0x16e2cc4b837) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d432835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1be35c4f897)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1622b45588d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1aa25449815) (leaf 0x107607262))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1101b9) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e6354698c3)) (.fork (leaf 0x2022043c861) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1822844f891) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb155b2b4)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4460888b4086bb1c2c1a3435b909a204443d434f841e0c2c41388c280d32d041ea83dd00d2102410542df85d60b7a1a6c5390da21a820e4c9510392255a1a3cae90e990cee11187010c4e187a19cc12107f10cde37386ed05c90cbe32686be865b20c44a8432b92b22f9c4ab432595ca23cc4a8431f96022b045338b18863b1dd41854315917e2f94461431193a2274c103430b919e232410743098a72233c43f430792ae2bd424c42e592c20b92181c39706fe0bf619e833f04050bee169893d05cb259410742e18d8611b421f42df85ca080a16dc64d13a6187a16cc6c9179a1b0a16bc0db01ba082a16ac8f111ea081a169c939039624f2168c2c9059f0cd41988202859b01cc05342c985ce097a160c33b0672080a15fc31d063e082a15ecfa31f65092e1258e0c856f092c70542b584963822155c24b1c0d0aa61258e04847708ec69242a78476348a152c23b1a410a8e11d8d1e853f08ec68e4245848a345a14ec2451a290a6e1228d12853309146884295848a343a124c24919f10a2e1248cf68513092467a4287849233ca142c24919e1095612a8c9e8507095464e428184aa326a13fc2551931091e1238c80849b09346384277849a31ba127c24f18c5090e1278c60847f314c11f8243188909d611f8c4084e72cd431b426b966a1612131cb370591014e59b8052807f2ccc01f426185be10fa12fc39106fd09763648bbb0d8d096e32386c684b31b34316869e84af17fc3008b5084a3034459e424b9c020004701424999da088c67742459a16194c686424199f62de467e423d9a4e19c4694423b9a3208b468d400b9946002c129825519aa08ec6488c9f195e002c66b8cb5197d08ee6638cc5190e2dc4644400b84ae096412a8ca104a6324c1288c85049a31dc125823d04820914124823b00163ec47d78c068017002c60a423b8476308a124c249185909161228c3a84830904625423d847a316a125c24b18d109666518cb284af32d4661423f847e30bc1088c30847f08fc6194255992a08a464b4253848e0944641424784a609541238243047e315462b8c4f1886311461f8c33020230c212ac24f18c9094e1268c7284a30944127824b18cd09461268c74849f31740018c5e849b31ac1108c6c849708f41238c58847b090411e8c48848309141208c38848b09241228c2a849309241258faf1f5a3012125c00b1825092611d8c20848f08f41218c46847b090411e8c36848309141208c28848b09141238fad1f56300a123c00b1821091611d8c1e848708f411f8c34847b090411e8c26848309041218fab1f523002121c00b181d090611d8c1c847f08f4612823f04823e9c7d28bfc8483002c605423f8476306211ec23d047e3ea47d38bfe847f002c606423d983608ee59b8c1680172ccc604400980122ecc005423980122ec4005423780122ebc005423580122eb4005423380122eac005400780122e5c0054005800a2d84003422d800a2d7c0034229800a2d740034003800a2d6c003400180022d64001422380022d5c001422180022d54001421180022d4c001420f96722cd45a6420b966e2ccc5a54207966a2ce45a4420396662cdc5a3420180162cc400441ff80162cbc00441fd80162cac00441f580162c8c00441f3963a002a0f7cb17001507b6589800a83bb2bec00541db95f2002a0ecca810015075e53f800a83a7270c00541d19092001a0e7c847000d073642280068397210c00341c9907a001a0e0c83b000d06fe4048002837b201400141bb9006000a0dac801000506ce3fd800a83631fe400541ab8fea002a0d4c667000d069e3328006834b198c00341a38cc2001a0cdc65d000d064632d8006831b196400341898cae001a0c3c655000d061630e800282ff186c00141758c2e000a0b8c6150005059e309800282cb184400141638c1a000a0b0c5b3000d057e2d8800682bb16bc003415b8b5a001a0aac5ab000d054e2d4800682a3169c003414f8b4a001a0a6c5a3000d052e2d08006828b15bc00141418ad6000a09ec565000d04ee2b18006826f158400341318abe001a097c55d000d04ae2ad80068253156400341278aae001a092c555000d048e2a98006822b14b400141138a4a000a081c5210005040628f800281ff001c28e800481f7001c28d800481f3001c28c800481ef001c28b800481df001c28a800481d3001c2898004819b000c28780008197000c28680008193000c2858000818f000c2848000818b000c28380008187000c2828000817f002427f800a8177002427e800a8173002427d800a816b002427c800a8167002427b800a814b137c004409d89ba002204bc2d500090256169800481270b440024091859e0012047c2cd0009023614f800081170a74000408985360002043c299000101a6094800480cf049c002406581f60002031c0f90001018604b800480bf0254002405d8126001202dc09100090166046800480af022c002404f81120012022c0870009010e0348000807b019c000403580c60002017c05d000900ae02d80048053015c0024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x202a2bbc2210af615da27fc6cd09fd01ae110807100d5135e59f87df0a650ec62f783b109ad17be4bd83828bdb0884042806a89eb088426e410b9682102c08543f180120fc216dc22305b510d621a8b4288df11bc00483a909e90fce3f6800914f226f458f40d181a203521b8c37116810f064e983f284530f0459f4099845202622f4c0070ff9178e000880a8baf08d454245d3846e2bfa2e3c005109513b611c84ec8b7b02ac59d45b58f6e2cfa2d9c7b3167d0a8600082a08acf000c2b34233846627121eac3d5168116c611180fc8b5f08b433445ad844201aa057c0af1675029e0538b3a815302a459d40ad815a2cea016c21100590f761ee8b4087b30f645a043d787ae2d021edc3db168104b6116812c887b10f45a14437886e2d0a21dc43b168510e621c8b428b57088c30f4297800e0a5a2d4c43f1685169e11c8b188b4b002458f45a38f722cfa067c0cf167916862f98b3c8b1b08842bb45878bda2cf22c2c5ef1679160e3dd8b3e882b1ed459f440f8f622cfa144c00909e90a062078415169d093e144828119c6339466d8cd9196a2cec0718cc5199632e4651824e85030a0465a8cb91946093a2bfcae70e1613a22bcc39b132a0e022bac835064915ce586837c8ae32cf4146804b019d15be6ad86d51ab9034e0698b3c8a630844428854d0a6115b659d80e10151096e366825a8ad70b640c486d1041d15a64b8897716a1159621e8b428a2b145462844a189423dda2b1c4a11ee90a061408cd08a13142463e45058a0a322a0f4c1e516f607a2190ce71064239ca280c221066a14022b0cda90ec636aa2afcb43089a11b421e455d9d76259c75e455b9b521da46d54385859e0e541c245598fbe150c36441998dc6066410780050415155e6f382531bc915566db8da9172a36aa2a9ce7111a239ca2a0caeb15ca0b14200453d8fbe1ec2299c5bf0f6114be3e187b28a5b04841ff452b85fa1262294c8c3062a20dc1fe45278b02268427ec30b09fa083a292cac1157a2d4221ac43d173e10d2291cb41056612f41ea452192c6257c5a8451f967602bc5b280aa8a3b23cc558451b8b3a0d1a28cc473026a110228bc53710f5094e3f18b3e849316742f642478ca21afa122c111099909061088530847719243ae87508017090428b823b048a093468482490016328c1238cab196a32f2005ccb504a632fc669800b19d5145e11e8d32848335146a18517048234d228bc24d1a0a0a74153828b847a34c2126c28b0a2e0a04669824d04a6330228bcce90502333c6628cc719ce336c5b98cd88503093465a8cbc849f08fc653424d847e091c656423f8502145c28c824d049e145411f45198a1231fa28bc505191914566268551189d144e6f980071be9144671680051c5d143e71d88531c7914362868b3d1dce0ec4774450d9dce26ec774450b96823d1c2278f4885073e4c11c8f9484ab3e6c0048f9c84a7091c65882550a0a094c64842478506142c28482468a171414647450998f22cec03e8c7a8a0f387c41b8e20846336a41188daa8a0b321c2cf8c888a0739ac73f8e811ce239cc7328ba51cb90d8e32887d906c5140603a806a89ff191c36240e7814e02ac01580e7041513f640b888289f7267c4ce8b5089f31d7c3ae830a89ef1b0c0c4813d041d13ce49b8bef127d13c627787770725062635f81890d8513be3bc877b061513ae3f3864b0d7d13a65558bef156509865a1846904c1139e0ce819f0405138e16b8039015113862228451169d137e41a895a89bb067c03544db968211341ea44d98812102c10544d793762cf226acb3d0be205342f641d192b607444a844d38436082a0e9c97512f2083a0d9c1b303a62d42268c6dd16a113360f18b6b03cd113e2278b428217042c1b844bb968610f45d18436896b2d04205810b07b512be107800505ad12ae37786ed16a10d8648983608947215410344a19ee22b2c7b9449d8ed61d945a84497967e1f6c38587b6892b28ec51f8b50892735846bb421f9b52087c6d54491935e2642247c5910ea5122e40b820e890f2b9448588310907256c5df895481ab035459e4481967e19b43dd447f8296083a23ecb4308d2111a23dc83514ea0daa22fcb4308bb11ac223445b92b62f044ac44598d9a19ac310869c875b192c3a6416782ce0eb2229c4351685111e21a8b42885f3d6c11a8f5c83a305440e843ed906a2b941f640d7967a0a3406b442b81ae2cf2214c20f102e2502068cb3d16de034220fcaaf17b62ad220ec381174e0df21cfc39f1685106e74a8ea688333bcc1198ef487eb3df41fa4413861622021fbc905121e0df21e4c3c91f0d0fd61e48f8487e719ac326833a87e32c2456f87e5163d0fbe34d819b0d310f3e57283ce87db0e8c4a843c395e20f0a1f4c66d0fa21b3c36343e38d9e1b4c5a843d3846a0f4a1f0cf2b081a3cb21e9c443080a118423f43d1918a2eec46143cf906a25421e6c87b17d221e21e4cf81046e3e0a1e3c7150e26081a1e1c6510e990e8e48683a287831ed45ed87ba877f058410743b78e221c3c10343b58c96081a1d6c1630d310e8e4858206873f29a421b439d8d7e2f3c3604393919623345a8438782be083a1bcc165040d0dde41688ba86e30f645cd83da83a30744107436b917a2fa445d43698d021a3412e43638e162b9c3a643619222081a1afc23709c5)) (q (ReplayFast.packedGroup 6 0x256a179c2f305da080a3cdc08301311e5645f8be311811e462a288be8f1f14e4534871e8f173c6c1f086571e463ccc39847899db6268476e47859c1e207c708477f8b2a255c0b087528b93101c2e4477d92b605444a8477b8c4216aa3bccae90b3a146c0c687528eef049c3634773841e13f440b876f976a22023b5c54f167919263ae86488ed306ac0f78b5081d7336c66c80eb01e2082a3b3c5ab040d1d9610782e5104e25723b1ceb31d8501b603685ac8eb73b0c76947458b36081a3a1c4690b510b1e16382a0825704ac09185848e83209c4ad81cf11891cee39d873f85ca255a39ec30b041e209c462473b9782165438b4739872a0dfa097c699025e1a7a39bcbc70d351cd67898f231e651cce1d5837c8e63197c28683c90c0e0a2c1fa829c8b9310145a7413b825204ec2c2431386260c5c1be44a189421722397c75f041d1cae32983f88e4f0e0c5d0837e8e4719ac33782068e4336246ce468f8d1e2d0a38fc87d17ba21fa38ec57d0b191c6e2a7847a870f2cf42ce895703920e1c2d047198ebe1d4a382cb3d136a1c1238bc2e5041e209c4ad4705967a16742a78586848314d412044298c8a1d743aa4191835206443aa413190f604c444142fb85f60b942c084288e070b941078817127d12ee5a1844d0975146622685188e0316642c6446388c61bd622185a88dcb19442ce8af10e9912fe25f8b408dbf1f0c24041b7837206dc33f46498c921d5222ec13508b903d638a86a70d4a0f1a079c0f501e62d3a36dc67b081d16d62078bd10b691af60d781ad0cfd1ae633c8677040d1ade33d84368d6b04e410146b194de1b4c36146a9917622fc0e084f68d4f19d433982068d4b14dc12046a3823a16c234ac20f061620a446246938f8619c42c1469188961a3a2c5c58b0aed1a3e21b8b850b5109e613c828f169d1a363e987c104511a2e0dc81b704051a1e59d826900e2029a342c4a709311a0e019814700591a062db858c8cff0bdc17c82028cfb265449c4669967e19b43e185a2863f112c1304239933608e43e6831e8ccf2cec0578b6d0151199603c85bc8cc73c3479042b59e023b7c15a46619d7e3b3231ece9b1d6118e674d8eac8c1739dc74646059c9a3982289ce4d1ccd143e289850e8c0336bc6e245f59b5e372a2f9c52f1b3117c66c28d988aaf36146cf429f853e35da11ec23d1aa1144669c8d508a0f08f46a542a99a72352a14dc27f0aae39e213fc27f0a22398a13fc50704fe0a6c1548e168a0f141c727427f8be209fc3028ddc8be317bc3008dc68bdf16242fa8db08b1314bc2f98d9a8a5f14bc2f88d868a5f0a7c2f78d78853f0a5414f8d62852b08f414a8d4c847b0a1411e8d3a89c72cfc0a4852e8333007400d84e31675065e36d81970331142e59f86790fbe16ec3d844e58fde18f2250caf70b110af6588860a85772c3c31c427589ca0aea020c4e5008108fe11f8ccb04ea142c6704285847e0a1415e8ccc885f10bc25045158a2a1282306c42f0c19197e28a860c8cbb3ca479c465b9e4e3ce232ccf291e6d195e7938f368cab3c1c78c46419e0e3c5a31bced70a0918d675c8ec88c673adc76446319d723b1a317ceb71d8d18ae74a8ea88c533a5c75346259cda3a0a30fce6f1d0518767378e848c370aac72c424b9ba2092a30ccdd30495185e6d38dba8c2b36946dd46139b4e36f2308cd7f1b21002e0058d6e854f002c6b6423f854e08fc65442a7994a32ea12acf8b04a90a767c4825485173e247c7424d849a355213bc24d1aa5002e126800b1ab1093e13b8d3c849b184414582a7053a093c1268d068c2309dc6a0460f84ee34fa12acf8d04a90f267bf83c889433dbc250460d9eda12822b1cf6b0ac5181e7b48562885f3d1421745159e8610ba286cf3f0a29142679e85088a0b3b9428242b79dc60ada20ccee108321434776441988323be22abce5f0a23141c72542ab9c3a0aaa152ce1b05490a8e70c82a28a1f385414d45078552143c2888e130a0e388a288c5111c61143e2878e3e8497378c12542999bc20a62143cddf050d144e6ed827e8553181415485131bb2155c6f445138a2637da302cdc30c0336b42facd970be7360c2f8cd750bdf357c14fcd49052b08f469b428599be09d211ec50b047a0a7c14a8cff19ba0a1211ec23d1a55142e66482bd994a32da121cc3f04850a0e61e824284ab0af412a82831f31095612a8fa0857b0af428582831f2d142e12a8f9e885f10bc7ac850b1e9d10be2178f628a2b14547ab850b1e9914562178f608a1314247aa850b1e9514262178f5e8a0b14142868ef08a0b106477e42b7856e143477742b788323bea15ac2b50a1a3baa15ac4191ded0aae15582b50a0e38aa15ac5111c710aae2878e46854b0a9415585071c510aae2888e36854b143c72242a385460a942838e26854b144471a42a38a1e390a14dc29b0546141c71242a38a2238ca14dc50f1c81092e125829b0aae37c214dc5131bfd0a6615b82990aae37ba14cc5131bf90a1e15a82870aae37b2143c5131bf509fe155827f0aae37aa13fc5131bf109de13b82a5049e340c14d4277847a34ba13ac27505460a641438d0084eb08f4696424384fe14142848277048609d428a451d9ea211b47a944d192c6257c26882e489bb12a425f851c8237088404284dc81fb088c0a1811b01f915ee0008859105e) (q (ReplayFast.packedGroup 6 0x21343d1445d88ba2d0a483c6df167d1a3637e857d0d011a0e3468b3e85d70bac341469196860b9c348443f88da10fa296c4cb0a590bbe17788148063012c01845b9920e16e2298c5370a6116d62da8b3e863f0c7c5a1426b80fa09aa288c5ef0a2119963328b3a928f2b24558494595d22ac249bc44b086d249676982b6923f153c35f491b91ea1664195491991e62ba44ab46c98da21b12092c137024a1b2248bc63f0ef50e261d5838882672cf40698b6701a9015e3078640806304cc0184045808a015c0f24915967601dc28f41959d8201864378ecf083101766ad81951ab9016e02d806103c9016602c805d03c91ff636887fc8e0f1c2438382069227008400f801909a61e6a488c021003e03ac59d490d9d661d6e3ad82b68cc339c45d28e72856b198415a4909967e19b43ec85a28947215c25148bf8a9e22fa480cb3d135e161a3b8c5950ee21d463a98bcb0ea10fee205811907f502b60568b3a91fb36542b08d9d1b6523e625e807b03d50a1659d8cb505091cd6286818b90da1cd20b5c037031605aa3cdc2d70f35134e10c84d291e30ccc256849881230fe404883fe91db16843d283868e23166c388834691cb2d0425e82b100d10a0606f80e105020b5a3ffc4490ffd15566dc85551b2a3672337c4f90f56083a298c66f0a610efe3d28753077e25523fdc3110ff5238e4b3835e91c321b478948df88d60fe246dc46b07fd23662e185c1040d07060e083d08cfb01ec03e867c91af167c4a846a382861a8a45ecb3f0b86031c06188bd167d23563ed874c80930124068407d80fa2cea45ec7c30d4e16ca459c03910850f962d883e507b50d8e2cf8362831b063436248319062178a458c105115309a40f0489b82120f52194c329169d226613781e09123167c06a488b967e094c38585b489bf26a426f4833906220cc20047f58fea2cfa3fdcae5156d1eb62df87ad16751fd63ec8668809f094402780ce8e03154c73d41cf910604c40e7820e8b7316e438047d78fae1fea033c1e100ce07923f7c0df01c22d3a291cb410896148a142c23f050a2074662478b895209623c4c2cf0e71152e2dd86750a961a92032c06507f1147653788cd0f290a0e5a082830fe9141e28e8d470fde32d4283856f09251cc6141878a8c6f0a0c398451585061452307c7890c6d0ad677f878905691426141850888331e2420c45ef8a3a183a287c7850a1d0a8e3c282a28487147412185ef1b950a963c282a48c371e1430d42778a3a09da127c51d049d08f6121851d0479093628e824c84ff14743c2824304fd17ce28e82430be5162628e82430b110a6e121851d0f0a0a6c7464885848614742834873848614742f78dc4853f1474121829e852b14741218294850b14741218284847f1474121823e8a5f1474121852f1b3d184600586108cbf0a0c32f442f850610ba306c2830c191436141850c8cab3bfc32a46419dfe190215bc789056d14163c48ed90a0921be77f8f0290db3bfc782486b899e119c1d782910511219e08f85b08a7b14f459f482f840e219c4088938815b02b45b185bc8f4720bc3d1486992762f7449e486791fe24041034865968611cc0a3844685d336a41178daa85c70b8c174820290bf1c2c5748aaa8f6316544aa4497967e1c2c59f84970fb62f443d8485d8fbe1b22411c20f10460742425c965029a255a424c2430a3a0a542b78492908f26a44c8484580f601f449c4843967602a45b580ac882b2cfc20a85a30b760f1a190c3211cca3924728465d85063c943f9865d0c1a143412ac3c90c0e0fd412a474f8e9e2f543a64841909a2144103483d80f62cea153c9b713521072005c51d054e21046a3883f107a002a420c277001520fe0c78d348a3b33ec0888cfc850714745a14243848614ec14142559f22095241ec24f049920ee2348440907311a41fc4825904a178a40eccdb01c633623d0c9950f4107060e781c112b500c6018802c8e33049c09b85848b43168409285868b23164438c481b88d6110240cc835145d113e2278b40855b0ab440ac2c50541204e0e781c112a917ee25585668937126c24c45f98bf617e45a8480f889a10da406c6cd0c8a1b22405c6cd1013191412e477386161dca403cae70c911dbe3b78882900b2b943e64803919e1e3a12cc4cb09310206366862d04b22ed4350406d810201b2400c0f109b11ffe2218b4e82bb053c0ae85848ffb1b34107474192a21d044ad8151041d1fee36786c28ff32ba43fbc59d12a11fd6792865d0e621fce1f08f3282a7054c0a585848fe33c7c79744f99b521db46d544b7896e13b2247ceaf1d810a5e18584f9091d08fe65a823e832714ec05340ed832603b414b47ef850614ec12147eb86161c7a3f4ce511cc91bae6ad86eb1ab91f962de802b014d063e6ad818f1ab91f361728483065620ac3e647e385ca120a3e6c593041d0fee1fd8b9d07fd1f2e4b2859312ad1f267878f1e8f7f1dc410747bd80ee136215cc81f16660ae2112c077044a07a23bbc2470ca21dda371cd5b0dc635723ddc07103d11ee66c08d888f6f191436381a50ead1ed63228755034a1b1a3d9c10f03c11ebe25484988f5b037459e47ab9b521dc46d541d39d76074c75e416182c2055449e47a7821e0f6a3d2c753031a1d320adc94102b624e23d1c8110bc51e8640f81308f3f22c4537879d8a42) (ReplayFast.packedGroup 6 0xada559c175037a253a518ce7d14612aa616b81328e6323843984a9f9ca22a0a549c5611b652a3e663823e94ef336c66c8a7701d50f765a083dd16ee0f5a4f0c9e10505185e4a786168d1b165c3464a878a8e159a542c28d019d14ce3ed853291bb106479148d39ce239cc46e88d28e031c045184a839cca29ea540ca1b043e36ca53fcdcd0531079e08781e694fb35943974197832e357253dce7b146129de11685fc94d30aa42494a65835a06bc1014425884a3cb2531c4931b1529863ef891e91cf124c2f846419ce239cc32088e716a1158e28483f58ac60fd252fce531cc929762f8860094b301847288ec11cca3abc52bce7b14623a7a52ac12d000a19ba50dcd8b1b2a23f46ce8a1a94a73abc0ca4a519b920a1a213c4931b163672037c06f0b590956492865711c23c8c799850d04a9109621284270415293e172873d041e0c2c5f188170b8d29363ec880a8f7b210c59d80370f7a02b2525cae90e750bae02582ea8b1716dc2c544ef84fa094218ec4ef063929263f780d691372d04254889a948f081c522c5990d190a6e14d8b4094871c0c5de82fa89db0e642764a4187322d3a305c6050c1528fe4b288688987130c5a04a3b8fc2169251cc1110d4128de56c8ab4946b04242d845ab8c9616aa505ca0b1681265e4da8996946720ac2414a158c5a1a823d8c9650f6125c66a38970871b0e9c1c6838092e322144b84a0f91de1cea4b8c56f092508ae4dc85a4831b06940c64105820a25c2096cda9045636aa08cc1190259130e0878a0e82c30b4c0b0820e8937130c24d48d391a6083a509c835136a1674578894c8c0f181c1fa4a0f897e0f52029c55100a5062e5098a1503150a0e50a82828cbb285432e45079946283c2834849941e328c4244731942a1cc2305ca130c15090e6518a0f048518ae509862a8837284c20d423d994608f22f9cca3141e17ca2c4cca3141e1622442cca3110921ce6518a0f10e50a7e6518a0f053d0a566518294847f328c11f4493941e124a297ca0f194614ba308ca0f0c21002e507800b1afe364a1e4ca1507910fd650a83f49463284c7484a2d941e35f2397ca0f1af513c65098e92863b13c418e83928c1b1d74397429b821e12a41ea427f941e284c651827f0c16198414d4255942a183412a4a23843e365250dcdb51b0217c250cc227169d17d62fa8286938b04244e24a178a72083a330c6611cb928567bc8af51ef5284e74388f71d1128466d18554845f2cf426c804f074e0ebc2e4422b845e08ac1054a0f9ae235cc386c70d167d282e1ee8b7b07b1281e78f8ec113c12816137822894071f7c20a47359d861cd242dc8e11e45216642c885b040d1ad609f86b48c0318042874a01820e0dc24ffc54d118120a641488c083cf12a40f349fd89521e9a4fdcbdb167d27e61d5838093ef328c59e8cc7103a0a524a9c95517e2254a1a0c34106f927d62cf80ce93e7042407e428599460a124ddcd8b1b3a26ea4f8c54f136a231a4f7c86f1cd11cd649287348f4f2d0422687a68dfb0e541c146fb8df61bf410349ed87020df44d0890f128110e622a843893d7050c0a382fc93d30e941c7838093cf04fc09c82fc8dcb1f9c37249e59682082c158806893c70a1c6d98dc893c301847874785820e0f52143c785050d143e3c2850e85331e1414c46198f0a1862125c785049509fe3c2827e85371e1414d49df959224e24eecb410406041c5a084d906e100b6025802c8ccf2cec01b86668877113421d49db8242100a31bcac911e62aba314c2f108e6114a0c5ce511cd6140c30e8e930c523a8c3178eb300ae3b0c32b8925031618da4e7cb0d120a2aaa4e6cb41021a102c1ed47b99b6e15542b087b89397000c26c49c98e162c245718ab0938f0c2c27e85390e3d271625e81e08d93151c36449c395e2166c4a647b78c8e1b5c36347b58f6e2f043da46f19ab61bc46ae49c1904e258422d49bf8a9e1f7c0c448dd9ce2237473949bb843e36ca382c7050fce2cf236fc6f3167e1f643fa8bc50dbd26c600b801105f926ae4b2814b12ad11f65a18743170211f2388c2530e21268e3508bb50d3d266e07b80fb0e0520e616d88390b55265e3e5871693271f043e38b509323151c36886c29113222427b49878b1e09124bec59f064921b6172886d0b2a0caa4bdc5990b0d256659f870b12b1244e03b89129073194c41c48df8242237a2c7c21d042e2d3a2bbc58f0aed245659d80db122911e632785aa867311e419c458d925216324bcc90f15551e166eb826f1ba909363c2824d12ee353a126c24d1ad125de6ad8d5d1712351a4bac3330e7117f62fe8603041d25c60ce886692df01ec13481e11716077a4accb3f0fb219ec20742cd96760b34101433989960ce24a7c5b70b76081a4a6c95117d6254a02dc98b10a60dfa02cc05900b6011404c48fb9d663c8c761892511c10cb6485832c91d71574760486d85ca083c415895a8c2f1f6c20746138c2e184c6d48dab1b422e546ca4655932a23ec4c846419ce223ac739460f8c1e1952282c5050ca90a8e2828640850f0a1c151427784ee35a23c2c24d1ad519564368654883321b478a42ab88323afc76842a5854a1e141558e5a92970a9472b486f854a395220cc41910dd0ade76a82b684df09bc59d479b80421e6a156c2ed06620ab2032c43300c9252653d85a88f47)))) (q (q (ReplayFast.packedGroup 6 0x19e098806685ff2cdc1a141e3967a11cc1d58051060208cc41b87b1061608b444a82d711222532033cb3d04ea04f45a0847303c6019c59d42758756098417f838080cf11cc59e83ab00a20c04479873313f202241a982b904ea0d141a18071007a010c09982d70142019a0f1c3c50b5104c65a0831f167611cc5ae8b410a3204c4574870b0fb61de447985a907760f2c1e28b6506fa0224597822100e2010c44c884111aa194c29f816307fa04bc41b87e282632d0418f8b41167611cc574870b0fb616743a9877911e616a45ae83bb07960f145b2847316ba207c1be8089165e15e403880430ede04c40f188130f7d2d963858ae911aa194c47989b707561fe409d883707f92d8e474887891db26dc1d588ec82b7207c1be835302b510ee09a843a8fe33c6c1f087f08ba7174c5a84b618ce2114a5afc6710c512d7622785a894330bec1728a188d271bcc3ed8692948f0b545234b5b8de61f6c2c146ef828e1bba5a3c81f08e616a4597844f010e2d1a3abca2d1d3e187427886311d663abc02b875696b31f0c44c4b5784ca02ba374c6e90a412d5613287fe96a7264c3e785a2969b3cec2864b4b822e236a5a4c4ab0d352d1e18d884f11a2220a01fc53b007d2aa60d7806a8f4323bc59e898d130a1e844ad894d05ca167c1168aa88e670bc439942cb84ea0b2a09dc59d15e225443ed87a50a7e04ec43641bb82561c6434e413b8a7204ec2d0871f0376253a393c9570f4a0b94393853902760e6c43c405980ee016221cc13508712d1613780a69673212450d4b3784ea0d1237dc7c30df616ca59ac5110ade29f2124c7db04912cce188883095832cf41808ac0946b050c0d6811d14691dee41b89508603023c049831a83d709940f5421984320c02321c6430ef52cc63388446965f11cc43286ef088d21ce59e8147028621cc101413d827a2cea596c3ab06f91bbe0a1820286030434266413d96820bc4239813d13d6111a09ec4a90e1604f44ca8b0d05e2207c23984470b52219434881430ce2113c22484430a662cf41d5838900a20e3c42788830466021c10181af0932130426384ee846701441d588d1063504f61788473027a27ac223413d85e223cc40f847306fa26dc1d58b3d027a2ba4385859d0fb61e943e581c9041e14e409d87270602268443c844f0b5104f60d084cb0f5e2d0209bc6ef095604dc09e852104652cae37f87c316511e8e4e887a2955b2ac45fd8aac965316cc5e185a2964f36cc14c453f95e214fa56fc86f15bd2c963468cc696471fbc5a7827d01b111b62368b4296432cec65a89f6963f39fc27845f38a1e17cc2b08600963b213c4478882963739742a9860a96331eac1748196962f0e5c1bf4b15871e0e9c1c1456d871e15b21c8c2cf07211b8617286e10a41186633f843685db0bb430c49f58df218da480c2f7086d1dae3b589008f8b19bc001812c82b715e40ad44ed96061f142d144b9897213b23a7c95717c625520c0c18113ea1d3a589c59f02652c462cf80ce95f70c2c57d44298fb21bcc2144b0f90a610da275cb3d0a9e26d4580870509d6253a585c5970b0d2c1e0d088f08e3726d438d4b058ac217d226ac54f09a92c063ef86770d72253c4bd4a3f8b0228fa0aac59512ca05543a9415b82b6073c4a044918b7e124257fcec1056d1afe3ef86be95fb252c7344afb8a8e2302214c6450eba10a257cc30b0e7a151c3ca4ad5834a083a3b3c6b90ecd12962528ad495ef19443bb86c70dae083a082c1390209091e35c82070a9a1f641234af38b7e245459e49e18de61834396429d8ca60852145c28b053923f659f86f30fb2160a3abcec3124a2782214c757178210a236cc8fd14a117f666d85fd19b11b5e36b86d916a12bb65408a5095d72f8c3d84ae3847e0aa256fce6915b339fc4f64ad786660e461c8837e95ab127c3f740f399b603cc66c4a819b0236242ab8a8095a73ad476144fb8f2a048c38f423389f608ca568c5130aa629ea287cd810b121804511850e94332ef449f426784ce1722503cda91b5608c450c4197832e356a315ca071e5d186619e8814854b1864152424b84960a9230dc6190c350f26125861a85170f2414544f189e218aa516c4f11d4927b62788ea284ef09dc516424d849a28b214ccdcf05311cbe6b3872e916f10744f6479f94f222dc3cf42e1889e0b8230bc617167d02ae13780aa8a6714cc59f499b81fe266a3a1c743168518a63148b428f37007c3cd48e580420074472481b826a113440d49fd93fa2d0248bc66b122d1b7e36f8b3e8a9721442a54263906e098a139c11104e526ee4dd8a1a93c3238476089e0959f044423c47359d661cd2566c42108460b5a565c3330df91ede4ca884689df2cf43f784ef169d0f0e384859b0fb20f0a024cb3d01ba0122327c7d10f6d14fe32788d483c306bc03881e0848314fc12045ed80e217b2563c2e510d12b16038889891ab167446a4ac39d863aac7594ac185ae0942439c085019d046e03a811a8e3b1f6c2d0407f8b361c72037c07f00dd143e439850e884b1094795425580ae3b0c12a4a3b9b7e29423a7caf10fb21d3a463caed14751d6e75a875a850f3aac757425f8666097a121c243050d05560aa88688fdb233c2a388c68f6712a43d9422b8fda08aa55cc4930aad1afe2a486be956b2bc42ce87e70e9f19443a7448f891e) (q (ReplayFast.packedGroup 6 0x3cec76589e90886056c22481e302420f8478d81351a6a093c126800b1b7e11cc1788b310d261f6c6c082291b1a32d41378613050a0f2459a8d891b46155453f886f031629445408849198a01441d580ed11b613141098b2282ab0bc44328473088e050c16781351662243c46a86930fb605d43bc815503f6204440b89d5041e275c29c82bb04e60b1a076c40907720ef407642c78da21a720fdc47305e22cc4341890f0fb616743bc88ed0af222dc29082e50a722d8a0f5c1b908e60bc459880350d0604ec4878bdb16122c0c574859d155e2aec4da839312a224644508043923a11ba01ac1b905e204ec2398447026a16a40f08b31121e2c345ed8b0916061e643c689e9196a07ec54b8b41006a2d0423982f11662243c000808b129e05d40b2851b025e019c46f83b9077a167413087590eba265a01acb2f008600d4163815b136a07aa163c51b15660b1a0fdc2f113d211cc4878ecb168207ec66283ab0bca17742bc83a5106e1fe21d2cae904662abc4a68957114211ba0fdc473121e0bc42d48865088e050c7858449088639246df81351a6a0b3c74c8f3b03f620dc0458b2f008600d4163815b074907ee1f0824f049a002c1428b351b1e184c1e48f1b0aba3aac7b28ae90c6e36046c48da30aaa29fc437818b14a22a044248cdb19b224442e785cb1096180c07884d90392083c033877883c7048466d8cd9122203cc07884d903c507ae2ce8449129a20dc03388df07720ef42e481fb03d511be491876e874b2ba44fa8aaf090612fc4b3858f039e101c262835e858f1de457482cb090504ee59d8b0d0e662cf423982f1058e2d0434881e106fa0ea41d289b711e62f6c01e84e3152e11bc09d84731662145c23985a90892110c3e1858f09e9145e3ef822888df2c34178847316621ccc59e8815165e145c1788b0d06fa26dc3998b3d17b61e0c3fc859d00e220dc23788ec8a2f1f7c11444e383722c343998b3d08e60bc41638b410d2216a4224844303c20df41d483a5136e23cc5ed84e315ca04ec31b858f08e62cc427a87df0451138e1638b0d05e211cc5988733167a145c0dc82f108e62d0434881e1161a2f6c3c184e28a2f1f7c11444f590ca00f413782ef165e139c3dd432d95920bea163c1b9161a0bc42398447026a2d04348886503c22cc41be83a9074a26dc3998b3d11e62f6c5848b03007a16dc3cc85bb0f1a0b1c1888815165e1fe42ce8919106e0b2c3bc84e711be084c03542c78e662cf423985a90892110c223813510ca2cc41be89b711e600f42718ae502762abc31b84bf0b1e0cb400082c7129e256c32182ca865b2cbc273806b048a167c097832d0f9a190c4a744e386fa26dc479803d102a2cbc3998b3d15d21fe42ce8aaf106e2464491807108de1c9a24dc4c507fd11be27a821311bd06e60dc8b0c8597258c16541b985e206e419e833f165d101657887b0837306e43998b3c83c3113c2d441b9967606e41788473166210141788473088e27ac1be826f0f862d0434884a905e211cc22389eb0b52113c432803d05da2cbc53281e104b20ef45b244058fbe08a219cc49b0ffd06e63c687a90f322a8c54c8bdb16122c0c17884730b52111c227813513d615cc39989b7168206e429c869b0b3a1c620dcc03d0f960bc4239844713d604d42d4844f05da2cbc19c83ef0ef2132c0dc87ae867316743fc8919106e258c16583390ef10fbe1728a33041d0f2e38388d4807b0bc401e43c58dfe2b24556405989a60164105434595ca13a21a1c19d13e5026603b8098860b080c27389f2860315fc4e989d1129e125a01ec66d00790bfe385894484c308140fd84cc8263267c098403d807a0c1413042cb92be0b9429c8b4885731bfc4a3428f85960ae213cc53707dd095672885031cd627b430e8eb309e218d412a41df8b320c42076c407080a102c2e4858f04f2077c03b80ed041509d6447876e83c7131446d413d812a023c033403d807a2cea098cb03157e169a01ec03d027a04c40f18b3d132a04f4479881f08e62d7413a8b410b520eec2218449051e2b9417f8051132a0c4411083ab168d0bfe4e787130e2a0f1c2518830851f11cc59e805100ce048404388db165e13142678085149104c601e813d11e611cc0988b3d00a20a3439983ab0602033c04483530572021417f427590ae145a0f1cb0d0b7e26b432a885710aa0f1c23984470b52219427185b316820eec1e583c504ea26b447980870a82019c27481e3156109d659784e71589078e18885b91252246a0e7cb4f0b1e09940f24131839e00f409e88f308e61c2c5748ab1097e2d042d483bb079604c20e7c03d08e616a409e89fb16820f141dd83cb026106fe1a9873882b7133c147846e826323cc2398131136a1fe2098c83700ce2ba44ed8a27040a07ec31b84cc80cf04841fe403d968211cc01e8b990b5100f659d847315d200f45ae899500ce23cc586881f026200f403383ab167904c658e87b1167a0144180881f132a2c743d0888b019e2b042cf822d12a625344c081ce80cf1c2c5868532807b019c01e813d00ce2ba4385863708e623cc56484470b52113c3ed877911aa1a4c0ba8b41129e2cec34883bb037e2d940ad403d967a09d457488f3167611cc59e83ab00a20c0422381430b52113c432881f0e6615e43c48089165e00f409981e305ae21e411685391431) (ReplayFast.packedGroup 6 0x274c4e88cb5167a2cec40e8849150229444a5844b1c92394428186110c260a94735861d09e21124221844f0be223647658f0b1d56157431780570011018623985a8801306e457380350e162d0426e8473167a20d42bf89d313a223647658b3b1b7e10ec79d8f0b0756014401e8a2900120b0c1f583d7021a0b5c128813304a6167c1a34009837223cc01a82ff0aba3aac0988e490e162cf41d580511eca2d04239831b0466095474c89ed1d663b0c49288e10cba3c3c0308ec11d5e3a7c5688601025a002405a82931662033c0c5859f0f020d1a04ccd8103c6331c11f85ef049a36346ca8da10c22184c5a08473087634d46df8b350f7229fc1528b3b08e616a45a0844b1c9221bc3148b41089611240dc88f3006a0bfc25f8ae91b7e11cc21d8f3b07c23c6c59e83ab00a23d9401e8147028605cc41b82c303f226144a8859f0132033a0fcc143028e06e401a8f0b1eca08120b9cb3d075615e47858ae91e360144102898d130a200c0fc873b0b3e08b406780d5052605cc14083fc84ab24ac499892f0ede2284453845a825b04b4503409985260262102ce490aba3aac59e881d198e08fc69a8b351d961e2474c825514a2286c65a884883f32ba4119876f12462554457891883c7078c314412d864604b20f1c70b037200f459d838711e600d43388b2904de050c0a385bf1d963d945a0847306020bfc574859d097e04840f18473136e1fe441b806711be09841de85a883c70e1474c81f903c6139c102808b07f1078e10c81e3198a01442f287f912ae20dc4b3891d12460c6c119891311420afc3b741e39676056c7858cb503c507e60a382ef0dde139c038806b03f207a21a2c3110689078e79d83e11e36360414285ef049a363409a8d35166a36246d185550c22184c6df8a7f054a11cc2d4831f0886112472481e310de2124576835c870f00d43388b290f821f1c5e181b911e6217c17f87790a362ba455d81750c2e06f424187f912be0b944dc85df0b9e2d4429c88e90bf50d76755855d04a90c1e08484cc83731c2c0dc8b3a814b037c07082d7021a0f541eb84230ffd0276183820281332cf4067813304fa038406e82d7021a0f541eb87ff0846029404e842105ae02641054329959e0f5a193c31108f10c1e532806e85db18b44f041b988e6114c0dc8b41007a2cf40a1814713d60e241cc838f09520eac028847305da299429584c709821bd427741b9806a06e42df89ad109e19520dcc4730372114a0ddc835064906e601a8327167a125c2398b5d006a2d7c194832713d60df44db8b3d17862cec01e8b410f8623cc25489eb028e14645af88150dde299403581b904b2167c0888779060e06ec1724329864e2ca459e432793d61cca15dc2fd165907ae4d681ea850709945a74231883618ba0fdc293051107ae2d08386825b36a46d58231025a089c193832882631f1c09841df8dd61bc410741b9958a2cea0aac7cf0a4104ee3fe86ca81db08cc453871e806b00d459d4097850a2cd201ac1b90276243c58682f108e62cc40f085a910ca111c6df813502860b3c01a8ae516821a4422184491c9203b404b803501da20d44da854b03be0c9204bcb3d00a20eac41a857913d20554024828d019e013c439859f01160c944aa831b114e25944e3822d0416025c59e83ab00a211cc0ad89db098a13ba0aacd35049e09340058cc7047e2cd46c7861307922cf440e8a8b1e162b942ae8e991d563cec5868ecb16122c0c7b28d951b421ee453f886f02aa331c11f8b35049e09346c78d951b421ee453f886f0016184c1e48b3d103a3cec5868ecb1eca1f0c3c18cb51b02212454085f114a239442818e6b13da1874759841b0c6a3b0c02b892511c20a0c78780611d823abc74f8ad10c02281c14980cf0b3e28a41ae4155996a21244dd8a511ca2140c73589ed0c3a3acc20d86351d86015c49288e105063c3c0308ec11d5e3a7c56881eb1b02020416582fb10d21ca409740ed83720bc4432813b08e6111c0a18bdb006a2d043488e490b5211242218f0b15ca04d469a824f049a002c2ae82cf1d323aac6df81e11662243c79d8b0d1d962c245818f650c6e2abc6c08abb1b1a184c1e48155167a331c02883ab103a20d411f857913d22cd46c48da30aaa29fc43780ed08e60bc459e883507560144572890f051a033c439859f0116255419282331246229c44140ed9b2a1ec407687c1196a1904424861f150217c420d8a510c5e394402b850313da3acc761892511c20a0c78780611d823abc74f8ad10c0213e45038293138e033c453897c81db34d4663823f166a36246ca8d9d049e09346c68da30aaa29fc4378b3d103a002c30983c90aba3aac0c58cb51b66212452880ed03d7365452e818b967a13e450382cb05262c444aa4155942600d2076ce5115a2140c7358756806b06e41788473088e04d469a824f049a002c432813b028615741678e991d5636fc2d48f3b161a3b2c7b28f1b006a2cf466389f9103a08fc4f4839707322cd47248d8f0c260f245a0844307c23c2c0aa8b3d0756014423980ec82ab36546d087b914fe21bc0c58a51143632d442440ed82b60a342778873080e022c0334035806a1a445a0403583720bc4239844710ca04ec0a182cf03c22c345ed8b0916063d9401a81eb152e2a2c5a081551e1611cc17885a91c92111c2ae8e991d56))) (q (ReplayFast.packedGroup 6 0x14602883ab019d20f633f837c9057353c53e4815967a253c5858206902711b434b43199282268418c44db9676136c2de47f795ca23cc55b40bb88da11ac33686c2814b02ec2c780a4847308e41c947e387062c5452047cd88da247a240cb3f0fbe12023dfc9a9105a25423ddcda11b6d1ee672e8553150504ee336813a825304a446241eb967a1f6c2ce81ea8f6f083c30685950eb11ed63ed859d0f491ec6236843c8f471f0c41e89c48f4326c44bc47918e162352374c3370dd1105e49b8b428823042443342818502104420b87ee8ed72cf43ef85bf0ed51c8e25f87a68d2f19c422345ab8e4616aa0ebcbd10d2d042e45d81d7118501e608582b1004201e2124cb3d136a09223aac755029e1d323c2cb4305ce1e12342c3330d091e2e1ca81928f0b2d0c22585a88947030c25182628ef303dc07487fd0a721a6a3b3c82b12d2256a2a1c5430da20b62237c9b5106a1df44a8830b0b322104237475d8b2a25944ae4585967a153c4da87e70b3a16123abc3af0fdd1cfe56687ee87b32d0408383d88e63209c4a64727889e11b421e47078f6a2be237dc39500f10ac608582b080630be401846f590a6117a378c44d03c51bb617c82ce87170e9c1c583828d4b233c3c8467596860bc423e447b936a0f4218cc93b00fa029a18bc319062e033a147c54d08f5098e33a86a4810f021c14782628dd716544b28ae911e62bac48c42b19682082c26c82b0896f194c090874c85bf0b7c25b46938fb2120217acb4305ea2192334c81f0535122e4a081510915199e4f5845e85270ccc14946658a9e29d419743f194e20fc203ccb3b05ae01e410543f1937a0fc232ecb41139a2e64017460981d203e417288f3127509de13b8d5b049a093c69a8b871ab9099e59e8b3b01c6182212ac40b04cd06060c18180826f1bb409b404f84aa013a192c0c5064919561d589b7106a0daa177c1a10f150a7e14f82ee864f031419342258dde0892210c29f084119060048b428c6b03bc57d4603965e2d0a065c0cb166517ee5808b3c8bef221c44445f5909e214c1be43dd93520f7203ac1af00e917b65958b3e805f00bc5a040b591de02d2124c249167910e621c8b4280ff23d403f44ed89da2cfa2f3c9011685115e53988c684e319dc22b412d84e204b20c5c253031504c653381308bbf2ca459f45d391fe1e8a0cfc19f0bd9172e47a8a44876306e41d845038a063aea2dcc2e715ad16ce5a08f0b0e61169e29d80a68b432d0c2238b810b510ade15b855d1d811636377845e8b131bec59f458795e21fda2bdc8eb056d15563fe825c8a832b944ad453f94062cfa27cc40116fe0ff2133cb3b08120b5c27c827104cd14ce33f89748a33233c2b343dd936e0e0a158c2b107b9145e2658b068a07259c75e44f98cce199426c44f581b61992271caf10b2a2532080c79502021c7a26dc58701c617da25ccb43028610d225bcb4308961a3a24dc2a10405125e4d48ae5106a24143be44938ade29f223cc671086d11ce6a38d350ade29a2237ca7513e100d601a820a88af1c4c16d443b9682082c157806888472cfc37f866880732cec01c80dd015110861778a50874b082c26c8b4a8743235c215437793520dda1cdca9509ad0856090828d04290e262a888ba86c3170c2e08311040e0d842bd407980f202b21c3c78516810d7e03980ac86bb1f443f08520864b19343b343239682043c26d412d874204b218dc84f138d0c066c48da30f71046610584d302310bbe14285ef1a9e29f46c5852f1526013a160cb43026a113448042bf8cda0202149c395071109f633d844684db1f6c3bc4261820a19fa0a8c14b02a221a212ac5891609090e59e8085150908ce0388048844b080c33f802c840b2cf4663881d110907e65a084d90f4d078e5a1846b087906ee7248b1a83730e6c59d4075801a0b0403a85ac8317167c2f380ce82e71c2c555415b968611c42b2412d88ae12da07ac8cd14de2302076c5250ba5039659e84d90b92011c13e80e504a1018665a8b3b167a331c40e850e809f0a142f78d4f14fa0aa42498a811b0216241218a230be900f63d2873e80130bc4004403589b20b0c200400983720024564803511e60bfa017c10d08160f5a004c66d1676018401a81b900122cf444583ab00a2033c2cf8d81198e08fc2f7824d1b1a1844309802f15ca23cc41a8955037623cc3d188b9114e1a9407a83450b1a2ab2017cb41167a014401a81b911160eac12880dd009e109406f881d00ce23cc663823f1eca00f42398f1b045e00bc6ca870b05fe2ba46d084dd00d20f5c78583dd0896043469a8e4904162cd416187b90466186c12a8e99016a3b2c6df8a7f10de32d459c8f3b14760d7205ac84f0f6d0296259835e81330994112405984320162033c44904da12e2030c009006a125a024c10f115100260338b3b08e600d40dc81e3167a014400488f3005e2b941d5828d019e167c41a832512aa113c5a0844b0092112422180d1007a0182033c4730b5101860ad82c30fde12cc0524049846603b43d188a70a6e0f1c0218ab0805f2cf41d58051051a013c0688b4108e6056c090802f058a21cc0248564805f019c18d802f09b10126221844916762cf402487ef09b2126a004c0610372026401a857f1b7e36040f18cc7047e17bc1268d8d1b2a36842398b41087634d459a87b914fe) (q (ReplayFast.packedGroup 6 0xc0c57288f301ea112c22781150282032c37786290226174c0258b43168203d42258ae5060620d401688f3022a050459e80cb0dde18a40898149130a26dc09885d3134a26cc221844f0892031c329866d029e20f433f8225040612142468447070215e4012853b013e028c1088471071e0f3409980d104a20f1c27788170b3e094c11b83bf0e9e12ac16581a30d39012e0a6844b167a23cc3148149136e04c44d289b3089e25941728963061613ec29c84ab10a621042fa88a5088e159c07181d9009605f40a782fc829b25540a28841062605320ecc0d10e2209420d1c11116b105264a881490251053e225844f062605342fa848d021216c20a6c80302020b94103814512a905260a2884081972b941818b43106a00b4479811502822cf400080171362236441e89b7019619520a0c5b7136a253c4208951000217641788602822719b432386cd0fb21b2c2a78b3d0d9a19b43238ae506062d0c41a8b41018e03d422781150fb21b2c2a781130aa223cc0a08787095205240d181910d3a0a341a181a10a760e842b6822501be00444d8852b09920ce20a4c819062228d41e1867f0cce0bba0a0c6470d3e068c40c8aa1154e168a08ac66d149a19b45a18b4101ea112c2278835005a23cc0638ae5029226dc4c289b31596174c098811510a621044528579028205144cd874f12ca0b2c3c0856a822b04c440182e512aa051410381030e3e0c2c302814f029a2aec08a8392829325443be814510821fb438b41158fa207d207acb43060603d434782f70dde17a207ac02d0ba623645a1883511e604540a489b7159626944d9813115ca19b40ec82f105e625540a28207022603d427f87950616181455d83e316a21f4416c41d98cda00b416f85d3168623cc08a8149136e26944d9813115ca15e40ec85d30186091a0ecc207028205143a7896503b20c5c3fe83e3102e258455d8942862f233452d85d7147a271a189c6eb06150bce336883512ca25840ec87fd0c6a233452d85d7147a0b920a4c83515ca25440a282070d4e044c45d82f10c8205242d442df968607441738115005a23cc34785a90d6e05220ecc96106ba12b20e8c9b7130a072a0a4c83515ca15044a8877d12c2167c0a284ad04a62f0c3c98799062e22ec089820706221fec4918830822b00b447980c7022a214c572884102621a3c35b814507da1d3c4d988a512ca25842b584ff0f020d7452d82ca819725440898145040d031e5a18b41060611340a480c7136e032c21b843d0cfe12a4083844d07ce0f6a063c83515ca23cc4a88145029200b45a08b430606210406341cb872e0b9c1c040c7818e0bc425d83130b41031e41a8951028a29d422688bb0252044c3238311040e206400080c7081a1ad440f83d90c31032e09c89e71079031e06380010d6a032c4298436829300b446c881106c100b64e9871304462d0c1818ae50cfe00b40e881cb11e61fdc0048149136e26d41be8381167a26c44f581b9072e089429d809f073e04cc1e6859f12461d3a0a4cb431682088c181867f03a2274c389802d0fee2afc0a488f3106a15040ec891d12460b9416f836b0d1e048c22783cc83b311b45358a7110261a3c4448521089e0d8a0e5c1d104462d0c181867f16822b94482849709be26344bf814905be072a094c1290e81052638981d90292117a0ecc9d30c85072e185868f089e220c43e81cb142d074657289d30e262d0401685db04462d0c181867f019a03243328a750d720c943268b3d0222206420681a307ae207c1f486c903a225d417982a7092e19ea0e8c83511e604c417281d112aa26dc4d989a50af2125423f893e805b088c5a183030cfe274c5a0883515ca2a345818b09161a1ea43cc878d154614cc0ec8aa3161a2c2458189d30e26088c347844d089e190c16584830a82255459e89b70b3e04cc2b98381013e0bf44f5802c83b329d4326832f10321b1c2a381a703b2074426889b712aa0e040dc848a8627279c18944ad94ea264412d820e835b14cc03d84ad03590e8612889b7074106b60d688b08bb712fc3fb43638f820b2a181cb41067e2aa4177836284670b9c1814015802a003453282328bb3176c2ec88ba8ccb2f0c2db894f0d72199244cc30b0edd091e53a8246808f011c06b48958ba6081a1eac09507a922460d087ae8e3b2cf44a7871c88732d0c2358438911f23cc574841e819703341d180ca81031ff433687c30102083c29c834d0d36044422783d4911703dc07487d90ca204ea2c1c5a3178a160a444c44d026a1592441c44f0896220a34ac10d09a623e21afc35f167504a609488ba8cf7213c57c456d84de15b459d44fb919e13ea302c1510e9d17a6235856488eb19ec2b243b394f628c4330860485130ecc23a82888a371f9c325851a83ff2a3c59a41f5840207fc0fe81f50d9e264c2f445ad91ae16b218ac85305e20c520ebc1d70d390c56185831514ea151c34a444185ce1102443cae9076e2aaa43cc99117961b2219dc64b06750ae647982b88cd31134334486581ba00dc05842dd872e0b744fc485f89e624f440f84c290af1c5434048559a8e15bc4154389860229fa028cb3d00a20e2406741558fba0552425c46108ce2d3a30fc9710be1141e6638b3d1676207428342c38586102427c461d8c3a187c3308e6885e70bcc14943cb8c960f2a154c2850551) (ReplayFast.packedGroup 6 0x36fc72e8b410d22154c11d8d35049e0c9c663823f0672184c72481490c36189459e8eab103a157479d8ecb14fe27bc58f80f5167a0ccc5658975162a01d207acf6501ea0efc3dc8e510db232d4189407596860bdc2358b3d03f62d042538333072a163403a807b0d7a01bc05b8685085a16f42608b548e3b2d0c1a180c70cfe114c0a387888cab1dec1ff418b936a1f0c2ce87db09761cc4416820f02561c7438c86270d4104ce578818a82470c2c52781230f29035e59e80d70266154432a423d847a29f23a5c74b0e921d3a3d1c41b0c611cf64db89a915951a96352873c836f06dc342436b936a0daa3c9c9a3025e2b522b5c9a90ad51dee57a877b09f11e2e429884f06fd169653c85a48f0f39443dc8e9e8b1323642c447758b3625422d7c3370b5d1196221846508791db67248e5d0aa62b7a3a0ccb504091cbe52d85d68e13210438447118c8e04ea37dc263040d0066010801f00321bec59d4709861620a410746439cba2bf432147019ca6399438046f7968212a44e646e19b561db46d446c981d203bc46946c785ca1a62321c55315b108ee5a1846b0605062e321818b047516be3ba85ae8d7f0cfc33f86668d3b15f434c896113c11a662be88f510d10bb607780ff05d911064f5846b08961102340c2fd05dd19ee57286368cf300245a1466b85e21072332cab90c0919361d98e9e89eb353c27a464395e2192231ac691168118760638304898f29ec208432d91e60cb20fdc4c7075e07ea190cafd0641165e72885968247049c091869a8c33298c55c4597873e165a2bfc3110afd16c67288925073e16c2284c80f16850fd61fa8f3b0a11020e59e808301b610aa023c01d00362cf416b8046805726cc2d24029805200ac06846119682136450545598da2156221cc3010dbe3602190cad9064210e2302c21f13c517f66c085068bc715bc6df8d350dbe0182295c4c709822d3a161c469058510b64e689e487df150c1f744018292360418043639ca20d8a0b5c269021e113409a816a87cb1ff4107853903ad074633f881a80cb14ac0e8884d105a174c4088b3b085a122424686eb06160f4419f8333095226dc200853b110221fc2bc844f0cfe226c084808700ca0f92200c9b5167a26dc19f833309521dbc0dc8579108619fc06e80db021213641eb83db010e1002216c1d10a561bac185882d102221341e883b10edd100621684008b1b28d433f858c8a572044485884d105a178c2958b3f067e17f433f86670be914ae5538a9b167e000417787d90f4a167c29585fd0c0a19fa295cb3f0bea16345548b3a877306dc1dc83bd10ce14aa302caa9167517f651a85f58cda293215fc7c3057d17c64da87f883c7113c0f143e587ca10f20e8cb3f0fb22cec34882e7167e19b438588f30896202c4a4887903a20e5c47982e715322c342b5873a83a316d40e88a4a81fb06e41c0400f801e1a2c07e4587936a161a289ce530a2517be54c8a9d0bbd17a6226829a8bb72cfc37f8906893f130424f8498886b10d42358b428bb329d44ff45cd85ce2c5a2d9c2f108d216a2242c48506f916c67618eb30b2f2b6421c86611cc915de3ff85a88adb2d0c33f845e850b0a1453e872f12ee0aa22b5c9b7070115a62ce84ba8aaf1bcc3fa451180f61e2a283cab913c60d8427dc21f094513d653e883f047d13c625e896e89df11a427c431b86361dcc0c0887889732d0c23584b889bf258c36b86e089a319e435f44c98ad21ff225dc9b51299128e6ca88e6892f1f643a64493967e009423fc70b081d08fe11f8a7d0e5e25dc571447382fa2152238c56f14c5068e30881a283b30c9c19c86130292076211ec17d047910e674089ec88233a0451643d99d0213c21dfce7f14590e864a5861c873f252c735438990de18721b1c86f1cd50a666da829886c336d4528427784ee363219dc2771b1d002e13b800a849b09346c64339849a363a193c24d00150c964248556862f21242f843139092362a142c2850a210a7e14285ee847f08fc2884181889e11b42d440b3956a0602052c0b30149013e14f804e861b0334192430391122d0a179c66b06750b7e2f48b4284b3240c3df425388d61f32128c26f0f4508de0ce8410844b13d459d4219818a128a0fac70f064d053e0748634829b23d42bb408f8b2e1c243404087811e021a03fc6f700fd046e43b88750d310456427884681832b2417d403b96862cfc37f87f5196a0a142f7824d1b7e045459f8b0d05ce0e5c65a86ff0cda0a142f7824d0f8636fc3ef848103a2072c1bf890f00762cfc58683970f860dfc4878cb5050a17bc1268dbf0432046c1258a7f029e2ba42ce81c9029a34d415f85fd109233140608843061a1a3a01dc8550236092c53f814f15d2167423981c90076210c0608cc512e2336c11285fc822b2cf46638115103a124c08d824b14fe053c283884903ea34d2112c5cd1019086659a84391a6907d617384388347184c0d141d994fe092a0d1c389049505f611f85ee829f363c6c58a10829b2d0c1738438829336542b087ba82831bcc06486730c4e0c9a08dc00b1b1e184a08acb3d198e207411e4113906a150207acf0b0c62015c48685b28197167c57a874e818f0cd408d40a3934216f2012c025167501d60098074813f0e4c5a88a6b1189012e0db8258805b068410c402594ea00b45a18b41106a))))) (q (q (q (ReplayFast.packedGroup 6 0xbe417b8853061602e40838304826718b43e18ac90dfe233418e872d0afa1a9c4d1810b8dce069c29080ec820f088412183110aa214dc3ca87270e3d02e659e828d10e61544510879480d702cc5a1861d168101465a182e710a6011c0078ae50dfe02cc59e828d168218dc15c88f315922c2458187c300d6041c1ba8a3f00a204d41ba88f305ee214c41a8b3d051a19c43778873044215442a083110216230c290853706160cdc50a405191e62b9441a894d0a8202e42cf896312be18b4028809f143e28242d7406b96860be417b804715ca20d40598b41129a167c273806b0609041e17c82f70c3902e63be81290e2e200c3d8400f96821a445a180470f86174c01281410172011c0a080251686174c5a080b310a60bdc08389b700fe081c1318551048619fc084800e820f011c01285d30f8602cc03f86a70aea1d1c11440b992ea1a3c227844d00fe210405c82068167011c55a80b281731a9c13c844f106a200c05c89b70ad60d042bc8527080a1c0a05cc83509c62bc443684fd11ee26841bf40b386422d0c05c80b308d6114a059cb430de6011c5788ac9028202e431482e70ba62c0c58481070f86214c59e82ed136e02cc077862d0c9204cc34e87990aa21bea059cb41017218a4023885316860b9c5848b0305da26dc2e982d102b602cc181415b820e02e45a182e711e62b2451f830b008e214c5848b0315e205042e987c303c6056a176c8f3106a2bc4379854105da258c4af86490f9e027a176c4e3061604a439d878f0f61041e5a182e710a6011c05c8629106a1bcc47985d305da1cf4083867b05a21bac3e181e3141a2884214812285db05042e986eb1592270c2a08207125a2484493853705da104a168c7a900fe1a9a0adc2cb0e3e1d3c29b8744820f2d045a1844d025a0be459e839507ba0b3c0ad810708ca0dc439f80ad03b30d541a883868173331c5a18b41026a36fc69a823f001202e474c86911c922c8423886d91ca21ee474f8eab1d9615745a180091b7e331c0be823f0672052453f8b410d221db456989251e160764036841b0c62015c79d8eaf032a3c3c31987f30a1a0bd42d982d0877316cc14542f5808e1f0c37980250b210b46145842f01eb0f8432f40b9808e2d0c41a8143028e0e543c482d1059e214c1ee84e311e62b2422d892d1242249c176889880eb3c3c3194047808e1f0c37f80f516862d0411d807501720b7c348846b08a6214c4018047159223cc51f89b515d20afc38b40f58cda177a05ccb0901ea2d0c5a08075008e02e426589eb112103d65a0823b0ce2011c564888f15d216743ed813111e61bfc2a589b50f8617c448c89c1105a258c523862702ea268c3ac81370c1902e62ce86f316862d044da846b0d2202e416f845310a6200c4798ac904da2ba451f876481732d0434887db0de608ec3e186710bbe13b458480f480db39742a98624808f2d0c5a0823b00ea002434885531c9211ac05c8eab1a6a093c663823f067217a459e881d1cba157474c83e11e363cec7658f0b05ea2d0c5a0823b00ea002434885531c9202e47558d35049e331c11f83390bd22cf440e8e5d0aba3a641f08f1b1e763b2c7858dbf0792189420d862f00ae195c023843100da132c260889080db172c14585b30a1a3ccc42d89250ec61db40368a7e85eb0b7c22982f50772186c312841b0c5e015c32b85cb051616cc2868f3310b624943b1876d14fe36fa1dcc24f047e0ce403642f585f211ac26583b90a5901b65088cb50315011e78d8b4107c23b2c78580750aba2d0c05c8eab1d3208ec0048e5d0d22154c7248d35049e331c11f83390bd236fc1e48625083618bc02b865702862cf479d868f05ee19fc042804700da172c17a8b3d049e331c11f8339103a284465a818a85eb0a2c53f85b30eda1cd2036c147024211ac265868b13d6024403683a4817336fc03a8e9916862d0411d80091cba34d41278cc7047e0ce40a485e90d22392430d85530c4a106c2ae83e11e363cec7658f0b14fe1db431880570cae2c8423886d91ca21ee474f8ad3124a216c799850d085e0a2c2b187f11e1e06547558eae80eb01d45a082ad16860bc417a80b90c0501d603a86f30fe9196641687f882cf39243c3407596822c2458180750cb2059c5a1846b0e3a2cf232ccac911e6000c5a08b430d220e5411d846b01ea2ba459e80dd0cb20bb403d892d126224d442187e50e9e14ec0e281d50b3e0f3435185010cfe2d7232cc73b05ca26dc5f18b1312a901d65a0869116062c2411d807501ea059e5a08b43047611ac375871d02cd0aae76082aa8833106432c466788323c9232fc8e10cb118ce4708f248c2b3ad476246139d6618ca303ceb31d890c9e19386148bd30c9c309400b8016184a2e5cf650cbd16ce7b286068aef15dc5a145ab80361a5226fc95f09bd02e60098788814b02e405245918d262cfa2c6c1350de10bb63e182ec8b0717a45a045578b662d0a297c0c9019a16aa260c66716850c36064830c877f062c29743258b062cfa190c557167d0c4e0c583248433170c10c41f5819207d214bc3210c85062e142831282cf167457485cb159223cc3e185f10e9e20b449686a705da062a07ac5cb136a23cc37f87c304da2ba43ed859d052e1e442c887530ec21d942a28539026e159c12b8a5b0e3e059c420407596822d0c2358b3d0e3a) (q (ReplayFast.packedGroup 6 0x2cfc007856f103a351c69a8dbf08421b7c75585531cba3b2c2dc89750666129c724804b0fd2365426384f70be6249478581bb0a0a216c32f85450c551a9674c86a50c863c2c724876300ae1fa449286570d93295c42d862b80823abc31583f480a7014c2e646a5947e2cfc33682bf0f0a1a142368af910c2218c32682fa836f06dc4ba46a387c20102249cb3f0fb219b4249469d93460f8c4b984c885230dec148469580ca2d02060c46905e203045ae864c8b13162459f4661852e198456c429193ce1422144c29105111a4e4b085c68cd72ba459f800f0fb217d44c8866a80a72d0c4f38052817702ec395451591ba1a4a1fac51507e91a4e02087c90a2a3cbc1fac3f505151a2e3b18657124a18762ba885b0c3a0a2a08ac90511b204522ffc2e50bfe1482094c835117615341e08ae5025119ae172866b0e2d0fbe48283ee8d0b26dc4d481ca8cd723cc564858110d1199e4db8716832728fc0c945ab95d21be42ce85aa8b1b1fa42a982310eda1d8c2c64665934a1d9a319cac911e628fc4da8658876b23cc37585f50cda116c4da8659076a156218dcb4108960acc0cc806883db2654427831a80ab2cf42c287e70a9e16744da86330d621d3c3b281c912be258c368812b10f229e4085876903da1a6a029cb4305ce105a01fc03f00aa014a1f7c90f0e71057633687df07dd054e0ae81530e5904a61d181288bf32d0c22284610b51042e2fc810a8cc7140c0ca41c1904e070232cc59d15d21d92303c9a9141d014674c85970fd23a643b1860700a2074a326c5390da21cdc163464995c60d8201ac3fb00690ac606e80db056119062b784108c6b331c2398d47040a15bc21344d5967a26bc26a45ab81fe03e407787e70b550b1e29c82c68c671f9c405442f8a7210ba318ca7504b611ba317c55d15a518b629c85668c53397457e86028c47154c52b458d924a295c2c6441b88363abc3b18057032a2bfc1dcc07507720f845a0458d9d5e0654282858c8c3b01042d943b988320ee22c6c8dd0cb615d414585b30a1b01042c6850d0f910ee62ba8041077118662b783608c2b23ec0204613924a183642d80408017128c005460b84ee002a302c33b0015128e059833a823313d419d410d821a007c00d84d902310d8630c860509460d8215bceab056d13de2ae8762856f11c41438eaf056d0d764b2835d09ed180e2a985708bbf397452f85de8bfb0a7c0238339082220fc0c545638a26193227fc55d0ac50bd672e82f484b713fc5db825a89bf0b9436e84de8bbf154c26345cb8aa611c22d7c55314ad16ae306820f0c8a1d621ecceab07b108f66c0823d06e1046600d801f023102ce14f80b303a913d6239817d09e9163679a8b4c80833ccc5a6403f808200fa2c3cf0f0cc50e7e729839e8aeb3cec2e545159e7614522b9cb1f0c250f661ec86128837106c3094571963e18ba2b5c3d90c5d158e1ec86308317062c508441194c628421d9c3b3082115161d98ea088e329ec750423d88e208f228cc6f30a31063e238818e88ef008c2d540bf8a8a2d0a052c0bf014907ee23b81fa88e3011c238406d854a01b21c8c1a300d90b8e1c880c705c5132636786d30991011e02381d484e3188c138418f8bfa063c1b8454588d21682296c55d0329030647980c08a4f1bfc3ec88068a3716543af87508a332bc432887d90f6d14361f08f08850f0a1c30a450793ce20ea27ecb09045513ee38586e489c734d42b7850e88f33a7c1b88a9e88cb26dc0894337866e148222dc9b51216196222bc571060911262c68b42885f151428c441390a6213c1be4345878e0d12189c29f1b02093469a8285060236242b78312873b23cc49582a70225046601186d502310e1e5a0844b0c210dc66c08d35050a362414a8d810ade141a189cd8106e101766c0823f1b120a54189850713c60174503437195720a621accb0d075619aa1abcabb146d0d56387851a86a3154c3054299964e13ec14c434190f2083a197c9b308ad0c76177833f1686041422689e70cfe10da17ac7011d3d0bb653a832f11290b4653a865107390ae6788866685570f8c12e423d847a15bc332425f85ce097a13cc47910f1095e5748a75106a19441888a2e847b36546ce89e31632141a0eac29f10a9069e57488f31561064e4da86a482b701ec3f24141967a331c40e831282672ba43ba41239ca224947328a5715a5042e12b820e816702cc14241078c0232d418b40d78c720aaa035c06b14b61482007c00f0dbd02e641a8586816720fc41540519d5e1b2452b4047847e20fc11e400f801e011c5a180090e35003e32080471686003c02886350d1e113c05988f3159228fc37f8ae50c6e11743e182b916062c244e989d1106a11ac5108a0d16c201ac2a08699134a2104103812302660402059c0b900a22d0c0238ae516821a3c2248635089e110c4798835167a02cc1ca82a7083a0d641a98357129a15041d78a750b3e248449380d7079a1cfc0c981d507ad02e6028800f008e2b9415c845d0f861a3c227883511e62c0c5848573136e1504336806b859618b437489a280a32d0411d8b4101662cf402889b7008e003c57288f305722c0c37f863716860b9c2e98ac9134a26cc17c82f710a601ac51f8141020e18b43e18ae505722c0c37f86370ce202e44d188cd063a042a083c133020e0c120a0cb4305ce) (ReplayFast.packedGroup 6 0x5c46c0804f0fd2035c2a98e5d009234d412788551a8e181419d898f131200947858b41155639246c083010c36189459f8dbf0b7e17042e18a7f0622178c4f78f1b076606ec1f083d90b960a1c15186570aea0a2c2d98041056e216a08ac63d0af5013e2b78d471a6a04546e085bf167a331c65a881d009d05c621188bd157a2cfc3e88bd30fc21e0411c83d1037a162431389a30d5a1aac3ca41158ade34d412788551a8e0aa41b040d7967e16fc59e881d004a035c4c78989156226344bf8985125624cc13a895a81af263c4c48b41167e170455585c306220f840248d350b7e331c2b78d471b7e32d4210824f10aa0cec21c8a7f0bc60e7c724851307663c6c30283c907123c2c74c84ff0ac618bc15186570aea0a2c2d9804110b6035c7558eae81af157457f40d59d5615742474025967e00941bd82f1022a1a5446c82230cfe2aa42cf81e6804b39240248d35167e16fc5908cb5198e093c36f8d81049a2cf440e818b02820a646df837106c615742a985e907920e847558571004a3c6c4c6898f12fe035c260868f0012045422788031cba1a546ca86a50c0e1fa446c83170c02131c5a083e11e1606ec3b182a30b96195c7578aff10b601041fa8f2f0f92035436e851108b1035e59f866d01ad04561778b4081af1f640f640d59d32157406b40398b7e2cf41cb8af3168200e432e843a81530b6c03d831b0b4d012659f82df005a2cf43ef85bf02e6045433a84d50b3201242a789af0fbe16fc054854f0cee1ae442c837681531aa448f898b10b205c4207404988da1682016cb41089a00b45868b3b11de04543858ae9156212fc26183d5103e273416b8437089a045435b870b05be1f6458688ef02e6167c36d84d7130a263412080d50b4202fc2a8846d0b2a1aa201bc5d3068900b60168291168100b65868173022a0b7c5a0844d05361adc40f81f704b22d0459d86df00a612a413481a1009200b402c82d7006e02a212cc7d90b2a103c4c2898d08fa1684236870683ef2cec36f826911de1c3454a867d0f6507c665a888482e705cc3b54185821e13c20b9c9a903e22414586817315d225440de8b41089a0bfc25f84b5022a2cec1ea87a705ae10dc0f88b0d02e62d0457487d9022a256446c87bd030a0db41ae85a083e32d040f88139027e2cec36f80150d6a0004252895911b21a040f3c64b03cd07c608a85091681079e3858ae9092d012658688ef16761b7c0d08269022a26641b68b41089a224425481e7009219a435b81f103ee026c422839b01a5045637d8b3b06f61dac130870b15d209643ec8b0d068e192c4ca81148df71c2c59d8269161a167459e837317822d0416d84dd0df61e9c06e87bc84c3067c13046fb968213740fc45a78b4e21ea248c6bd0cfe01c441a85ac85bf2d0409a844d05bd0d7659d8b3f13320e541b9884f161a12440688551168211ac2268b3b08d211b413487950a3a232435b8131086e0564057807d06ba217a120c99506da09021eacb41089a043c1ea87a68df32cf4663881d008d05be4db859d05ca2462047cb2714fe05040478dc082db05b40b783fc8a5723cc4cb44af85ca2cf439d874f136e12ba21dc44b087506ae0d58520894b2c3459f43cb8f8a278a05dc66d041e1ff42a380bb04b9033606683ca8657257c4d3832a89331e2c4d083cc87cb1bac3f543ad81be1294295849884f31dcc07b89c7041e113c0c0827883db202c37581ec85c325944b087fd0cda17d417283e50a8e0b820c2c185075912be2cf8595095e034a378c7d910162ba439d46e98e3e14ec42146e7961229e4015caef005505ce57481728dbb09bc484400f801e2cea324c23f1a8e15bc32446d9961a2cfa36ac6e10f56295418585390da22a1a352c6e10f561dca14ccd810ade0a62346c1310cda0aaa31ac23b1a6918ce72e858c8c57063c3f4461d8ade0d82092c2850e42109c6c0812505510c9e19385e90ac2360412645db9c9236fc30283c906762d041f08f0b060229fc1c4823100ae195c2ba828b0b66010442d89250ec61db42cb80bf06c234d415445b98012351a2c6ce490c4a1632253cb3f16061f1c48442f38d6a1c9a16dc07701b616f2124c915070d09065a08b3b015a1ef43918844836f0e542de4149967a20744fb8cc7047a1084092c00f1a8d025632b8aff0c3901fe5a98b3e802b12a400a405393fa02542c1400f801e2cfa025cb3f0096014c03ccb3d0a9e09242dd89b50fbe1a541aa881480a72cfc00785f500962cfc59e800f0a9e09242dd8585136a1f7c34a85fb102a192c5a081250c661b7c26581b680972cfc1798b4100960c74214404b8dbe3b2c7858eab0aba154c72e8b3f001e351c34a81d50c0a36fc1798b4100a639241e4862515d21bac0258e990462015c479833b0ac201e456488f3167e1f643798a75004a01fc12386b905b61ddc47e8725158d01e678d831d07c2195c6ca814914fe1db43b1892510b601041fa8f2f0f9206547578a570fd2278c65a863506aa0902025c44d11e61b7c59f897515960e5419984a7136e01e4025842880f31c5c0018078848318cc346894f148e1ae4420824085e72cfc0078d470dbe1a540ea860506761f6440e8eab0aa639747658dbf1a6a15bc19085db151a2a84551802505e63c6c4a78cc7196a062c2108a7f054a2bf41d0855d0ae22d041f086a507c2))) (q (ReplayFast.packedGroup 6 0x163c16380a905760134050803f000e2cec39982f1075612144f484cb051227e41cc80630886163c05482bb009a084424684cd077a2cfc14980090cda00b42348b5d130e0b1c0dc88f300fa026c4cd80d1017a259447182e50ffa15dc13d80d90b3e215c0068b3f152a2a445448a8d0a7a245c2f2894f10662542006c82f0e26245c31f800d0bc2217205ecb3f10d213cc54a8a9115122a34408853d0906253c41b88388143079413780a10d3e034436685ef132d018e00382f10e8500b659f82f1005a11342838732807f2cfc382800700122cf42dd85b7076a2cf2014cae514e613f2006caa1154e14f2003c00d000e2cf459f8029018a03241da4029800e2cf42a78b3f0fbe152c59e8b3f136a1a5400bc94f12f6081a003c171167e003459d8017000e2c5407083a7071e0cfc0e5838105f205dc33f86950446253c42180d1005200fa003cb3b0a2e21ac0038b4100ce05e2003cb41002e2cfc336851711e6068459d84cb09521ebc19f804b01521334122867f021e02f459f84cb03421ebc19f89b1001a2cec254804b0152080c10880d7099a043c33f8245002e23cc03184cb03421ebc19f89b1167612a402580a90406084433f851711e605c459f8b0916062a3454c81e1000e101c471874f10d217740a2814b04d612842e2406380c62cfc33687d90b461d241b4406380c62ba43a740bd817a2c245818a8d15321e3434f812f0da61b3c36685210e9e122c0a886670af102f628b800d1676012c0d084a9099a043c59f84cb0f5e0cfc4d880a90406084406b867f048a019400b866d11e6018c574874f028a1f6410385a304de079403e8869152214ba031cb3f0cda25944b087fd00c61e044d1406385c22cfa00bcb3f0cda21ac28b88f3034205c459d84cb002e2c245818a8d15422a9454c804b168212a43d7806500ce0cfc031844f017a113c26581a10f5e0cfc25483a7071e072c1c088530cfe14c4111811f0152042411b83db1136081c10d843309b21034043814d00060fe453a88190c8e293a05ec179015219fc2d48007080e238c434807d0fb228140f44063899606845a087af067e003459d806700ca12a40b88517002e012c59f8aa510d602f4122821b042e087403180e1074e0e3c0e5838110a619fc2988223046e081c218814d02e60444254866d01fe061c2aa83db0fbe1364014884282e70c2c37440bd899606845a087af067e003459d806700ca12a41f081710a2e005c59f8173154a21ac05e8217043a018c07083a7071e072c1c088530cfe14c41118843040e14ec0a6871f03ae1b3418540bd9d3234d4127856f012e0ce46df8b3b0096360418083910aba3aac1188a7f15322cfc5468b03161219b447981a11d96351c72e80bd1c921db42a982c70ec62494154850506c21fa452b8eaf032a10640bd89b500c206ec31c82b5057201041fa8f2f0b0e3c2a0bdc66d0de1001e26581a10f5e0cfc254886b00ce118403181cf000e01f44348a5b0a4105e626581a10f5e0cfc2548217043a018e26587ff0b92212c3c285a9087a19fc08f80630806021c1ef40bd8cda0e5c0e58685017a1b4436986cd066e1c5c4d58868817b075c34f853b0f06210c12e80bd016e0a720bbc10505f20bf41304173863a2d0200bcb3f0cda005a0b8cb3f167600e458680b4802f2cfc3ec847e801b003400b80110d022d02006c00d146a2d02006c171001a1a045a041718dde15b20adcb3b001a004c119411d967a116c2754115967a1ed40f5403980722cfc38540d780ca0f1a06ac39502b502a60ce8306809f1fbc132851e80732ba4012c98f009e262455884bf004a1b7401c8b3e812b0374459404f968212a40128b3f131e1b7401c40259312263c0128aab01aa06f40278b41167e17042e1831108d616fc59e8ab1097e25fc4c28009012a04240a1811d03c6114c1ad83730a76210c3d680db09b2256c1eb83fd1256021a04ace49009234d4127804f001e360412685e9004a26244c78aab168236fc1e48b3f0b7e2c8465a8141198e2cf440e85fd05320e240048553031e0d8c72e87e9098e13fc4bf898d01aa06d43b788cf0d4a06f42e085c3062211ac1f08f1b1e162ac44c281711c92012469a824f009e003c6c0824d0bd200944c4898f15562d046df83c9167e16fc5908cb50282331c59e881d0bfa0a641c480090aa6063c1b18e5d0fd2131c27f897f131a03545588abf157600042e085c3062211ac1f08f1b00ce3c2c4c286ef012a067c06b81bb0b9618bc15186570aea0a2c2d9804110b6045474c86dd015105c6229837b0cfe067c6ca83170c0206ec2e5862f0546195c2ba828b0b66010442d81151d3224ac4ad4095866a3a647558a570aba3abc31782a30129035672480251312263c5558b41009e2cfc65a85bf167a20746638dbf001e012469a8b21031e36040a085fd05320d8c127824d0bd20f241c485c10b860c441f08f1b1e162ac44c6897f01aa013c4c4898f004a2aac59f85c10b86081c0b280490d4e09bc19286af134503560548e990012165c72e85530fd2295c27f862f0546195c2ba828b0b66010406a885a81af331c0078d811a6a365418b86010fb216940bc817b02ee36a46d5855b0d4a0e4c11380030a8e08bc29440a9897e0e5403d82250fca10b4499844f0151013e4c78989004a2aac5588e49131a261402480d71cba) (q (ReplayFast.packedGroup 6 0x167441b84b707fa126c1dd85a880a72d04029800b146a15b2029cb3f00162cec4798025167a001c3ed870b15d2056c19f8aa90b3e1bd43d281e307ca265c4da812a802b002c59d8015168101360128a13167900363858ae9120a0032012c0250016002459f4025800e2cfc385800b15d22cec012804d04be0e5419989750f160f7435e88f30dd6270409888f100a6002c51a8b4080a714cc2808b410b3e032c49089270ede016c46681550f49014665a8046809b2cec02880250d2a013400386eb11e62cfc385800b15d207ec5a084a900ce28d400a81310d4e014c4db89b5134a26cc030800b168228d435f4061962a02a41d8883d0d7a01c4554806f0b3e03943a7896300c2113c52d8bb507b60cdc4c98a3880c3127c2098b15138e1e943e7839316a21c7c11a853b0fc60eb45ab405380162cec5a08015146a1afc479800713821bac01280510d2a2cfc02686a716762c547858b4107c2002c0078a3500ce12a40fd85531c92157474c8ecb1d561c2c6df8e5d1b02365469a824f012e0934200872114fe0e443b682310ec6015c492865f00a6207c0308f0b004a3b2c2ae8eab1d32001c69a80971b7e002c0078d81049e093420083910462015c5a083e100a229fc3b68763124a197c6ca8721167e2cec2a98e49103a1c2c72e86e104da278c66387e914ae3abc0ca807500820fd47978587056a18e408381ba80c3083c00180610dd623cc4e0820f0a72002c23583cf062a167c5ae845f15520f940a3849b10820fac4e9832880c33c6c28a81951d5e295c3f489e305d2281c2218068802b003c51a801503a1014e78580251d9615747558e9911e6001c4e086eb1a6a025c6df800b001e3604127824d08020e44118805716820f840288a7f0eda1d8c492865f1b2a1c8434a8b3f009a1a9c59d85531c92397457480611e160094765855d1d563a6447980071a6a025c6df800b001e3604127824d08020e44118805716820f840288a7f0eda1d8c492865f146a11ac59d85531c92207459f8e5d15d2152c29b8cc700a6124478d8515032a32d423c8eae80c3081c02d86e10c42278c0fa87e91e361b2202dcb15146a019c0fd846b041e0c2c001853900a6214c17b82f90d7a19fc24883091006220404e849f00e216b455481e30dee18440dc84d9106e082c1c1816d012602dc1e982830b79014e5ae837f03720f32028cb3b004a0144005404d967600940058b41009a11042e6404d9e160094765855d1d563a642a98e5d1b7e001c6ca829f064e39241e486250462015c5a083e10016003c6c0824d044228d40e88d35050a100453f876d0ec6249432f8b3b11e62ba42cd874f12c21bac0ef81250cfe07ec23580670186032426085a9162a02a42218a0707da278c78d804c80a30bac25c8232804b2cec36c8b3f0e1600e43ec85b48017002c59f400d967a16fc08a400b80162d04006831f0cea0bc43368aa30fb22cec574880b0dd601541d5857904f222ac45389910de10036336800b15461f645a08b3b001a112c173843f13221a14378400d800e1f6433681d51b2a2cec0258d810e42202c6a386051b7e0cec2008a7f00da39742b7800b161a3b2c5518b4101420f8478d8eab0e163c2c5748e4900f2154c4f7800d1cba39244f785531676012c7658b4107c23aac78580150b0627f4029881f081a140c2b880570cae06b42a98e491cba3aac74c86eb0eda0c2c3b189250a2a06547578a570fd2278c3e288270d25003669a802d0fd2131c2b980570cae0034033880b072a0ccc4ba8acb0716016c1ee86bd075e07043bf8555041e0c2c57c86530006151c23685290b92026426c400d9d32014452b89251d5e0302005c70b0fb219b42d187c1094e2cec00588f301422ba4373880b05e2018459d870b0cda0034574802480c31bac3cf811d1322026c1d586f10af2229c13c400b9b7e001c6a387d90e1619b425181d5080229fc00585a304de00345a080a107c23c6c7558b3b1e162ba472e804b00da3604254856f1016018c00a8071035e34d40f2802d0a061dc457e862911a602ec765815b00ca015c72480bd0cae1fa403084c706a21d8c2e589251d5e065428a40638e1619b400680d7000e1f643368b411676012c6a3870b196a002c6df84a303aa100453f806d1cba168c00680a107c23c6c7558f0b01763b2c03282e70d7a19fc724822304a2154c03c86171d32207466382050aba1db4118823d0ec6015c3f489250cae295c75780630a29035e05d80070e161f6433685a30f82202c65a81d51676012c6c086e71a8e002c6df84a3080229fc0368e5d001a2d0405083e11e363aac7858ecb12ea019474c86eb0aba08c446980570cae02f4102809b0c3239243f4805114ae249475780c180c6145205ec355129d02ee59d8ae9004902a64db89a906f902862498aa315422c0c58480070e161f6457486510eaa29d440c866d095a0fa4332849481372cec37585f50e16129c33687d911e62ba434285cd0de227042448991017629bc41b879c80c715740ca404d94b2145201fc58f03d100b604b8d471b7e0aa41b0400d967e1c2c3ec840e800f2d0459f8b3b000e00e458680b4800f001c01f802d05e22cfc59d82930cda27e40dc800d057e0302006c0630886001c1788469007e00b459d8b5d13f20e64399848d075612144f48b3f0cda23cc2658289130e) (ReplayFast.packedGroup 6 0x2a205cc60d012502de26387e900123972054c6130125022e479808b05fd01fe10081fd00fd028647989b50cb1025600781d480972d0c0258b3a8127024c0038574811f265407e408d81f603dc07f89b70e2d0176007805c811308fc320408788c62d0a034c7dd0dcd015606280cc808f025459d403b836e2cea017c18f0131008e59d803a803f008c00f8b410012006c2128f0b045a11ac08b840b074a0ff457a88370e1600bc26e8691161a2c2458184491d96011c75588f300aa331c25d8483132e17544af8963095610ba02acd35049e003c6c0824d0bd2154c7248e5d0aba3a6411f83010c361894118805700d1011e2b48b3c805f1974043802e80872d0422682b1015900962a3888a800301540008679167d000602a833d066200040128e99008500960128b3e80872d0459f86911b7e003c6c082c11a6a093c126828506023c2c5868ecb1d56157472e85531c9217a41e486250462015c1f08a7500d101064cb84ae804b01545a082c1067a243c000833100aa011c59d881d011a009402a86911681009617f8b3b1d322d0c347818101823b2c0128ae91d562144451889d01ae2532012c803011e00947858eab1d32157472e85531c9234d4127800f1b0209342f4870b050a0c0430d862504622cec5a180c11d96015c0c0846d16620bfc55d8abf16820f84047806910a2040c53880bb0e3d009629b8263112e1c7a000c05516821a4404480b7097e01545a18323067a2cfc0238b3b103a0cc4046890f0086000404480b7097e01545a18323121e0cf41988b3b167e34d4023881d1e162d0474c83e10081000601280cb0e162ba4274884f1d962144347844f15762afc375800f0002023c07785390152036405081d6811f2cec7858b411d320f842a98e491a6a093c0078d81049a17a472e855d15d23aac65a82850602186c312823100ae035c3a78961125219bc03480b90afe36fc663808f06e21db43f48a57083501a678d86571b7e15d453f828b0eda185403440d79c9234d4127800f1b0209342f48cb5050a0c0430d85531cba157406b40d9826e26942554043811202dc25f805516860c8c487833d06622cec59f8d35008e20747858b411d320f840208089016e12fc02a800f16860c8c046890f067a0cc459d8b3f0d1e113c2a98e491a6a093c6c0824d0bd21c2c55d8abf1cba011c40e855d15d23a64755802501823b2c65a82850602186c06580bb0086040406bc59b0b3a15fc6638b2102823c6c14c858d1b7e0dc2065c46b0d2d030601c80b481772334465839300fd010e3a7895f008623341c9807e816f2cfc487833d008e2d0459d805505820bfc3488d35066220747858e9907c201062a98b0d1d963924127800f1b0209342f48e5d0aba3aac65a82850602186c312823100ae01040078d81049e0934142830114fe36fa020c76d0ec6249432f8575051601a4020885b00ea3c6c00580b914ae36fc6638b210c5502a6093889f114a075c0998378814314e41858165108209cc2cd863b09ca1d3c15e89d912be258c16589d509561f0405c82670acd015602a866d167d01565a183310dd62cec574808d121e01542368879016e26dc4d489b3134a1a141c089a1014202a42fa8b3e81530b943b980a90e9d02de23688790de22cfa02acb43067a1bac5a08ae9011a000448785a10b52113c22580b7017626dc4e087170ffa151c43c88030a720b1c44e88510d360154099888702ca210205dc90f011a0cf41988b3b0af202843758ae9000209e442883b701761bac574854710f214e43bc88a3113a0f3402a895b12462ac205dc2e50e761d3c45189b3134a02a205bc5f5167d02a6452848b0d8a2afc55d83e281431bac57486450c9609e4420859b0e9e0b9443c88a3113a04ca045c9c90fb22c0c361818909bd01564e087fd03de01543ea81f317961b14537889d0f3901562fb880d0d621b0c1078a79113a159c0d5895a808f2cfc59d8b3d0fb60cf4385859d06622ba474c808901160234000890f0e0a253c5a08b4300aa274c0bf817502ca3c6c46a875904a60f8427c8409081603ac59e85b70b7632d42df8ecb136a1bac4e080a1198a05f402383390bd22d0c7858b3d0aba3aac25f8ac91b020c8c1808d35076a0a5400483131cba01b46df823106e2015c14b868a81430bfc3c681e10b421e4a02ac90f067a2cf43828b430002253c385859d15d2022404687a1083e1e345848b030f5212fc19186eb0e9e015423581e1122e0b2a04ecd350c91026e59f87c316b502666a388850479024e034828a80f326dc4c1838080df11b42d440698b66001a032c7150b15013e222804f09c1018e127824d060202e40ff406194ae002a02dcd3504fd00365a180090fbe19b42a7800c80a7164c195404d91e619b43ef83c70a920b643698bdb0a7e1f043e384d104b6150c003880515ca08ac17289a709062d445128356808b24ac23283848057148408940258fba00aa00ac0f901fe1c42006c54b05d9001e0038b4280173aac2ae8a52800f001c0128b3f001a001c574800b004a2cf459f87db009a1c2c02d805313d6003c59d8aa90b3e12dc3d2874d002a152c0d782210ce211ac479856908b6265c4da88371682081c001812b0e320ff4254816309b21a84137804480b7002c029814713d6050c59f804d08d6009459e87db0e162ba433f8b410ad2)))) (q (q (ReplayFast.packedGroup 6 0x1ac43440958fd2015c52b875b0171022e59f87c3001e15bc69a8b3b103a36fc6a384210b221744663407d90d22cfc3e1866d057e0d34396869d133a0582035c2e509be151c467862c8033001456488690026012459f81310f8619b40458b3b103a004c7858005167e2b244348049001e351c69a824f10aa18146df856f067603342088a7f00da04c43e1866d057e3a642a98e5d132a2f747658cb50032190c2ae8609059601ac4b087a310ea1f44256807c811724e4169808b0fa201aa045cf0b000a2cfc0098049001e351c69a824f10aa18146df856f067603342088a7f00da04c456486ff0f8619b415f8b3b103a3a642a98e5d064a241c76585b7198e32d421086430aba28fc16587a3095a21c403ec0571c92048c05c4049967e2c243f084228027012c479801308aa0b9c21b8671000a2cec02481cb136e01bc3354073924a027a00cc00f1a8e36fc59f8b250841004e0028ac9167e003c51f8019061601cc00c8005159228fc1858b3b0aba004c72480d11d3236fc2a9800f1a8e3974428854d012a32d43ca860506760f24312807d0a9a214410885350e3e113c59d86d11682159c4a4855f01c60bdc09c815702b202bc1018071167501f617282fb069e21a40dc89b500fa081405680db032e104453f876d0f463aac3b189250c1e02e2039c07304421b1c34c8547011600145648a3f08da0c2c2d0885305ee0bcc29c871e81171e544298b41089a1adc045407380322cec0028b3f159228fc0078d4700e6213435c80d910a611b42d040d981ca2d042268b0f02ae056406c89910fbe32d410240e5801e351c04a833b1b7e039453f856f082103962a98e5d1b7e39240078d47012a18141e48625000a157400980d11d321db43d18f0b00ae02e44928eab0ec5036610782e5102e0c6204fc60f017101ce574800f00e62eec2368019000a2b2451f830b0aba2cfc0098e490dfe034474c8dbf0aa6351c72e863716823c2c2268475013e00140078b3b0026392474c8dbf0aa6351c72e89b5198e11cc08c80d90eda29fc2b78411196a081206ccdbf001e351c66384730c0a0f243128f0b0aba034474c87a300ae02e44928eab0ec5027e1a783d10dc620b406c82070c0a0cec0ba83c90c4a027c0078b3f1a8e2cec2ac8cb50409027e2088a7f0eda1e8c02b80b9124a3aac3b14073803200145648a3f06162cec2ae80131c92034474c8dbf0aa6003c6a38e5d03261e54663854708e6046417282fb0c0a21a40dc8cb5079201f41028625015a036c0cb841114fe1db43d18f0b00ae02e44928eab0ec5006600785f5167d004e0028ac9167e29d41e28b091606004c07c80ff04e22d04226807310a6210435b869912be258c00c4073967e1bfc002867b141a2d04226800f0a4e2b2403983c516062c2453a80e50afa1a6404f8221020a19fa04fc95f12c61adc2d0864f07ce027c4db808f13be207c50540e5967e1bfc33d8ae50ba6003c53a86b90622193c2a685d90a3a0634465852101d9004e00280e5167e2b2403986ff01d22cfc00983c481d321a42be867b13a60c4442085d880272cfc5818b0914ea1bfc33d82e509be28a42a3801281cb2b2451f830a81b3003c6a380b280e728ac513841e80332cfc00787d915ed004e59f800f0d821e5c36240059676001406c8b430202040c00c8b43168211342f38395086e10f417c846108ce01cc00989dd01d20392081c00f000a2d0406c8b430202157c59f87c30cda113437f8b3d0a9e1f7c2f687d70d621b0c5848689136a2c3c45f86a9119614940a9410196760e5409f813902b2055c16782cd05ee0dfa039cb41025a0e5416782030dfa01cc1af87570962010a07eceaf0a59005e00b8b3c81f7131c27b40e983b2037405640e596820e5439c8b150cfe095450040d9800a01245a140d78aba15c2068c0491d95020602b89250171001659f866d0f8623f4025800f167e00142db85bb076900165a18b3b00722cec59e881d198e0e5406b8383000a003c69a8d470ade36fc65a8420800b001459f8ebb1d7a0d2c1a4896b12da0202002cf0b01b2003c5a180d71d563b2c6a38d35049e15bc415860506720aa42088dbf14fe01b472e8afd0c06015c0728cb516822cec1ca800f0706243c59e881d198e2cfc336856f1a6a36fc6a3807b097a17cc6ca800515d21f6407480f7000619342aa844f0e922394216874f09a60d9c3cd400596822cec0078b43167a3aac7658b3f0cda0afc2a98e5d1b2a1f640e58e490fd2131c27b892501720b4428c86510aa2001412e80d1021a0b5a072cf0b1cba177c52f84f7124a03942a98b3b08e21a140dd40e59d5e06541dc40d996762cfc1ca80d70706243c5a08ae9097a0e0442981c106a61bac04040d79676003c5a18b3d136e035c7558ecb103a331c6df8d471a6a093c2b7882b06720aa42088a7f0aa639745a08f0b0a06036402b80b9124a1d8c47980e508da03bc72489ef098e1fa465a842081df112c17385a881cb003c59f866d10f21bc206cceab001e2d0c59f8d471a6a093c2b7882b0c0a0ce42088dbf14fe01b433685531cba15c44f788f31c921f64378844b05ce10fc4c840d7967e0afc53a83c1025221040a2828f07d902e67858b411e360f8405c40cd9a6a0aa2065c96315ba1d3a060cabb15b62ac205dc26f090102a602b80a88173195c05c40a98cae) (q (ReplayFast.packedGroup 6 0x249433180748087351c30f86010a26131c072892500ea010c02d80b880a32cec65a86f8802b2cec00e8b3d167e207466380151682014459d8021044603ec339870b15d20b9c0e5869107de1f64325877f011a1552028c0511b7e0074663817d167a2cfc0108359000a3604126840114fe0e446ca8721002a19cc72e8eab1d9639242a989ef01ae02b4370862113c607d405a40ad803a2cf459f8359000a36046df8cc702fa09341c885531d5639742008a7f1c9227bc06b8d950e42005411180fb015a274c47981031256044a056ce5d1c9227bc5a084bd167e00847558ecb1b7e2ba403980af13c60ba43d588f30e2e000c08b81f91a6900565a08b3b167e2ba400a82e70d0a105c348844b07de10fc33885f510f21cea00acb3b002a0074663817d167a2cfc0108359000a3604126807b1cba3aac1ca8d95064e3b2c6df8e490aa60f2431280ad003a2cf459f8359000a36046638015047634d411f8dbf02162c8430c40ad9a8e0754200872114fe27bc06b80d9167636fc00e8cc702fa00146c0824d167e07542008a7f0cda01ec1ca8b3d1b2a21e429c88cf0a8e1b442b380e3015a09a42af8159016102b672e855302fa0c9c6df83c90c4a3aac4f780d70ade2cfc0ea8d47000a008476580cd0159036606c80af00e502b60568072822f331c11f80051b0236fc5908618821739742a98d95003a331c0be83271b7e39241e486251d5600146c0824d1a6a08fc2008a7f13de035c59f80211d9602bc0394015803a2cf459f8359002903ee59d839507ba1bb415340d9967613d46df89e30c3229545718d3504d2219205ec59b12561d3a05dc1a5134a22d4449872f093900563858ae90fb20f0c32880250eaa00542a683a3040e0c4412b81911046083c45281cd1049005653a80250fb20054384401d96762cfc00e839508b601ec4da859d0fb61c2c2a780bd0176136a00ecb411d320a7c59f8b4300423b2c6df8ae91b2a3aac2ae801d0aba3aac5a08e99167e2d0c0108ecb15d20bc400480d91a8e15bc27d8f1b063e11a405f810b007a360200ec005142615a46c08827049a03ec1c884010e4208c453f807301021db4321801d079503ee0ea8635050902d6057807280fb3aac03e80fb015100860108b0d016900e6040807280432cec01c8b42803b008400e8b41055e0e1a084c1090a4504562d7839f0cc20a1a030c4c709fd013653a8b4305e200243368b3b15d21c2c43c86510fb20b442fa80610eaa22b40e5808f0ee5001e003804c8183001c060401f800e007a088c007083500de0038036821f001c319410b800e176a083c007034d040e003888e8203001c20f40fd800e2ab207ac00709d102b64f78eab015903b61c4836300f903a674c85970101039675584f681b71d0459d40d980120752068c5b9040902e62a280fc8127237432d850d012502be72e8e490aa61fa407d40ad9b020d843f4855301f5027e72485130a8a00240dd407f80fe1482017c02f0fd2188a04acb3d129e1c1202acb411e160c7c02b8e490b6202e201ec2f104fa1bcc3ec890716ba193404a89b707562cf42ce80550b760b5401e409588520fdc04786f30c9a146c521404d868a1f7c33684150f821f1c01488f315ca142c2a4804d05b229b4366833702ba120c0298a1d06ae2d42018cb3b167a2d045a18031026a0c0c04a818304860c1204acb41168611342f340759e162d0403a80f50d46024a012ca750049022e0e381c3014d00b62b7802c81031574561407d9d56035a030c3ab0dca2cf2025c55d0f45012674c806080472cec0b58b40803320dc41a88de802736fc1e480231c9100165a180050026003c08e8b3e800b004c002889d167a23cc2f84005800a004c59e845a800b004c0078005167a153c28e8b3f0fbe1bfc4da85fb09da2b244798a3f0d5229e44798b3d136a27042c2859d0b56032c085401391e61b7c00980190b022cfc3e1866d00fa189c4d187fd102e01240988ac9057e137c025885315d2023445b404b96763b2c0078b3f00260afc00287c30cda01f4313834d03a600642c089a30ffa012c1e08f1b061632d46df8d471a6a093c42a86050ade0cec066841114fe092c564881d1d32154c17d8827023611ec66384211d5618ca03ec00f167e004c15f8005003216041858cb50afa351c69a824f10aa18146df856f067603342088a7f00da2cec40e8e99108201f42a682190a963c2c7658cc70842190c2ae87950f4629d402b80b9124a3aac3b1407d800a00642be8841001e2cfc00982bf0b020c2c65a8d471a6a093c42a86051b7e15bc19d80cd082229fc03687c30cda3a642a98b3b1cba081c2e9807d0e52006203ec9a3069a1ff40e9882107a23c2c4db86df1d96072c23d8e490eda1e8c0a48094803332d400c8013000a2cfc37f8ac90262012403e862710823c2c434800f1a8e34d412788550c0a36fc2b7833b019a104453f806d0f8619b415f8e990aa6397404f815f0616022c0568013167e1bfc045800f057e057c1858f0b1a8e34d412788550c0a36fc2b7833b019a104453f806d0cda001474c85531cba265476580af0a8e193443a8e490eda27bc3f4855d0f2a295c27f8a7515a60202057cb3f00260afc17240ad8c8624e4169882f0992153410c85370d363b2c438855d0f2a39243d18a750129027e0028013167e0afc09880491592) (ReplayFast.packedGroup 6 0x392469a80cd079215bc2088cb514fe0e2400d84ef058a139c01380151a6a13d4018802d013500560268b3b0042157401c8395097a005404583d6803701340058b3b0012351c27a860507920e2465a855d001a102c075842106c600e4017839500f60ab428784e7038a009c053401380162cec0048d47167e001c662800d0cda01843ef8dbf11e60b0c009826f04d208a469a856f196a00b459d800b00122cfc0038cc5002609a403087df05e20034336826f045211a4161803500360afc0f080290c9a05ba01ac04d167636fc0048d47167e001c6628119002609a42b784f5019a104453f8605054a0e840068469073e00bc0778e48805b2cec2108cdb14ee2ba42ce85cf0391006e59d8cb50ade34d46df8d470a1e336c53b859d0b9e258448c401380162cec0048d47167e001c66284f505e200346df82c30026008459d82f113d1004e00983a9099e0fec07581f1005236042b78361004201346df80091a8e2cfc0038cc509ea0464178800d005236041808a7f03460e842ae831f1c92107401c401380162cec0048d47167e001c66284f50c0a0464009856f001a0b0c00d80eb03e210446df8a7f054a0bc405f831f196a34d4724842107120354016402980421074046401380162cec01480091a8e2cfc0038cc509ea181408c82f1001a19b46df8469058600fc00980bf0b520c7c69a80cd057e113c72480890ade193453f838900a6101c2628035014a01dc02f836501460cb2029c00b167632d403387ff01e61084016839500f611dc073403f9676002c02680290012351c59f8007198a046427a800d1b7e157403382c31d56360401f80590602068c03d84b314fe3a642b780f303e20d841d0823100a900b6026855d007100a61788086801b2cfc00488f315ca19b4030800d019218c2004cb4300122cfa003c0211686001c1d582f10839001e5a08b4305e2024c6c0800708d2002407780bf1c9234d40268d470c1609dc12788550602186c2ae8dbf005a29fc047400791e62d0c03087df00520024007806512ca121c00340298cda19e4581806100521f7c57288f300a601843ef809f01f2003a04fc06113a62b94479846e80a7040455d800f0f96014c2f583e305b1024e1d5808c811f0e2401c408d96860bc43368469159223cc0f0808f017e193415f82fa80c300840058b3b198e05f465a86f906722d0c04980d1167a02342b784110012351c5a083e11e163a642348f1b043e0bc42f4881d05ba392430d85a11a6a0efc593806113c636fa049cb4300422cf41d582f1083902364798835080a1f6400740618742018203ac29700ad01a6330805680c3165c02bc04d00960204054405196760614005404982ce044201fc03f0015003e0078651167e1c2c57488f314ea01a42e98049167e003c3288069106a23cc2cd8133019626943464049848e1ae406289d3061a09743bb82570202066c38b81db134a1a32007ca13001d00c66c0861c801f2cfc0288dbf196a2cec026800b001e3604663817d049a1be41808a7f07222cf440e8e5d16862d041a18f0b0d2239242a989ef009219fc063819f1d320dd47558ad90aba04440b3837100610126005804d167600840078d81198e05f412686f9060229fc5a086911c9227bc2e98553167a20745a183431e161a3c22683710fd202dc030805701ca20d4492807500920e743c482a7020608444e189d3040d014633c8b3e809b3b2c010c021167d00f6168854d062100e67558e9901d208c4039402f8aba3aac28983b30ad600e2012c46b0ac9007672e8afd1d9639242a987e9098e13fc0728072802b06fc59d400b96760054007800b003a2cf440e8cc71b7e32d41b8823b1681005600e81d5002a15bc6a38d9501b6109a00acb3b0016007459e881d198e36fc4f18561196a0262005cb411686005459f8ae9001600141788469017e00f2005ccb516762cfc78580211d9600546df801d198e05f46c0824d001607540d1840114fe0e8474c8b3d168601447248597009617d46a3881d040a0234012804d03a639740178eab0221023659d801d040a2cfc5a180151d322cf440e8cc700423b2c6df8073050e158c01784e31cba11342ab405b93a2091a028c66d0bea0084021cb3b089623cc1738ae903962524375808d0681002e11d8b3f002a2d0c0048e5d003a331c0be8d81049a008474c8ecb1b7e34d411f8401072229fc321804b00162cec59f80151b022d0c0048dbf003a331c0be824d1a6a08fc1c88e99080229fc321804b1cba008459e881d1d9636540128cb516420c5c0288397008e2954785860100ae0bd452f8115124a010c03a405196762cfc00a8d81168600246df801d198e05f412683911d32100453f86430096397459e881d00423b2c724802f050e2494282805080173c6c3488e490aa61fa452b8287124a1414005809280a3002c03a404380423b2c00540159686005201dc1091681005659d8b4100760acc00a801d167a2cfc1ca870b0dba0664124403b9676154c6ca801d198e05f41938dbf1c920f2400a83211b020934028840114fe2d0425e8f0b0e4201ec59e8b3f00423aac1ca881d1d961c2c2b786dd196a1f9401d80e30daa278c1b180ed00ae010c2a98e49167e02dc59d8b3f1682007459e881d198e36fc6ca805b0c020c5c11d8d3480b73c2c0108ecb00ae3aac04f80e51d5e))) (q (ReplayFast.packedGroup 6 0x160028cc70016000459f80190fbe153c33686b10e160054253807e80172cec0058005198e3314008891312ce0052008cb3f001a002c59d846b1682001466389b511e600440908003003e3c6c1f08cc51d3236fc78580171a6a093c04b824d0b3a004c32a8397008e136200ac9b50029005e5a0844d00460072008c0051426331a002cb3f16762d040088ae90e16006c002800119b6336448884dd01e207e2002c0051b7e005a00ec00b08d6184409e820a803708ec5a04017996a0262009c00d000e0c041c880248023004c59d800d1b7e278c69a8011136a32d40a04011801a2cfc002800b16761bac69a823f1b7e027447989c103be0d843ec800f196a2c841b8859d024211ac66d8cd91222200432a4003968200440018b4280232d0c000800500262cec0068b3f0e162ba46df89e300a234d4479810712561d3c2ce8cb50281000e59d800b002e2cf40018b410566112c033807b072a21ac50582810156009a001c005001a001c00480171d5615746df8b4100a234d4127824d0bd2331c001824b074218a457e80af00362cfc06180c50e1601340398b3f16820004479883515ca03f407a801100b5006e00680050012001c59f8b4100a234d400b8cc700062bf475580af0aba36fc127824d0bd2092c1d08629003a174c1e38001003600da00ec04d00e5004659d802100162cf406383430cfe24ac02285410e9e00444db859f08ad006e4798ae9017a041a00bc01700360014004800d000e00842a98b4100a234d4127824d0bd236fc72483c90c4a00a438d830114fe007200bccc50056153c00b401b801600845a0803b05c62cec59f82b308960b9c03d839500662d1418780010cda14fc468801a805700140068007001236fc5a080511a6a093c12685e90006092c1d08afd0076392438d87e9005d005e662802d005600140068009198a00b46df8b4100a234d4127824d0bd2000c12583a115fa39243f48017005d00ae5a08b3b167e112c173807b072a00ac16780330d6e2d143ef8228805700841644017800e2cfc41a836b14d60fc409889b511e6005c3e9802a802f2cfc003883506d629ac2a585d307e204c44da88f3002e19cc341802a805b001400680091b7e2d040288d35049e09342f4800304960e8457e8031167e16ec2db802d076900c672487e9167e16ec2db89b511e600bc5728311020224ac089402f809a3c6c5a083e10aa63c2c03e402d8d222d02014cd35012d009e59f870b0002242200ccae107e5000e006817d049a08fc1808a7f1b7d000659f866d16822cfc0058b3b004e00642368a75000223cc3ec8b0916061bac016896712c200a4489880b00d6155417280e30ca61d2400184d90caa0ffc4db820d0426034a016ca7508da2cfc59d800b0fb223cc3a5825d0dd62ba440585550da204341858827102e01042e3820d041210341ff4029967e002c59d87d916122c0c4b2896312be259c4898029001616744da8a7508da23cc32986450caa272c050402984ba1b5c26f4027967e000400c8a6f0fb22c245818b3d0b0a009c4b181b3101217fa013cb3d0b3a23cc574874e80032cfc00c8a6f11e61f645748bdb16122c0c35d80290042002c59d801910d6009c17385cd071a0bac00084e7086a01bc2fc86ef08a2163c0388085042a13140274027800e0084006801914ea1acc6ae8dbf168208ec69a824f012e09341c8830114fe00741b08027164100a659e85850b3a1d640d885210e9d009e59f86bb14de23cc3ec8ae917b62c24581859d0eb21d3c4af8521093a06c4035401b800e20b4426847a803300646df8007001a351c13b801b0052001c006801b1a8e09dc0598391060229fc59f87d90dd6003c78d8026805334d4127885507220c0453f8028804b29fc3b68056803300bc59d800b003204d4082802480332cfc59d800b051a1f64375800f10d611ac090801901fe08b4322813b0aa2153c041802d0b3e10ac06e82d701be03845a08091027a13143ff8610805b2cfc07f87d90dd6191409d86cd11e62ba45ed8b0916061d3c3ac895f0352127405d894d111a296c2eb4019801a008459f800b16761f64375800f10d63c6c7558dbf1a6a093c1268097060229fc0d1828d103a2ba4469802d01ee151c09d874900322cec003804d1b7e15744da868517c6331c0a78853054e01e474c838f073232d402e810e8033253441b803105ce17341c68001086a006434786ef098a1144038804e80632cfc00380f70fb2151c09d864b08d614e457c88531082088422381e10dde0004150881f093100be59f8b3d136a153c47987d90dd6116c4e080950c9604ea012c45d004a19fc130836f02d21a1a016cb3f1676002c3ec86eb11e62ba4295804105ca1c5c3a7874b136e167c06785510d9604345a04029967e001c01087d910162d040148b3f10f21f6440582e511e62ba42cd874e805300a459f88f30fb22ba45ed8b09160620d40078651007a16543ae875904ba04044d281dd07c500a6021801c804f00240028afd16823c2c02883e11d3201a200dc0051676006c59f800b11e61f645848b0314c2153c4df86c309be1d2a00dcb3d198e207465a8098802b167448c4013843e002a006cd81000b001c00240099cba001e5a08b430016004c0048d47167e001c66284f50c0a0464178800d0cda01846df88f308d20b0c0778453017e) (q (ReplayFast.packedGroup 2 0x23cc38581070ca21d740608abf134a19b4155400f801e1f6459f400b801a2d0400583e11e3600140018e991b7e3c2c11d8d35049e09342f48011050a0c02008c007001229fc036807480170034004804d000e2d0411d8d35049e09342f4800500063a646df855d11e63c2c755806314fe01b434882970091) (ReplayFast.packedGroup 1 0x5a18009001a013400380031d3236fc0058d4704ee07541c88005060229fc14b804b000202040394001967e1f640058001001e2cfc1978ae5106a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8041000a0a0000080a0001000000004000084084000000420000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8041000a0a0000080a0001000000004000084084000000420000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8041000a0a0000080a0001000000004000084084000000420000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 58, 86, 91, 98, 103, 122, 156, 173, 175, 183, 205, 207, 213, 215, 228, 234, 243] 0x8041000a0a0000080a0001000000004000084084000000420000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j16.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j18.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
