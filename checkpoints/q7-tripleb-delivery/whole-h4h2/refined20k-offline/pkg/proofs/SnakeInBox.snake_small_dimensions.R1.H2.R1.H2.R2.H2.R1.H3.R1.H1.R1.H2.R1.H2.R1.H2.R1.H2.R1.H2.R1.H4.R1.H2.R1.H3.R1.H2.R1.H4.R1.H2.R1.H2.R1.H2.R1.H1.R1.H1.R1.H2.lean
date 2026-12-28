import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de2bc5382f)) (.fork (leaf 0x1a214427811) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21d432835) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1a632c61883)) (.fork (leaf 0xd619c32863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x4f01e)) (.fork (leaf 0x1422644b889) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf21642b855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63dc798e3)) (.fork (leaf 0x19623c45883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822844f821) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e62d459893)) (.fork (leaf 0x1aa1642a845) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x104a07) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2744681d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742d81d) (leaf 0x128820))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16625449883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f63ac5d8ab)) (leaf 0x1762bc568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e22c4578a9)) (.fork (leaf 0xe615c29843) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d236464889)) (.fork (leaf 0xea19431825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f22e45b839)) (.fork (leaf 0x109159) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e27c4888f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1b435865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023f44087d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da394668ad)) (.fork (leaf 0x12622c41803) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xc217c2d81f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1aa2744c895) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb1d5c2b6)) (leaf 0x1622b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xb615429843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf21dc2b837) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619c31823) (leaf 0x12d82a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22e44c889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xf21642b819) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e638c69873)) (.fork (leaf 0x19a2b44688b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3646b857)) (.fork (leaf 0x1d61b43582b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1b235c2c857)) (.fork (leaf 0x14e29451883) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2022043f879) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e234466851)) (.fork (leaf 0xde1a433847) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x15a29416825)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ba1742d81d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021c437851) (leaf 0x1378be))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1b235c6a8d3)) (leaf 0x1d62bc558a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1622b448831)) (.fork (leaf 0xaa14c22815) (leaf 0xc658523e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d638c658ab)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3346584d)) (.fork (leaf 0xea1a432845) (leaf 0x12f82e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xda1341680d)) (.fork (leaf 0x17a2844e88d) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1762cc5583b)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14224446889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1942682d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1be35c4f897)) (leaf 0x1722a453889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x16e2cc53837)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023c4768b1)) (.fork (leaf 0x19224444809) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba3646a895)) (.fork (leaf 0xd219c32849) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822844f89d) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xbe15c2781f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023c470881)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb5d64234)) (leaf 0x17e2c4578ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xb615c2a853) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea39452865)) (.fork (leaf 0x1ea1d432855) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ca334628c3)) (.fork (leaf 0xe61ac32863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x6a054)) (.fork (leaf 0x1722644a889) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21642b819) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63cc718b3)) (.fork (leaf 0x15a2444688b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21a432829) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1c22844e891) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1aa1d42e855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1a233464851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1422741081d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1742d84d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1a625c49883) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1b23544c859)) (.fork (leaf 0x10a16f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f63cc5d8b3)) (leaf 0x1d62b4558a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e22c457891)) (.fork (leaf 0x1a61cc2d853) (leaf 0xc4581300))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1021e43a859) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a2334658c5)) (.fork (leaf 0xea1b434865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x19222424809)) (.fork (leaf 0x13a26c4681d) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17a2ec5583b)) (.fork (leaf 0xf61742d84b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x12223c46889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xe21b43282d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1da3345688d)) (leaf 0x16e2bc548a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x123896))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1de3ac5786f)) (.fork (leaf 0x18624c41803) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b235469895)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10760740c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfe17c2d857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc70881)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023846e8d9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11a804)) (leaf 0x17a2b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1622bc56891)) (.fork (leaf 0xb615c29843) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1181e9)) (.fork (leaf 0xfe1dc33837) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1a432863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x10613f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17627c4e89b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1822e45b839)) (.fork (leaf 0xf21642a849) (leaf 0x12689c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xde1ac33863)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x122814))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da3ac668ad)) (.fork (leaf 0x2022043c871) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ae35469893)) (.fork (leaf 0xde19c31827) (leaf 0x131832))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x620bc1682b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1aa2744a893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ea3cc728e3)) (leaf 0x1d62bc5582b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1aa15429815) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ca1a432845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7a0d40e815)) (.fork (leaf 0x13a2544681d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a228448889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1f23646b899)) (.fork (leaf 0xde1ac3384f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2dc578a7)) (leaf 0x1722c454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x16e29c4b837)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63d4798e3)) (.fork (leaf 0x11e23445883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d21c434867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde19c27847)) (.fork (leaf 0x1c22844f899) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x2023045c8b1)) (.fork (leaf 0x1021842e821) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x85)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e63ac718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x13a844))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb7d68236)) (leaf 0x1de2fc588af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1de2fc5782f)) (.fork (leaf 0x2a0340380600a213024010) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da39452865)) (.fork (leaf 0xfa1d432835) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xce19431843) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x6604c)) (.fork (leaf 0x1b22644b889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21642b855) (leaf 0x12581a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a432849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb215c2a853)) (.fork (leaf 0x1822844e899) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1762dc59893)) (.fork (leaf 0x1aa1642a815) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c2344668c9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742d855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13625c49883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23646a899)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62bc568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 87 [95, 119, 23] (by decide))⟩,⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822c457891)) (.fork (leaf 0xe616c29843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021e43b839) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d63346588b)) (.fork (leaf 0xca18c22825) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1322240c809)) (.fork (leaf 0x13a26c4a81d) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1722d44c839)) (.fork (leaf 0xba16c2984b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e23c4580f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee35c63857)) (.fork (leaf 0xda1ac3282d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x17a2b44e88d)) (leaf 0x15e2a4538a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea2f45a835)) (.fork (leaf 0x1ae15c29847) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e23bc758af)) (.fork (leaf 0x18622c41803) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e635c69853)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc217c2781f) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023fc778df)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e61cc31833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb2d5e2ba)) (leaf 0x1622b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622bc568a9)) (.fork (leaf 0xb615429813) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239454869)) (.fork (leaf 0xee1cc33837) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1aa33462845)) (.fork (leaf 0xe619c31823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x640a813024043084)) (.fork (leaf 0x13e2744d893) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b21642b819) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2744888d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c63857)) (.fork (leaf 0x1d61ec3786b) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd219c32863)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17a2d459835)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x2022043e879) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae354698c3)) (.fork (leaf 0xee1bc33863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xde19c17827)) (.fork (leaf 0x14227c4d88f) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1aa2644a893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021c436851) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62ec578ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16e2d4598a3)) (.fork (leaf 0xea15429815) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d638c5586b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3746688d)) (.fork (leaf 0x1ca1d434865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10a139) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1a224446889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1da1b42682d) (leaf 0x114621440))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x14227c4e89b)) (leaf 0x1622a452889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x19226444809) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235462895)) (.fork (leaf 0x1d21a433865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda19426845)) (.fork (leaf 0x14227c4e821) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x2023045e8b9)) (.fork (leaf 0x10aa13) (leaf 0x12b826))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x20238460881)) (.fork (leaf 0x16e27c4b893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d439835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb6d66234)) (leaf 0x1622bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xe615c2a853) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf21dc33857) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ca354628c3)) (.fork (leaf 0xd619431823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x79072)) (.fork (leaf 0x1722844c889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf21642b849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f63cc69873)) (.fork (leaf 0x15a2744688b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c69897)) (.fork (leaf 0x1d61b435863) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822844e821) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1aa15422815) (leaf 0x121892))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c234466851)) (.fork (leaf 0xde1a433863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7a0d416825)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ba1742d84d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1a626c49883) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021c43786d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ea3946a8c5)) (leaf 0x1d62b45588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e22c457831)) (.fork (leaf 0x1aa1642a853) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021e434859) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x19a32c6288d)) (.fork (leaf 0xda1a432825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10210418821) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2744d81d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x17e2ec5983b)) (.fork (leaf 0xf616c2984b) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16224447889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1b43284d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x17a2d44e895)) (leaf 0x16e2bc53827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023c4778d1)) (.fork (leaf 0x13224444809) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21a433865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c4e899) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f460881)) (.fork (leaf 0x16e2644b893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb4d62234)) (leaf 0x3b05e0b015a2a85208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1622bc56831)) (.fork (leaf 0xb615c29813) (leaf 0x11e80c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b234464889)) (.fork (leaf 0xda19431845) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x12620c09803)) (.fork (leaf 0x1762744d88b) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1722dc54839)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13e2444788b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c69897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110619430))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xb215c29817) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x20220438841) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e635469893)) (.fork (leaf 0xde19c23827) (leaf 0x105603262))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc217c2d857) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1aa25449815) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x138840))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb0d5a2b2)) (leaf 0x1d62ec5588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xba1642a815) (leaf 0x120810))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca1d436865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x1ba2744a81d) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc21742d855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1bc3384f) (leaf 0x115623444))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1da3ac568ab)) (leaf 0x3a05c0b015229852028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc21642b855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f63d4798b3)) (.fork (leaf 0x13623c45883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ea35462855)) (.fork (leaf 0x1d21e434867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xa213c2684b)) (.fork (leaf 0x1822844f891) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1021842c821) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x87)) (.fork (leaf 0x16e27c4b817) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da39471865)) (.fork (leaf 0x1ea1d439865) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb8d6a236)) (leaf 0x1de2bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2bc4782f)) (.fork (leaf 0xc214426849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da39462865)) (.fork (leaf 0xfa1d432855) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c632c61883)) (.fork (leaf 0xe619c32863) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x5b036)) (.fork (leaf 0x1722644b889) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xb215c2a819) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63dc798d3)) (.fork (leaf 0x19626c45883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21a432829) (leaf 0x10c611266))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1c22844f821) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1762dc598a3)) (.fork (leaf 0x1aa1d42c855) (leaf 0xca58d240))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021f43685d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x130830))) (.fork (.fork (leaf 0xca12422843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ba2744681d) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba16c2a84d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a625449883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3382f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1722dc5a8b3)) (leaf 0x15e2b45588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1622bc54831)) (.fork (leaf 0xe615c29813) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f63b4758ab)) (.fork (leaf 0x106a0b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d6334658c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12222408809)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1722d454839)) (.fork (leaf 0xf617c2e85b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e27c4788b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xda1ac3284d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2d452895)) (.fork (leaf 0x1ae17c2b853) (leaf 0xd259d338))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14622c41803) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x106605262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x720dc1a833)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xc217c2b84f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61cc31853) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb255d2b8)) (leaf 0x17a2c45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xe616c2a853) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239464869)) (.fork (leaf 0xee1cc33857) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca354668c5)) (.fork (leaf 0xe619c31843) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2402803004003004)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b21e42c857) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e634c59873)) (.fork (leaf 0x15a2744888d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1d61bc35863) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x20238440861)) (.fork (leaf 0x16629451883) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1171b3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2022043f841) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233448851)) (.fork (leaf 0xde1a433827) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xea1941a825)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba1542681d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x16a2644a893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021c437831) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762bc5588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 24 1 5 (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1aa15429845) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3346288d)) (.fork (leaf 0xea1a432825) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2844e81d) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x105139) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16224446889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1da1b43284d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee35c5b897)) (leaf 0x1d22a453889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15226444809) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xd219c32829) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb212423809) (leaf 0x20230440841)) (.fork (leaf 0x1c22844f89d) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x118a2f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c460881)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb6565234)) (leaf 0x1622bc5588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xae15429843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ea1d432835) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x19a31461845)) (.fork (leaf 0xd619431843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x6d05a)) (.fork (leaf 0x1b22644a889) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b21842c857) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f63cc698b3)) (.fork (leaf 0x19a2444688b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee1cc2b853)) (.fork (leaf 0x14227448821) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e62dc59893)) (.fork (leaf 0x1aa1742a815) (leaf 0x121812))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021fc3783f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c234466891)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca13424845) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xba16c2681d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16626c49883) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x10c16f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ba354668c5)) (leaf 0x1d62ec568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1622bc48831)) (.fork (leaf 0xb215429815) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1021e43a839) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba344668cb)) (.fork (leaf 0xda1a432845) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2744d81d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f62f45d83b)) (.fork (leaf 0xf617c2d84b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14224447889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21b42682d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x17e2bc4f88f)) (leaf 0x16e2bc538a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1722dc53897)) (.fork (leaf 0x1ae15c29817) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023c4778e9)) (.fork (leaf 0x18628c41803) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba35469855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x17e2dc5783f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023fc60881)) (.fork (leaf 0x13e2644b893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x139842))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb4561234)) (leaf 0x1da2f45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e22c4578ad)) (.fork (leaf 0xe616c2b853) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x104131) (leaf 0x1de3b4758e3)) (.fork (leaf 0xee19c2b837) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b232462889)) (.fork (leaf 0xea1b432863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x10b13f) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d893) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b21642a849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2744680d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110619268))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee1cc33863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x17a2e45a835)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x122894))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3ac6686d)) (.fork (leaf 0x2022043c861) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1bc33827) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x13e26c4781f) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1822fc5b8af)) (.fork (leaf 0x10815d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc758e3)) (leaf 0x1d62ec558a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1762d459893)) (.fork (leaf 0xea1742c855) (leaf 0xc8589310))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f63ac5586b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1b432845) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xba1540e815)) (.fork (leaf 0x17a2744a81d) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1622bc568ab)) (leaf 0x1d22e454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63d4798d3)) (.fork (leaf 0x19623445883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ea35462895)) (.fork (leaf 0xf21a433849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd212422809) (leaf 0xee19c2b847)) (.fork (leaf 0x14227c4c821) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x202304588a1)) (.fork (leaf 0x1021842c851) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e63ac71863)) (.fork (leaf 0xea1cc32835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb8569236)) (leaf 0x1de2c45788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de2bc4782f)) (.fork (leaf 0x107151) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea39462865)) (.fork (leaf 0xea1942a835) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1aa334628c3)) (.fork (leaf 0xce19431823) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x6704e)) (.fork (leaf 0x1422644a889) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21642b849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x13a2444688b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21a432849) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba16c2a853)) (.fork (leaf 0x1422744c821) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1aa1742a845) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021fc3d86f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e2344668c9)) (.fork (leaf 0x390360680ca18822024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xee15c1b817)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xba16c2a81d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16625c49883) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23646a859)) (.fork (leaf 0x108a0f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762b4558a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 87 [71, 119, 23] (by decide))⟩,⟨(bitC h 39 0 3 (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822c457831)) (.fork (leaf 0xe616c29813) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021e43a869) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d63346584b)) (.fork (leaf 0x1ca19431825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x15222414809)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17a2ec5983b)) (.fork (leaf 0xf61742d853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xda1ac2682d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ba3344e88d)) (leaf 0x16e2a4538a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xee15c29817) (leaf 0x123816))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fe3bc758af)) (.fork (leaf 0x14624c41803) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b2354698c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1cc1a833)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17e2dc5789f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2744a815) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023846f8a1)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb355f2bc)) (leaf 0x17a2b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822c4578ad)) (.fork (leaf 0x1a616c2a853) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0xfe1dc33857) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ae324638c3)) (.fork (leaf 0x1c61cc33863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e2744d88b) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1822e45b899)) (.fork (leaf 0xc21642a849) (leaf 0x12681c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x2022043e841) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde19c31847) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x103145) (leaf 0xee19c1b827)) (.fork (leaf 0x14227c4b81f) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ba1742a81d) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x16a2744a893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c436831) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1da3ac728e3)) (leaf 0x1d62bc5588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 41 [42, 45, 105] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16e2d459893)) (.fork (leaf 0x1aa1d42a853) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63ac658ab)) (.fork (leaf 0xf61cc2d83b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xd219422825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc611421803) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2744a88d) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16228448889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21bc3384f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x17e2ec4f89b)) (leaf 0x1722a452889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee2dc53897)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x124818))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1922a444809) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3746a895)) (.fork (leaf 0xe21a433849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xea1942a845)) (.fork (leaf 0x1822844f899) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x2023045e8b1)) (.fork (leaf 0x1021842e859) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1d439835) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11b806)) (leaf 0x1de2c4578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xae15429813) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a4728c9)) (.fork (leaf 0xf21dc33837) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa334648c5)) (.fork (leaf 0xd619c31843) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22844c889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b21642b849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e638c698b3)) (.fork (leaf 0x19a2744688b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d61b43584b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1b23542c855)) (.fork (leaf 0x1c22844e821) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e62ec59893)) (.fork (leaf 0x1aa1d42a815) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e234466891)) (.fork (leaf 0xee1bc34867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda19416825)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1822f45689d)) (.fork (leaf 0xfa1742d81d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1a62cc49883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c23746689d)) (.fork (leaf 0x1021c437869) (leaf 0x13783e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1da3ac668cb)) (leaf 0x1762bc558a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1622b454831)) (.fork (leaf 0xea1742a853) (leaf 0x11f88e))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1021e42c839) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ca1b434865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x13a2340e80d)) (.fork (leaf 0x1422744a88d) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12789e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a224447889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b43282d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ba3544e895)) (leaf 0x1622a453889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17e2dc59837)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023c4768d1)) (.fork (leaf 0x15224444809) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21a433865) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c4e891) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xbe16c2781f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023e470881)) (.fork (leaf 0x16e27c4c897) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12163b272))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb5563234)) (leaf 0x1622bc558a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822c4578a9)) (.fork (leaf 0x1a616c2b853) (leaf 0x11e88c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d234464889)) (.fork (leaf 0x1ca1b432863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1722dc4c839)) (.fork (leaf 0x102159) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2444788b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ae34c4b857)) (.fork (leaf 0xe21b435865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea2e45a895)) (.fork (leaf 0xee1642b817) (leaf 0xd159b244))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x20220430841) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e635469853)) (.fork (leaf 0xee19c23827) (leaf 0x105e04262))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1822fc5789f)) (.fork (leaf 0xc217c2d84f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023f47a8bd)) (.fork (leaf 0x16a2744c895) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e61dc39863) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb155b2b4)) (leaf 0x17a2b45582d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1aa1742c855) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x102a03) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda19422825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822f45d89d)) (.fork (leaf 0xc21742d84d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13625449883) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23646a859)) (.fork (leaf 0xde19c2782f) (leaf 0x13683c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1de3ac578ab)) (leaf 0x15e2b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xb215c2a849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15623c45883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x133836))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba16c2684b)) (.fork (leaf 0x14227c48821) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x18e31461883)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x4e01c)) (.fork (leaf 0x13225c4a889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239462865)) (.fork (leaf 0xf21d432855) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb956b236)) (leaf 0x15e29c4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e52218cb0d107e2acc54b442f86561e6c3e48794885b087416d442b85b62dac16b4427890611fc1914425884a2c5c10882011015109610282171015108e04982e701d910564d6841488432c2c26584b1084a109c18f4417856a261420ac9b10649104e37486e501e2103608d811d06450f9e4aa895906410ad64c082b513090f6620a8411063d0f5e1f483ef06450f567c98fa2871f0e3c6fb43d3871e37d21e7c38f1be50f361c78df086a70d4c68743cb86a634321e4c3531a150f1e1a98d0887730d4c683437786ee34021dbc37719fd0ed61bb8cfc87670ddc67d43b186ee33e21bdc37b19c50ebe1bd8ce0875b0dec66f43ab86f633721d4c37b19b50e9e0058cd287130e2464043a5871231fa1d1c38918f90e861c48c7a86f30de4630437f86fe31421cfc37f189d0e061c08c4286eb0e04620436f98660dbc1ba8c24873b0dbc610417b95f605ea059cafb0165016657d8058873713345854399960202b40874397883a0c7a1cacb070b720e4e1b583da87230444580438f9bd6000c6f6438d911622344478891064a252c4a78b1887172c04583804907c6019c08843859602043c016811286fb27dc4fc832086f7335c1958cd886ef33d467b87ac86e733945a88ce6834f34440d38d1286a7340c1998d048693330c6608b491931002e642800b070e0e2465e834918e23204648800b07120de465e8349197e32946538c99191a31fc1c58c6e869332bc6568c67168a31a2005c38d071e0e24641838718ea0e14632837f18ae0df41a9837306ee0dec1a4800b1f423e7c5f3400b80162fd21a4c34918050dee1bd8c0c86ef0ddc60d437386e630aa1a9c35318750df61be8c48871f321464a438d87120e1c1bc8ca9195632646428c91190231cc1c5cc6118b22cf462d436f86de303c1938c1086df0dbc609438998ee0cc463c438786f20e146314379870e0e241bc837506de30d461b8c2f1846309460f8c13039630421c4c38118890e1e1bf8c52870b0e141c0837d188d0e161bf8c54870330f41968c3e86ff312c1948c4c86fb0d4c1bc8c3886a70dcc1a98c2886e70ddc1b98c1886ef0dec1bb8c0a86f70dec1be8f9f1f3a2f921bec00b17e50dee1a48c0086f30d4c1ba8c2686a70dcc1a98c1686e70ddc1b98c0886ef0ddc1bc8f9d1f362f8a1bcc00b17e10dde1a48bfe86eb0d4c1b78c1486a70dcc1a98c0686e70dcc1ba8f9b1f322f821bac00b17dd0dce1a48bfc86df0d4c602836f06e63e5c7ca8bdc86e7002c5f5436f86922fe21a9c35306de3e647cb8bde86df002c5f6435397f60d2657d8bf680172bdc5f4400980122e8c005433f80122e84005433d80122e7c005433b80122e74005433980122e4c005433780122dcc0054335800a2ca40034333800a2c9c0034331800a2c94003432d800a2c8c003400380022c84001432b80022c7c001432980022c74001432780022c6c001432595fa2be458a432395f62bdc589432195f22bf4588431f95ee2bec587431d80162bcc004431b80162bb4004431580162bac004430995ca002a180cadf00150bfe566800a85e329bc00542eb94da002a166c9e900150aee4f2800a8573278c00542b7923a001a15ac91b000d0a7e48c8006853b240c001429b9202000a14cc8ff00050a5e47c800a852b23dc005429391ea002a148c7b9000d0a0e3d8800685031ebc003427f8e22001a13ec70f000d09ee386800684f31c2c00342738e12001a134c705000d099e381800684bf1bfc003425d8d9e000a122c6cd000509063628002847f1afc00142398d76001a11bc6b7000d08d635a8006845b1abc00342238d5a001a0f9c6ab000d07a6341800283c71a0400141e18cfe000a0e6c67d0005072e33c8002838b001c33b80048387001c33a8004837f001c3398004837b001c3388004836f001c33780048363001c3368004833b000c33580008327000c33480008323000c3338000831f000c3328000831b000c33180008317000c33080008313192c00441878c9200220c2c6470011060e3158008830318a400441798c4e00220b5c625001105462eb8008829b1754004414b8ba600220a4c5cd0011051e27e8008828b13ec004414389ee00220a0c381000904be1bf8004825b0df4002412b86f60012094c3790009049e1bb8004824b0dd4002411786e60012086c36f0009042e19b8000820f0cd400040ff8662000207ec32d001103e6195800881ef0ca400440f586460022071c3210011033e18f8008819b064c00240cb83220012064c18f0009031e0c68004818b062c00240c383120012060c187000902fe0c28004817b060c00240b18302001204ec1510001026e0a680008133052c0004097828a0002048c0cf0009023e0668004810b032c002407d8192001203dc0c7000901e6062800480ef030c002407581820012039c0bf000901c605e800480df01f4000406d80f60002035c075000101a6038800480cf01bc002406580da0012031c06b00090186034800480bf019c002405780ca0012021c063000900b603080048057017c002402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1a1619486dd0da101fe194808700fd1a0e52286818b822c1a0a9c32b0a0e05740a940a78652029c03f45818652160233fc3290e2a160226fca6909be15aa25cc32b097119f619480ab00fd13f619484fc8683000c1a28505068119ee19581ab02e6054a33cc32908cd0c5e18883168cef0b9c21645d9904608346618cc10ef617a409a45778b6e0cec2bb83f50bb1103e23a8b7b08ed022e19480a9081e089c045447380e6023c239467585aa2d7416c4195824e04bc2a34163866615cc0b781ff02c60652088c1110229034619880d08bcf179c586467380062412322c33f0c8912de25b8b0a8ce30cc4389417b8f5a05ea059c0af016519be00183408cdb2504582466b927e2c12334c32b02a513fe19c84fe8ccf0ccc3de4665865201fa1ddc3bb160900be193802e87070cd41c1466386660652330c33b0bb1197e1958794865f0cdc19743dd87ba2c1a1e0c3c116090ef61de8b048cbb24dc582465b92722c1232cc33f15c5195e49e8b0487cb0f9458343db87b62c1a32aca9d1619194e0048ae68ca32a54586464f953e2c32326ca9b1619192e54b8b0c821f043c58046498eca2c02323c3290da1190e3b48b008c831d7c58045cb8ec62c022bdc0090c9d0eb62bb857b162d0e8e446845087030eb41c08ccb199a330c6608349024632b465983a2870319042e58c850702327c64383a10b4e16ac1cf83750b920e7460e8b2f183d19062e58c99074732741d14631843a18be18282dc8c5b1344224462b9a8620746a2411382262c02314c12101d5189e5228bcf147917262e48c30899b13347b34625899a3d922e5c5cb197116ae2d58c5c8b4f169c63541a1834206a41cb4621960a00f403483bc8c3f244c4ea89808c2b24ec582460f9e8617047a2460984a62d4c12b46038b7a16dc58b45ff899613445828913131117f672f83f11cc117e66ca88931b2d17de75889b31d6517d66ca88991b2d17c61c283228bdf2c141dd8127077917b658585eb87b2131c25b45e99056085419283350645177e6e883111b9d176e6d18d951b2e2dba2ebc9bf16310efe1df8b048bab0dac2b545d3960a0f0e1e18b2d077d12d620484b48ba326bc4d58b188b9f0d2c2b885468b9b03c459680ec8a1b2a6c4ab44358df610d2240c9250d2224e223ec7c90f9a0c82188c31111de2c02236c2e905a90f862368b0c874f0f8458343878fb61f74190437b8b7e14321bcc3270d090dde3eb87d106410dce240847d162d0d4e72f84011cc1002e1b985cd06a60ddc1bf8cf306f6002c6428379191a0e9c1a48ca080170e9c1a48387194a32ec0058cd48b9b069c68e43739a5e34b42e683731a3d17361bf8cef076e0f2c1d7c1a71a350dfe1d785cd0b9632ec1bf8387194d173666885cb196e32b46578ccf19862d2c66045cb86fe328c1d1cc8507030dbc644437f86de0de4647436f8746172c2e6837f070217241b745cd8b56317a2e5c5a718d917262e48b01185e1a9c61645c9985a015461745c59bba0cdc6ef45b59c2e0cd470c45b39e72139479d44cd899a3d8c2fe8f60899b133458643a59f060cfc7c243899f1600247c6438786f2324c1c485a7070e31c21bcc3a50b6616ac1bc45b38b4e31ba2d5cc59012a316a1b6ce0b06da38222d3cc67015e31a2045c08b00fd166e34789388b2f2c3455888391539163e4e889cb163116360018345068116064ae86d90da115fe38a8717064115f65288a42847320341408239064915e64bf8bd3130d157e10b8b1685032024140880c8a6b3ac475989c68a6708540e74527961a2a545e98a9c872f10641cb4251812201f41284523947e2efc52345218bda2c3228acb0707ae0c8c289c0490881045e237811708e914361b585608a172c1c02783da885310a458542218ede0c9210fc21f04420c7a284c16103fe075a27ec22100fd13ee282854509f315c42b9832289ef25244a9832489e726145e6898689e302fc066856689df0b5416e8b71117513b6145832289d7024c07444e99386272419244e784a22ce412a44e58b66296c58244e38ae6058c2a344e18ae6058c2a444df86d62c1a26ec3630ae2136e2b58b550ac91366199857302c608340ca405580aa2c1a26bc363091e11c226ac0bd064513367b08f631569132644d8895163113164088bab101d130e49189f7147d0f7e1ef8b06897f35246af428f9b2a0a3c6cb44bd921e0c9208ac1151601033e06780e30499115e560845689731e743ca44b39e9a0cec7a744b196d20b52242ceb1090a3aca257c325095b243c4c444ab91ce23ac1c8411196022d0408844a9961612cc5c384ae815f02bc37e8b00894b3a0c74c44a39dde0ce477844979eda125a250cb010616044224dcb0b0933106c257445b88b63dda24bc45b1ee911b62f88b670bcd11ae16b8b6505a5119e38a86d088cb12c4585417d8b8e05f2231c8171021118679085751e4509f613f827d066e205c47e445b9ee20cf47b94459909e2134190445392c6114a22bcac5163111564258849064102de00c80b6848b0914190445392c20c82228c887178e21fa227c8091776202a225c4af161511262598b0a888f2afc5618b18888b102425b44438ace2dec2b44441960e0f8c5bc83de87c70f8c583443d908e2c3221dc33d0c6110e618582da886f150c2a580c70ae20c8a21acac710f910ce195883f0f36) (ReplayFast.packedGroup 6 0xdbe37a887c86930dbc1a4839c86eb0e940208374905f38f472948079a8620bc6a2480583321ffa239c0ed01d211cc02f8322900703b402f80e8840f350c1038d4490033ac424a8eb28fff0c8c38587fd80721cfa3fdc61b06d611bc5c8847a8eeb0df43ba47f38aca2de42b447eb913e0c923f3c08d09f10d561a88af706a91f8e27287b08fbf023415186088fbb350c4158d448f9f1874309864c8f9b35ac6b942918f52204414888868f931ea4442829110211f0e0b3824e8ce727dc33947bd96f6159a3ddcd95113e365a3dcc0d3022913a675884e91d651ede134825f13091ed613f827313091ece09b83228f63059c2a447af94b228fa3d3c98904f226023d1c7a9074519ce48386728f370bf418787648f3318342b785648f2f08bc118831e8f2b0bf416b4793844a089c18f479185d2066416b478f9a86208c6a2478d9dae275476c478b9bf20d446fd47658ade1d92141cac70df610d414188828ed71b3437f86cf1d9e1b441e6876a8473222c11c4789921e19b415b89888f0f2ea433546e9864a12b64e184ac82771ba437280e8826b330c660813502760c8a3c2c65f06411dd619087970cbd08e64488b18845b3aa475e4081810219920dec1bd036208b411c471580a21c523b7c47d147d1dae36e8f030ece1da67868f191e4d1d9e2e483d308b6177c1d7849707951d962b68b168ec7223c19247618f5a1582186c30d162d1d7e6b98d888ebb296430a46578c2a2f2c32b47598db6191a3abc88f11051d56348832085a70b4c5ad82d88ea31a2c1bc474f8f52223444245cb8c862ec42e542358cb608d433644af882e105437184ae8e9b1054192890f130d1d2e3ec846c85c70b8c17c82d88c3f2af430f474986421cc41bc47098c26187432842f18ac211bc3d680af08a108ce119870885d70bac1788a408e8f23043a1c7c111751cfe0e98b4f03b104fe0d981b5072d04f609f813d162d1cde377876d0ed51cd634783788e631f4c3e783208e5f1a441bc47278a0e141418f44eb806613aa1e0c31f043e0f0228bc9fb0a2e2c3227ec41d09f90f060ad81970cd10ef61de8b75078109ee133827b0c911c9646087cb11751bae37586888e472ac432544eb85e613aa38ac033033600ba389c3690cdd1c461a3866e8e1f16c40b381cf16b20742386c1d90e1707fc1018322869f2c141a785b107751c2618182e903320b7227ec0ab010e13f2383c2f302b60742382cb0d155e27b432547038e3e191a380c9f313ea0c821a8c351122a2c1237fcebd1d7e12147528e871d210fc64a483f116091bf62b7860d0ad51bc619184f902da159a370ce8d1d4d1b5e7468ea08d53399473d463f9c72393a1dace391ca90e861d083b48c47366c6d745e99b3636d22e3c49f1b0917166b78d848b6b35bc6c543b98772357a0d3c1a71a7516ce6918d3a8b57069c69a45a79a4634d227ac4cd0b8a3672266c49f0b6a361a24fc49f0b6635c224fc3b90b5635821dcc3b10772352a1d8c1a7076234da0d3c3a9034e3492233c823041a17a2203c9630dae0ca442086f708cd0cfe469833f13a2298c55d8ae280bb13d402e42b38b8e101a02dc5c700b5086e31182b28173188c05c40198032086a1eac63f093d0dbe1b786a8873b0dbc659839d0b4e33221d4c36f07520f5465a44b3896613322e4c5c909991b7e78f8f2a8dbb3c7479546d19e0a3c42367ced3079d1b367578ec28d973ab476146c99d5e3b02363cead1d811b167418e9a8d873a1474c46c19cb639c235fce5d1ce11af672e8e728d770db4722438f9b760e3a35ccdbd071d1ade6c98da68d6b36446d346b19b2636a2357cd671af51ab66b48d7c8017002c6ab46ab80163552354ccb307510dbe354836f19151aa66438c9e87133dec1c443cb9ef20e221dbcf7b1efd0ebe7bc8f7e86ff0dfc69f439f86fe34f2005c37f001635021c0c39f1a4d0dfe35483af07960edc1c0837f19e11aa61cf8d2a8c4b0e7c69443899efa0e2222dcf6f08b513367ae84cc8bbf3d6431244b39e6e12ca2e4cf3509650f4e79983d2879f3b841e743cd9dbe0f321b6ce0706d90f2670283c8878f380c1e343b59bfe0ed21c7cdcd071d0ece6e583b2875737241d543a19b8a0e822e2cd830b6b35b42d9cd5d0b57351c1dccd330763069c69043a9998e0e720d3c5a7034e0ee41d88ce9198a0ea20d3c1a71a29169e65883d5990e326a1bacc1f06e90e9660e837487130f541c483a51f110e261c48f9087ab0f542d383a51f0d169e1c48f8e896712cc7a585b31e8112ce2598f5487a70f4c7a485b31e7d0f4e2598f52879f0f3c7718eec879f128c77c43cd879a3b8c77543cd89463bda1b6c3cd079e0db470a43cf8b6a388a1e6ce251c610f261e483cd06da384a1e6c5b51c410f267128e2e878f0f1c1e4836d1c210f262da8e1e878f389471643b5876a0f1c1b68e0e878f16d470e43b59c4a38aa1c7c38f076a177c6ed43b58b8a37a21d9c3d30766177c6ec43b38b8a379a1d5c3cf0756177c6eb43ab8b8a37921d0c3cd0742177c6ea43a18b8a378a1cfc39f07920e0467683b4873f069c68c439d873a0f1c1d983ab19d50e760d38d1686eb0e842d385ab073e0dd41ce85c88d4b27d43cf883f0cbd1a5676c839b1dad14362fd860b0a191a4e172816704a9175e7588eb30a6a175a346c4c70bfd1a2619486d50da1))) (q (q (ReplayFast.packedGroup 6 0x1c5a1e1c3c3160908c6118841d0cf9195e32b8b049517141420c83690b190ef61de8b048b6718942d94a8988120dac23b4a878812224a540cab30c99143e2878511063d29f641e864a94f72abc5864a799d9e0f32218cb0d13f210c2539c051005d29c61be865094db29b45864a6f93da2abc3274a6d92ae2acc41c886e94d7255c586479f8f3e197a38bc6a30e2d29a6027811494c32aec32c46878d0e0de2524cb0102262ccc08a46cf8d9e1b42479ca2f14922c5a1d8c3b1132212fc479425380e201d41294a5f811a1732250cb0100a6128252ec07d0122094a03cc079010a094a41bc819106d296e47188ba94af008c01081349493397c5158e60945f398472f83fb160d0ffe1fd83ff162d28ae1ff8b06943f04b41288322943b076459881d694331bcc44f888191062ee44404a178ae605c43f94a1596020c140894a13833e068c18f4a118eca04cc09c84f8941f04b41914a0d89f201ee127807b04a9282e6bf85f91b12367a504cc990751280e35d8db70d820ecc25283c90d8e39043678e570da239b436e8e810b923a5422d8ea911da3af424b8ecf0bbe0f341e98769931a1da2450c02d01d515a6478865289db0a2427641258ac204942b444eb898e13aa2fac8150f5220422d0cd951b2e17d44508b18875b047c09083ad0819167e2d0859e8bb736942ed8d7f1b112806017831e93ff0e743dd832493f70ba40e949f5892610ea109c20f04262c5a310c0a90cc917be2f78621064527ce4c68f0c81cf039c070824e93df075c4a784d493d70d3419149e9809204424f3c32d091e0c8a4f2c0490229278e0b9856093bf270c19249dd82be093a1e1c129025a0f0a4edc15b13b30bcc12749d7828a053458b49cf80760c8a14dc11f065d09161c88073021d07a60f4829b0489273658081130222028402484f8856f19b411a82b7064927064ea891713a526e6580811b0146044a4dbc0e900f203aa44ac409112926d66a18d45041a0854191476d815a11ba110c76d0441031612780c504a526ce3d68564935b047c0908b1682af055c4d4c16d0cd105060a08322934f23943a349059e2a1b742e4845b1e323c9c1e98904934715c41a585409343021403c824c933f059c01bc03710cf068c0e843a986920ea40918cac90c72c2c26584648f1b0ccc19245ab9566219a1dcc86313050dd63c68d3106ea32642d584bf116a0ee23b5c60f0d2a23bc7378e811cd21daa4cec60f0ecd1b3e34a86ce8c4b1e3431243a18f160e821e3c78b078d13d63c6837509ea36d21e4c78b07911aee3c586ba873f1e341cf43818f1a0e020d3c3750f1a069a1bfc78d06fd171e3c683750b8d13363c683750999266e1ba878d0b5526561ba878d09ea36ba4c8c78d06ea0ee21d8c78d06ea0ec21d4c78d06ea0ea21a4c78d06ea0d2224fc78d06ea127c6c546af80161aba356c00b0d59172630785c88967183c25943d38c1e0f4a368c8ef0da10f3634a83cc879f1a5476a83ce931b23bc781497d8e361c741904979898203b24b4c11d007203c24b2c71b0e3a0df24b1c1750cd12586182867692bf0c7c1cb836908dd2556461893a929f074403081d6835b06ac0d6831e92870c8c27c834b0a8916462c884e514811c5e38b87d70e6925060d981b5063d24fe5808113072202a4027831e927b0fac27f8b16927723943ea88ba81df03bc59580ec9273260c5e58984926f256c4ae8320925b00fc179870e9257132c01a80e8924f2c1401a83bc924336541568d96892312242488b16923f2c344238ac70ca11c263848846896b2c2c26384b48ceb0b9c33a491d833e11b248dc8e510250fae1f583ed162d1b9e1eb836107c911361a8844d0dce260248cc093012a260248bc0eb167203ba145c08d0516095a48ac16712291f0e30387c2922b00fc2d881da9223392c5838e6d1cde24362fe8e531c6638f2222cb0b098e1112485ce691cd617f4719863e9213116c482c5df092e23b2481c8e3108a0dba480ca590edd23fe31b8526885710ac29348fd85ce18dc33a48fb961618b247ccb0b11ef132c22448f5881211ba355ca51148d002e3c686ab001623ce1038d3080170e7c00548ef9df6145c77e478d99ca05a4673460f8c1e2c1a34ac6950f1a2c12476cf8107111e46185879091d701cc03880ec91bb15842b281890ec9235e0d1887891a70694467c5b90b392336351872e917313dc22048b785d200cc07448b58c56347a459c36b116316e42b048af80661694456c16703a122ae3d48823102122960d1887091470114018802e8b87170c2dd8a40913713ac3c9447f86c611fc23c41239986048c6604895898e12ea449c36b08f11e263c48b0490f3013c438c033005d19264a984408c8319240f9864090df2c34563864c8ee72b1c30e84788eaf1bbc3ab47718ee21dcc58c486786a21b944c04863975e2622430c1f503de15a23f1ca510fc51a6e582866b0cda1a6c27281d090bf1bd433c485d946a19420d7c1af061611aa30acb0514b6185242dc34710a50a7e30a829f0cb51e9634d81a3005d1dd619083770f4a1dd2429c3670cdd1de627c84428103027c04047778ef21ddc58c4851902a1ea4409484381960c8a3b5ce7f1d2e3aa43b547878f0e19b2053c3f70645022604480a68b3f167c58b4837902a0c923e1c0930f850e960b7857308850e766ca889d1b2d) (ReplayFast.packedGroup 6 0x208c4158324972736545b08d968d0f0e1c343832087c3056c334423788360f820f9c1f3046e2032110c2b504412e4645585f503ad2e3e519864a9717059c39a4b5d872e112a3cacaa10895177e1708794892f177c24b47358c162abc2a146bf96ce1cd42308f2f0b6a17146cf86be9413321450447698e6a2d9c3b448ed96ce23b2501c73516ce280a1d8cb5d190a0ec21c7c73516ce0e3a482cb6712091dae39a8b670ed50dd66428b5d06e91aa639a86a889eb32145ae84f48d8b1cd436244a58e6a12920d3cc85034d171e6428b5d0b8d13366428b5d0999266e642899a932b32145ae8994932332145ae8990897f2d7425f449f96ba321424f46af96ba1aba005cb5d0016359c6be445b96ce116a24bcb67092d2e2639a8e7e8b332d746b2459596ba358a04fc7351d01020e04f80830cc9164e30585fb0c95162e2ca85930b162c1c2cc88ce970f23945c2c6a315591d8e44687629213057433441798a8605e42a344b396ce12cc4844b83851e35fa5c0cda116ff35ac2e24b7d890e0c8a34ec69d0ea117a62f483aa96f71eb44044b7780aa20225b9c03f16e52ac65868ab114f92dce0ae8b718b6207425b7c15f16111c9647188330e492db60478067141d2dae1eb83bc8193032412b415582da05543344b6982ce2c225b3cf690c3a3daa356cb5d1aca1ab22edcd8f0bb52d9627b8b070b720dac1f24b638f5a18743f94b61855a0aa41914b5d9ab208ac6ad43f19cbe0fc47304521961a14842f34b538a962d4c2a34b5b93aa2c125a8cb0b169b132c25b4b4b811a18225a4c6370c9d2d1e4f98f18968b188c1d0478388ee2d1c23c4781998633043c1878116310ea664283a89687218472b4b418b1e19b23d8c5a50f612cfe491892506412cf618f80ab08dd14865cb852096770f5c15183ea932f112422589d5154226224c7c0950126260a320c415131e265c32047db8fb6197a59ccb0b166b130422445cf8696173c5a9854a90cf00cc4334b338f5a2ab23c6c48f13861e32598c7cf08a92cbe30d876c93d727ac2138b2f0645120e24180a3081d2cbe27c83828d870eac6cf8db28d7f17a431183ab0742245471f86bf16221b0a58dc07716352cb62378b8508e110b6172842c963713e44d94ac99636194223fc42708fe11d405183228d873a043618e950d8e3aa43678ebd15922412566c305085926763cd824487931b9458f43b382ea054a1d5c3c907550e3e1e486b11b1e0e3c6d186bb1b6e1b041d984a510c21b1c72b86cf1cda1b747408acd13390e861e483a096530f241d946b987921ae2593c3c9071d2c963038167164715045ca85429643025458fcab313012c7639387e296372f14327478d8f1a0c8a58ac7d511ca20321adc35b0cdd085601c821513f5285658080ad1429280e1e48d790d6236341c787cd140501de23c807708dd2c4e309861d0ca91da671e8e5916221af474086c31d2a1b1c75486cf1d7a1b7453c876913392c4672c891093e3230c45d479f93e21e7a587c1650ae61522476ce911d561b3436786dd0b92116c47684970bbe0f4c7938f1913e629e475e86ff12eb17dc74e47cd9b46176c2fc87cc92e32004274832d09f109e613c897512e20ada2f9c5fb0c26106c11485f29613181c12749fd89ca27f428b85428e3b1a8c38e4b0385222ecc3e448319a8620c46a24aff9cbe39841a980a695fb0cd41924afb907a269a57cc08d01e522c645885b915ef03042b5479d851209523c2c18d03221efc3ce87ab0f092bd61468287162d0286050811295e71eb4217483f907e21041904af19cbe13dc73046678f42223440a866695a32c1c2df8ad095df1a042c58a4495db2a8432849bb921e26ec4c343c99b820bd46df437f87920dfc5758d3886ff0dfc6a84aeb9a8635145b08d308e6b39dc5508e748e3b1c7439a47858e021e123bfcb0706be11e409683e28ef71dec3bf832495d30fdc5834ae781260bcc572c24f16c60932571c04105e60762021c04300560762570c31108d6238a56fc2e7136d2b6626784c1162d0d761ae866e835306a443c4ad78e3e1c841904ad5960e2b4602983da94bb08141008b1684a71b6432340d182ea159203cc07914ba094c068437b86f616fc1b58acf972a158a566ce951e4e3aa478c8acb9d7a2b2653c89f29577347c2d98d4d1a9e081c69885a695730ba4258c4b105ad2ade4c2893907370e6c5824ab585ca1e4c16a4aad86ee2022554c71911752a8e75c8ebb0bee3a7436b46a784aa01ec06483d680ab1a9c02a8b009543107c5854a9f85ce0b5254ec60b15212a6e6ca82a91b2d1dbe5578a908d6f294c3b746b18d6e1ac46ca8d971b1a2dbc6bf4a9785ce08a416e4a958022005c1cb836508dd2a46586864b178e193a546c71f0e420df2506c15f0cf525566568349990a0d224a8cb0b0f17106422546d19cbe39842fe8951160917c61cb81170be101862a381d703a2018427c43c7879e1b421d5c3ab078d0e7e1cf8d5087930dfc6a9436d87921e2c1b68e46922b0f247214861879239021e6ced1079920962748829104a175a294c5290a5a283242dc71912a91046208885a8ad3299c2b447bd85e624522e0cb0706d617042b041f583de07d43de88608ce7248c339474b8faa1d2a119c63704651c5e41d86db0e051c4628283690e2112062408b048847131c211467d924a)) (q (ReplayFast.packedGroup 6 0x26745188f151802102420c8e87094a275c6bf8e4b160e36ac451804f005e071c6a184bf141636cc1d58e3d1222394c04f84b3171239a44858e6117ce0e844948b930c460f245bf49d798720c7c16d83e106220bf43d685531012151402a860107c623cc4eb8eb1140530061728b0b159a35fc6288e33160e16fc1b58e4b08c23c1c7638dab1d3a347c1c0837f0b321ab438984b700ee224c237843f015e3a1c6008c53960e235a600cc39063e0b6c0aa83111801312e46b844518723a1c16d831105fa314c5188f151896129c1cb83ad02aa15143008b1711e618a450180391745312e1b5846f015e312a629c2e505b62b341948b0d08aa059c2c9899d0a8a04142a983e112bd26766bf8b0d08aa392c583816708c23c1c7ab8dab0b2630342a28f151ad615cc2b88d731b122fc46d983ab1c7a2444729809f0d8a12cc5c48e691cbe28bc57f83d11339314661f8c2089d72c2c60d8b070c6e2c34491892508aa2c0434085bf18922e742228e870dea255455d859511ce0ca43b781671662153c1b58e4b08c23c1c7ab8ec71b563a7468f838106fe16643568f2f09d628c478a8c4b094e10645098c4f18720c7c60e83e102aa35fc14887ad13ce202450180551cc22bfc19888b889d736ac68f838106fe1ab42cc8955157616546bc86b1164e1aec5858637161a306c491892508aa2c043408b0718922e741948b310b6e392c3b7816708c23c1c7ab86331d8e06143138593181a1f642a28d6b0aa635cc2ed8db71652218472b86bd09d630e41f08c37986e0c7a627c8a30066229456f805509f231364d9880898970dac2308dab1d3a347c1c0837f0b321ab4389807714262ddc61c831f183a05546bf8c0185222bfc6004b7786d6228c4528b1b16ed31261be8c4786ee189a598cc1b160e16fc6988b0b0b6e0dac31b8b0d1246249422a8e4b0ede059c2308f071eae18cc763818505ca36ac68f838106fe166435686811e5e145c2a086271522149c78a85b10fb20ddc5598aab158a38cc1948c071ad61c9c55d85a71aee16543588d73164e176c35d8db71652218472b86bd09d62e745808acd009e35fc01783e3038e350c25f85c5141636cc1d58e3d1222394c04f86c509662e24734890b1cc21b441d0894d0b42188a275c16705ca3a7479784eb0066229474381d907a2129472f8e6d013e3a5475486cd0d9e24144f98a791d7a3ac47598c030916124c1048b16875b15cc1d687e68a9f153c598860b0a890dce0b382e518361a040a48c4105b6139417e8a41148e1f5c1be8329063e0f840aa855b0aba154c03b84790a8a0dcc3058601162e122c24389390646025436c8968988b15442a785730281310e17e82da9883059c2a3894f182a138c2a88140806f16c401b4c3f8346067c1cb8c3d8e26284a61dcdb7165130e61128793186f0e5c3894c35892211c260dcb0b093630ac60d849b0edd306e0b38c150a82138c5a98b070aa615445828a8b007a050420e8b811426306a619c167182a2c94586854117162f24548896306fa1b644c24c31892a1e32617c713063d126e5858637093530b6582803f176d30ae2d88b04941328242d34c2980ee309e0348a0e984b35342ca4bd794822f5c51e4c238fba27fa610c5b102ce151c2a9855109c62e0460a82e5129e306c0a04c1f833e0eca59ec3971679307630d815b1825306e5458c19872e305e3c983e08a83145c2a68a910c16150260ac5550a9e2d4a3b7cb0d13da1dba4b1c0a3092a11c20adc15b12c5304e1b5839710a62cf2608c4671a89303e7348b88981b2c3455988410c95302e046824c98130ccc3bd46ed88aa149a344c6ed0d11301e1a48a09173a32ba1c7cd75071d30161988afe98073ac47598ba30926122c1094c0193ce280a5ffc3e907052ff6054846e97f721145ce45878b0e3c8a5fcc4bf1ae927f631389fd14811aae3558a4709ca150a5fbc21d0d252fd625f85c497e7397c73086d1129a2c625f8ca0b1b3e12fc5f7c92113692fb67588eb310021e325f5ce3f1ca51e364e4878c97d317145a2414b9cd22e2474841498292052c0eb4be79cbe0fdc7304b9b955e2e6a215c2db045610aa5f2c3e316da11c25f1cb93066a27fa5f0cd431a8a26d41988b96941735d45054b8185ca267a505cd7f141636245c044b39d3a3a5c2594bdf9b660eaa5eec021004a2a6c4da8d9f0dff12fc6ba8d88828311e403b8140807b2c1401e83ef077d12ce75486cd0dfe1b3c53c86dd13e63c6479383d309652f663028b1680b3015402c4bd1843a18041468692979b0d94337458989ca291a2c3c5870b120c8a5e4c16700c11f9e48b80390fce03ba5e2c913155e1e9a17bc2f7092129260518a488f6704c43d94abd8e3e1baa346c41b099612ea318c035005d187e173863084f3132c5288abd0c3e1a3436d8b3f04f12f0e305891897830c845dec6f70e2d2eee2fe8e329773133c58b46a98c7e1aa25dbcb0509960eea53ecb0d156629f25dacbb910192ec61be852690bf115442f4baf954a19325d6c7ab0cbd2e9e4228ba6975726b41c84ba59a622e925d4c22b108e0b9416a479f8fa21eac3cf4ba78df2094a5d2c99b173d2e8e400832317433ac42478eb2973f12fc45a83b09217392c5838e3f1ca6242a329c9e10ca5279e7588eb31002279c2744b9d8db2217a5cdc91313011a1e34f8686972f) (ReplayFast.packedGroup 6 0x1f9a239cb0b16b907ae0f58b06887f3ac4759838f8916124c58b41eb983636ac0a38b0b03d60b9416a8227187210fc6288e3304523d5c78384b108c211ac0bc816703f22aec2ca8d7f1a3e0e041bf85991af236343e68db71652218435686b1164e1aec2d380311e2a3cbc76384a91d0e09c4725838e887f2c2c0a382e505aa11ac0c4831103d6306c583822912262c34557816704561f3c212c2e50d020dac2df8449187212a447d8997178a2ce445284cf10ce00cc02a853d0a5e1cfc4d9880b084a119c15589f4875b208c39f43a3807e2dc211bcb0d0c2608da0f5cb0705ca051c0ad8c1b0292059c6d5854d1e423d5c783850509622ad42358179006e38cc7638d7f1e2a347c1c0837f0b321ab479788a303f212a455d85a71d0e16546bc86b11b1a2c9c3e686bb1b6e2ca443082711c9607aa1c7cec705ca059c01b8e3309523a1c01881eb06e725541a48caf02122292018c031008600ba138ce9d1cbe39841f88be712a62f8425f8a0b1b660eac5f6876883d7347c1c0837f0b322aec2ca8d790b4e3c5474e86ad1e5e07ac121c3330f1e0e745d184bf071d07e64aa887883d73c5474e8d1f07020dfc2cc86ad1e5e2aec2d385951af21ac46c68b270f9a1aec6db86c1165212944308e571cda1dac04f8e531d2a38f475483ab0d9a36cc3678bdd120a07864f38aca82f307e4698415b84520b520a4c2e502ce147c2828ab510cd051e1728c1b0d022c2c31b86330ede2c340b384b309d616240a387d90346067c1658591072e151c0bc8c1509c6154412586ab160211bc0548c3c828f2c2c31b86810ede059c25984eb0c660614172814702b605243eb8a4109ca07842a3414982b6051c1728b0b0c6e1dbc0b38149096613ac6108681183616245868633030a0df419481eb094e102420c83ad0a8a2d4c305860109ca26b448b80ef0066010401c8095011a090c18f865712720f840aa855d06462ba4247838283d72c2c31b8b0d0ede059c25984eb028e18cc0c28b0711ae07aa125c5710aa20e5c0b381850e260c7c043808108e613e426080390426073a0fdc1371421078662084a70759056e5858637161a1a0460d876f02ce12cc275858913ee0b940ad83270496107420c8397187209c41f081e10aa607ec5204271864e062c0b38793063e284c33d82db02a60c44599424b82b60b9458586370ede059c25984eb0d02310427287d7148107ee2728b5282b72c1c585815b08123a1c20c86370ede059c25984eb184238cc6d58b0d0d02306c2c489f708aa0df46038abb0b2a0b940a38acd1afe347c1c0837f0b323cbc7638f571e0e118478a86d90652052431981851d3a1ab446b8c39063e0b6c1f082fd0aa61514305860112722c5c479848b1d62392c501415b961618dc3b78167096613ac5868681183616244fb837d028e1b642a78633030a2c1c1728b0b18821394610816718360dac449807703d6013c45187a5096e311432b843f0a8a19240ad41eb8e2630e41b9415b8c161e3449c4147961618dc3b78167096613ac586868118361624319818505ca2c0447386ab028e1a8c3eb8a4109ca151c0eb81eb101a084454e414798362c2c31b8b0d0d021dbc0b384b309d616245808f2f1d8e3d5c78384611e2a308471989550d56239c6d58d1f07020dfc3568599157616546bc86b1164e1aec65689f70c66061422a837d0a9e1bd41d184a708121064743815b1d0e326468f838106fe166455d85951af20b940b381491e0e3d5c6d58e9d0d0200cc43888b703b2245c56f805503f6010c04a80fd142234c42a285a70c16180412182470496193449c88f3027a2c5c16d8d951ad6330c0a38d73173e3ac42ed8db716521afc6bf827110f6135c4ce880a82b70e5c3c9815502b60f846bf87ad0aa611442a28b530c0213945838e4b1c66059c1728dab1d3a347c1c0837f0b321ab430a803900822e8c32b8a031cbe0fc457f88f312a61d8c3ef461585ca36ac74e8d1f07020dfc2cc86ad03b22b7c60189d687472c2c31b876f02ce12cc27582e5074607e40f582db03b200cc61c43a3960e2c2c31b876f02ce12cc2758c1b161a1a042c48c21160227dc2a7837d0652242c37a845511ce0614172836b00ee11bc6208b0b05ca1c4c25b8c39088a0c7c4ea82db183a0f8405987ad017602e443e845100b60c6453b87b5062e03d407181d915c600e406e861500b2095c1d188b8953b1d9450887e789821f9a2ecc4bf076217646a149d795fe280a4cec20d0645242e58088e705ca059c5858633030a1a0401981d9160e059c1b58893114612dc4528c451636050c02a85450c021092355c67d0c4727dc22a8b9d06f9162654e86aa89d71a0428b85890a8112ce5858637161a306c3408923124a2cc46248329187e2c2c31b876f16621a0460d8b0d1246249458385bf18920ca46288e331b56347c1c0837f0d5a166422a8c07157616546bc86b1164e1aec2758d310b4e059c2a785b71c9611847838f570c663b1c0c282e51d3a3cbc5668d7f1b1a1f346db8b2910c2395c35e8c4b161618dc3b78b310d02306c5868923124a2c1c2df8c49065231447198dab1a3e0e041bf86ad0b3211546038abb0b2a35e43588b270d760b942758acd1afe36343e68db7165221847258e570d7a34c42d381670a9e0dac2308f071eae18cc76381851d3a3cbc4e98c33173a)))) (q (q (ReplayFast.packedGroup 6 0x1b24367890513e629e475e8eab1d2215f46078e531c7a38cc265803f136e0f122becaff0fbe23ca2a9c9ed0afa2d243a54153961630b46038b0b14da2e2c437822b108e1dbc5f88b530ae2212c563864f06fa0c9c27186ab160210345838153058a067c49f83971799054e5a9855302ce0b940a981d1072e039425b4bf197e20b4a2becb3f0af92fc6172858916a6059c2b78b071672180c3ef80f517e213e2414c41510521742523ca4714821f5c1be48ad85e622b2603c58b004d3016729814a97e300e40e749b19b461f344908bf08793274c1e445d98dde221a1dbcb01195a17621c4c3b7071122360518114903f29e4719888c8ffb2384419881e8f4f2e8c60187fc856f1e9c15b89888ed326c436a8938885b123c3b44303860610b2600c9151cad223675e886117563aa2342c68515e1207e3d4888d103d2fee350882910150cde19b8b188797392c5838e3f13ea394c71985fd181d06060a28180875f0ebc1e54bf1936a30925d9cba71d51208636c8980903f221c5d9874e8ef7330c3bd8cc09007207c4108b1883e72c040f9880297930d242d34bab9cae2e9e7368b6c8bcf106c2f3424b84962fc46cf84bf066a308a5cfc03f099603a209eccc3027a33022f3c6130bcd1da624a848b0ed10fc66988c0f180a347c60789f507e22f9c5788be106660e8452b8afe972335ac6b985b504952e367558ebc808f011c27c4b89898213fa59dcd43042235124fac3b50c7f27d4725863e874335ac2668b4517060e821f5cb3b05420faa38dc71b174d2e1e6088d4296ff350c5cb8d4496fb1a84406485f8326062c42f49bb831e062c5c34785939626ea0cec19d10921e12506cb0b0c7623e235cc507044a28321b6c6b906d92dde593836c96e71ae435d445b964e1aea1dbc45b076d0ebe22d83ae8d8b027c3624b71813e3a5a5b6c09f1d290e7e1cf8598969f0dfc2cc4aef9b722ca24cbcd4f0b291f4e25489968eeb20fc3ba41478a06051a38ec7d30e3920d65a78b0a8f3f20d43cf471189ca2bba208c505082119ce4ad86728817102c38849e9870e2cfc5204995960226b40894751960204744f4466f8d3e1d4230accc31982185409a435986b219ba0cbc19b032e0c7a1d0c99507412d3e2658b51171a11222c3c5871e412cce4708833117519ae6cf85e889eb13d41d5465d8cd62f3c32e4b318c16152a595cb050b6230b2478c3f907c5194e4788652959b12fc2da4acb8b8a2f8425f4a0b827624e2501c2e905a2235c030815d185d07560eb8b2b03a927f655d859493eb39ac5c4468d8c6e1a324ebcb0d06fa29f24cec5170a0629f24b1c2e9033e2dca4aac5f91b3d06060c08b1692a7186c6094623961a188c548490b985211e245cc2e9033213743ff43c58b62132c01f84e307ae0f1245bc97113ce05b43f9487b820a11ba401c6a10c851f9e27c854a8f4b024423845d9897e17646a2478d9986330460481348a97152c5a785448ed3084c19146e38dc6272449c47598dea1c5a129c2530641073619081cd15591c2631b864b15662c32342c33315fd19ee3b188848bb3347c2ec4615866a1dea2f9ca1305a913ae17082dc848b2c04056861b160e0dac54a8b3d009e2f9408841478c6e17ca0a1c78300ee2df207ec3050859009e29e8b0b004e09140a38237108e185460d86810c4e27e44fb8b0b028614bc0b384eb0b12153c013844b083203f456b8b0105e62c1c59a876881fb1064179858902ce153c340870909ca29043c682f302ce2cfc5838b350dea180c3ac86850cf61e4c01980fd0e7d1e365838b3516021da630188d70d7d1c2620c82f302ce151c433855318311afe17e86878f260b7207ec0fd01e119ee16e80e304ad050e5858027028609160cf81a316b9050e60d8147046e1a0430a862713f227dc58588e1108e1aac580852f004e059c27585f312ca0b944e985890896102420c867b1602153c4928b3f160e0914224825306d602bc23881430c060bf416e810f009e1e4a33dca4113fa13943058547182a2f245c885510662258c61983b903161a1c25e46158faa051a2c4c1670b5e18142a1454f8c0215bc2a244eb8d02145c2754027804e14f62df8b068497282c1478d9e848b1c244fb854e804f306c0a38237161614bc0b386810faa189c013814705a2051c11b8c1b0d021f5431389f9167e2c2c28b852f02ce27dc492854f0c6e0914583836b0a2e059c4fb854f108e1f54470868113a625945fd82e505920b3c12988bb160230cc1c580af1186043c2948055189909161798b070b6e0dac19488470faa238428b818502ce1a0416482cf0c6609142538419189e0c7c60e83e10f5a154c404854500aa18042ae88e10faa20444048223108e2a3437a86eb0e2e1a141488887064a1824401833516c109161798b070b6e0dac0b38713112612dc03b846f16ee050c057831f183a05541f087ad0aa62024443854500aa18041f18b17184e2db429e4027948227f427286050c020b440b385170a8e154c2a884e3182a092c28b81670d560b9416482cf179207441f08077048a009c1cb424b859e059c17981d10066154c1f0824a8abb2eac580453d854a0cba297c68113da13ae3ea8626846f2c3428184eb046e2c2a28fc033063d13ae58681eb8c6e2c2a0a3c14703d6135e0d1819f08e512ce0b385bd188a00e40e7821300ca) (q (ReplayFast.packedGroup 6 0x1c9c26d4a6f8c6618d458b45e98752189469c8c250b4e12fc5c88d6b09eb133427a8b830bd1234e2d288d2949f006c00e801f0a29292e54d8614940b08e44a3838c940713e41b0856a93eb012c0288397028127660b285730a8907f65868aaf03f91c0604380f08803059c4ec41fd8e02192a053c401014d032e06580c103f90aa60b282a9049926ee47188470ee126c655084b6922310645e6490585e62e7a1e5c3e90795231e25286c687d70fa41f783ea8cb313b41fc8af4861b231c32c42fb85f60c321f5c5e707d50f2e1af83e486a7303c1e58be706a62e4c5a244af956612ba476c15706c20c8a03cc4ed00f20c8a29fc53f0a76139a3c3c173072d1dc64628aa8827313b409c8af48e63012c1ef465993a2196238dc13302720c8a389cb0d107a2a0232ccaab0cb11aae5378b0c8cc3021c12b46438bce093206cc0d901890f9e1f38bc08c431e1c58245e785560a9c191458b8b061982189cb0100a60c4c1cc4589824213fa2b7c08d01e1155e5b084e680f3023403c45558b6618ac61240a19602046c050455182de15cc3f94541851215022a7c10d024e0f922a0c16509cd14f66cf8aee8a5f227457e8b608a43145c51e44e393ee27e44f444b390c22eaa214c07b06450e8601f84cb01d50af67528e3f18090a0e37d8882807b00f429e424b803a006c00f87fe842b0e842e385f91689074e17281d2842318ec58541eb92b611520e9c16703ad00f601e824b03d503e63dd8921170d00f607c8aa116a22c345828b07007a092a0c2caff06622bc201ec03d01f225744ad87310b721a04624818d13d2139462385170a5e255c5508b0b16f20b4410a8633057a0b2416885b9124a063429785bd0b6e2de434081850cfa059c4dc8060830b0a0c3518b1515ae26ec1bc87ad00821e640e989ad0422061407542838c660b244dc8a0301520a0c5fe421596021a8c58a89bb042a305458d42838c1a265212ec4c10ec900f607c803d04ba2a4c2148b0b0c6e12cc2aa8282896703e401e825d04562a4c58586370bcd126e2d383490752108e65783f18cfa3262141c22b0a41097607c803d04ba2c34550895b151e2d443408b05188e16e4583403d81f200f42148b0b03c718dc225403d81f22a8458581e901f22c344ae895b160e16e41bb803d16162a844ab82e90d02092c3198c490c4e249428b89ed148213940f141e9960a2d320f1cb530ade12ca01ec03d0935054e5d98ebc807b03e458586810b1600f45958b0d0a2e25744ad8c46807b054c07c8b0d12ae2a840f18b050b622c1c01e8c4516a5078e07c8b0d0496162c4ae895b06ee054c4ab8aa10d02312433e8925148213945838b7905ca30540b38b5300ee311403082c507150616260860282a703e45868b0b12b62a844ae89570d02054c28b8557173215541bb879511fe2f5c5228ac51582293c5258a05175a24dc0f4832703c61c9c5fe846f160202bc473818482a703e458689571616256c550895d17a61a04125863b06ee27b45eb8711148a189c5898a05160a1c4c1728b810f262eb449b81e3160e2de401e8b1b10120c4447382db02a62c02125c0f90f2906163b8864282a72ff461f40f989c6126c0a98c070b16108c07c8517158e139434085270a8103e66038a6d158e054c2728b0b0b161a04172876f0b12059c2a785410c9a061430588e10faa152c52084c3160615444928b07189216f437c80f91106092c167824f0d2614a404a8a19054a0cb401c874d14222702125c16705ca2ce43b282a50d2609341618095011a1c0c27c838a830b054c6038b0b0b161dbc2d88e331afe347c1c08b4f14da35ac6bb8d8d1a6234e42a78c990752169c4cb87cd1ae636241258aef10c236ac5ef8e3d1622002c3588b731cb21af4362816708c2162478382e51eae2b1c7978ec70bee1934305854b0ae215cc09a8621030a03e47438b6d0d921b3c48289f314f23af47558e9113ea0a0c5838e4b1ca630e446b8cad07e10a0e127869300f614a404a8a19136a0cb401c83a1195e32b44738283081a27043a646218c420b940d1803308d61cfc0c480f5153918865ae82251239108e0a98c2a81f3024c211824d01f228422a7cc07158e054c272858b0d02153c42387d50e361944520892506f9153e6d5815309ca162c34086210a822c2c0c28153180e162c3b785b11c66347c1c08b4f001629b46b58d770d62116c0b3854f08c2162478382e51afe36347ab8ac71e5e3b1c6988d3911fe143478a86ab0a962c0465785710ae60d244d885a71876265c4308d731b12092c5ef8e3d1622396435e86c5160e392c46b8e53187215f43e18c0f1d0e2dc4476462182a61a04310822b109621245d4874b167e1642310cb0b02a6301c3b78a6d13a6059c2c482e5158e1a04326860b0a962c1c31085bd14da059c59c8765187211240d180e1019e11aa310c74b0f860b4c12786930a520c4404a8a19065a2c0c3a645419096212459f8a4682a7054c281876f02ce15022a9c3970c41054e0a984e3961a126a0a9c49b161630b46038b8b10de211c6d58d7f1a3e0e045a78a6d1ad635dc6c68d311a72054c64c83a90b4e265c3e68c3b1ae636241258bdf122a002c358836d16160b94424884b04563d5c563858b1e5e3b1c34085f70aa63c1c2718589164a2d4c2308e870ade2c1c72585bd1cae1af448884a516da) (ReplayFast.packedGroup 6 0x39c1be885e81cf230c45381670b26039c224430185b20414604841d00fd06ee46b8792834b070c15c419598da2c140d281951616155439d8349195a1e2c33e885f0c6e08ac00b8011000600541be8c490a4e17743408b0706ce0f6c563810312bd06965858c6f034906566378b0b032a06962d28419096e03940d288ac832b31b45828017002200542aa8349195a2c2c3a2873b07020bd40ca88c3160e17b45688b9b1a6234e40b38727184a2f9c5eb835d1716182c294869b14a6152a0cac555069232b458587450e760e0417a8c731a6234e46128d45052a0654180835c832b31b458280170022155458587450e760e0417a8195173617aa0cac349195a000c0b38c75002200543408a6514ce2c1c1b3872708222b441ed83e51a62042469c82db184a06ec0ca8c7098eb19f442f8c4886bb005c00880150bda0ad44c08be106a21c9c20c835c9717005c00885ed1716260435b4c73833210e25c5c60b15662e2c0738107096d31c65f082b50f0a2a9458c4c6f8aaa0d24656838115a231aa5d7cac1175d31b658584cb15f3106425b41af8c7606ba0ddc199037634c46a18c5687772c14265803f0b620eec1a287f594260e8a39bc11b15f1115e094802685731bbc47388390ec61d5c338888708ae1fd415c88e70e6d31ae698862b18ad31a64ea8c3a8c3f187c6bf45dd8c3a177432845f385ca17ca5d2c2b50f6a20da023cb010ae215cc20683911372011a275c2fd09d517165d285c498cf1eb4470880898cb015c1914c63828215aa630ccaf1602048c1ba4c5f86c215c450846bd8d7a392c72b423b85e62e4c01c823a98bb0ea42d34c5b8a5614dc0ea470d82060f6a11dcd95124208ec3864c59821a04a423c4c579a7230920acc50702b11d0e4708742877326241cd83b898ab06945d44c4f85f20c1c58b425d899e0972439c80d10e6203a626cd8d1b45312e02b81408ccf1ea43334be9974a2fa2620cd431a8a209c4168b18987f236445d4c3d80aa0dac2df83da9207211c32a42778c3a1eb413b89029867106c20f876e95a32c1c1b38ad08e632c1c1eb85bf0e621b9a617c60b00f528fe59f8a3e915322a43134c29967e2ac2613cb071c962bfc36045cb8b962c0255fc167129d1e760b2879c954f1f2c3b843a382ce0e8a4d4caa7157e1932269c5a3119d05660ac89a8869f2c14269803f069d308e1a3891096af07fc39f435986860d62529c34306450d6e1a1835a8087010c220806916ad2916013856a93f70c8c385803913f51ade1a889108a33186c4af44b9899603ca133c88504ce21f2178c95b042225744f686b712b62c2c55082f1107e24940f442f192b62574108847d14a627b45508a450d022c1c25b84b918461eb45508957161627b43ca88ff0c3a21b4439836b05e214642b144b99616256c4ae847d13da12e459f8b050995308e108895b12ba11f43d68a5313da2c1c52286810c360dac567c5c1159d30863c98a9e842308443ca4a73806a29ca47ec22911f9296e04a89370c8d19164238a5a85db0bb43224c1d83462ae260dc16f064530661828398982b0c4447082d683fb2c344ad81fc98270df4586468785ca1a1a608c0130aa51de628087788773260c1dc809501d11b9e37383229813284c23645e584561792603c2e70f260b6a2f2c5e50ca1165e58689ed0b2d0d3619184f9069930163d6817710f92c561be87ae8b0b186c59e44bd93122c5425e428d851a161421d4bf185e61f0a5afcb0d126e29f2145c21d05ce0a2a588c36b178127665878b7513b125fe4bf839b096d2a4e55b8351077517ee0e181bf02461dec580450d8bf61434586474986421a8c3a4439f873e350c5a783811a3e2d7c6a246bf89962c4234dc8c315250b7e16f86be8c43188434d4bd593222552539c01114e50d4e1a98b068aa700342a94a63907a216a1e5c3cb160d227e586865517aa192a186ca63061914be44f852e977b25645de45558aaa27f25f3c01f003626d25ebc025004226d25e0c61b08e118be02080e883af152431781d697670d8c2b24bab94b22e463e28a40956327b45c8405787ca015c1ed4385960202b41c24aa393da2ac2547ca8f16190f3655183cc966f2c1c1f18b3707c92d5e03181d8942315ac5ab85668e5f0e1c1908b3f15ae1cba1a6c34d0a95210e25f862a8c5f253c42141fb8f2e18ba098ca1103f604c427c42ad855a1822469c5010c76234a5cfc4d10cb52d661798167115a2d640e7434186ce0d022c6c5170b192e6628b8a048f5f1f2c3d74b9194a2148a57bcc250c5627f2502caf70ac1280e501832291630dac458443786460d2c21b44d580d21352446c3f315e910b6249842c84332c0408d888c8033006410c42ef85de095203cc2f309da01e40b084e6818315842b580c102810e365028945071911d6047807308e929ce0d68a7293ab35cc6c787cc93171b944e9898a873727541cd4b83872e2cba5c0c4e514b2075a5bccb07169b0dac5684b2b86d601da321c6010c852c6e248840e92ab0ea43128d39184a35d424f89550bd120ee41d8646962b097c13489389623275426382b6938f0abc4424337937e0e3c4e383369607274c64c4a499602046c52440db86a2262206bc0d701b60742554c08708012a765808caf0246266a3d8c50109f21ec2549c2f502ce01ea547c8470ca122be17988ae9503))) (q (q (ReplayFast.packedGroup 6 0xe7e1cf8d768e330e7c6bc400b873e002a386cb4f1aed1c1e5a78d788b6b2d3c00543b1876216d22d9c3b11ae90ea61d485b28c4b0ea43124349869216ca13cc4c704f112fe0df84be8e071a0c0d046e7833227ea34dc18b14b51a363738b068cdb2d540d042ff8f8e0bfa14ac29516190c0650983008cc72b5c3a444f597aa13d20ffc7bf03fd14a611485288cbb2ebc58646458c7631522fdc17318cd0a36300828c83fb064c0fe45eb98322c022f2caa31619178e5648b0c876725741d945d38dea211438145558a2e179224fcb01195e048c24f44bf906e1e843f64465926e1c22210ca8d0c890f8609d8b1e83e31ac40f843c595422d421dbc3d114010c4e5468afa846730ec5bb41f198d22dda065c3490c4902260f88381169e002c119808903e22c1c119868d161a0f142aa8381169e0c4c5b98d7907820edc0658b01125a2c34470883d0e8e2a3421043b783e208cc3468b0d07022d3c1f083131af22dcc69882e7046607c43468b0d107a2c2c26583810bb6112416883b70bd631ac3158d75097e169c1a483a9195e1c1c64c40899ad635dc3588b7313aa15541a483a9195e326404488350e322c34423893a87c315541e2c349075232bc5318c98876f2c04656885b069232642aa85a71aea210c1db417782ee0dea1e0cd7f0bf231321bac34b0ba508ce0f88381169e2c1c1ba8dab08b60c4c2aa8349195a198c2fd41f19a3e19743128b4f001619b40f88c6b1af21ac45b989d50bb635ac6ba870d1616132c4198d1f11820f0458588331a3e230447c82330e850f0663088f713621c244b287428627002c6bc86b084671c8438f869a83e307c4336870d160e0c4c58582330996347c3e5803f06ea05dc42389bb07762b7c1f085270a2e27b41e08345078910865a88aed02ee0f8630e837a83e31974336870d1a3e1f2c5838625169e0dd46bf85e316e607c44908a9b0e6107c66d18d8d1aee35ac0f888c11666032c5808721151a07fc5af40cb9616132c0cc8b0705d200fc185805311ee18cc31a84410e6e032a0f8cb0b0996066431b84650452108454b81f107c11c36586868d8d1a2c2a336c65d0c4a2d3c0058d1f1b56116c2f186b11af231ac181c1990605198e6d5866308b519765838349195a20d4586865d075232646578d1f06ea1f144dd866c8e0f2c34583837514c619b66d5845b0cc60e7c698830b15a2301a331c5e312c119761ba85fb833e2c2c1c9c39716a10dd6331800d0726116c5398d311b562dcc585865d099600d41938d3911ae068c5808cad03f22bdc6bc89d50bb635ac4198d750cda2b7c1ba85fb170e12fc2d38d1f134e2c2c265871f08921a6e3e08637161a275c1be81ff126d19b6419885a8727198c32e800b0d6235e4008800d0e2a31ac50983928cc700440068625142607e232ec39f0e2a34c22f1cd7f00161ad435885f91ad635da104cc030412082c21f45e1828e2c2a2e6c5cd16b603b206cc40d01a60362232c5e10bc6119230cc65d160909ce04989da819b0334273425f84be09cc441435f86be04a4238457b8c3215ea330c02300360b9c276808d0bdb087430440a196020c1405045a389ca168c33645cb96021a8c47285ca8b5720cc45e8c3e8aa72c1459f875c8a5308ac437448381262c2220bcb0707ea0f921ecc3450a850eee04389048767212c5ce439383f227f219cc1710ae61592180c79707660c7a17fc84d11ca1dc217ac63b153d0ae628788b2852b2b1c22a865085071a0402a81a083ff1eac21941eb9d6226fc75941e3961a255c38940cb8b7e0f5c1f5816103fe05bc0658662835f392c58386bd0d822eec43041ab90022e8428a41a9842e124208cc11d009204620d2c3f5111906865838392832b0fac33040f7823a00e4079408996160224586841b161a078a072cb971025022604489570aaa2c2c0448aa101ca03da03fc79300fd03de4ae895b154203dc1be8377069232b40ca81eb069232b45a8878b160e2c1447f836b0c4e1874340870d15290656190832b160e235c0a8c793063e054207bc67d01cf2d4458240e58c76112a044c555069232b458583810112039c1a48cad160e06a431d844b089206841cb80e50b4a1c1a044c1950aaa0d246568b0b07020bd418080f7011231ac21c81ad035605460438552824b2b1c14140e7918a06bc635408981ee039c5858637060206542aa8349195a1cac399873b07020bd46398d311a723094092808917e223546a282951a8620b43ee81a510722e1c2948409090504966a282951a8620b43ee878f0c6e1cac39987450e760d2465682f5024a0d246568c52824b054446a885510ca16ac384864d056a105c01385170c3a2f845bf812506c60ae40ba8b3c82a30544608831f13b6182c311867d07750226182808903460b6a044c30505b6067c50983d90111054606f808714260c7c195870709ca217c1dd867d167e0df429140f781ce2c2c31b83010aaa1cec1a48cad05ea230c46288bf1192229c168885f0bd62c1433e837d0c961944454860b05fe2b143408a6516322c1c19c88d706d6100434980df010e22b439f872702a203dc37e8a6e8bd70b441d145dd863e0ca4043837d0b261002294c86f158e1bec42c888081cf039c1aecb0b160a23da073c1950aaa0d246568b0b05ea039c180c1950aaa0d2465681bb160d039e180867d0e76) (ReplayFast.packedGroup 6 0xde41818b07139e29b4029837b02e60dac2df8b0b0e2a0e5c03b806d0a2e200c02b406d960e273c536805306f605cc5858715072e0de45a88b0506d611bc03b847911a605bc5868ab305d20664548895d12b60814393806d08da0b6c31981df03de0804402848d090e15dc17d4205939e2c345598a9100a629b45838b0b06d60dec0b98715072e01dc5a8816f0f5a16fc41c82e90332200c45c842f0615080652c847d0e05014e35c89cf161a2acc41c87cf15422c2c30680530402081425b844b098229ba029cb07139e2c3441c8ab3162627e43e78937064e014c28b895d15422d445828b3f0332092c5858b51160a145c174873f0082059c0408b8112220d445cf84b68497273c5868b0715422c2c5a88b05126e0c9c52c84b709a212041a889110101014e58389cf06d616fc586883915662c4c28b83a50f9e2a840cc82e913f22d44185838906f22c1c4e78a6d0c1a185c58688390c3a2c2c2df8ab31626145c1d280530f9e2a845a889f9126e0dac174819912d6092c21384f91512159c05788e718090e2674389cf14da2c1c2df8b0d10722acc5898517074a23541bc861d161627e43e78aa116a22c1471988d31e5e3b1c2cb8f0708c20dac74e8f151b562e8c1918389139e2c344ae8b05167e24dc52c86910cae0fdc59b43899a3e29cc1c082330e0e0f0461d873b094a1b1c36786dd0b920e2424b83d31e4e2d1c48fca79045a2e9c3c8ce4b16850c2e4ae8b05167e24dc125804b14b21a441d380a70cad014e580891f12da0c2c3c880530c66157452e85778b5215da539cd1f06920ea46578c990cfa0ecc1be440388060e0a534c60114dd297e203867d06f915ee31a857a94a70c9c118872692db2c0420684a092d72c1452c896b12da1202040c793063e0e5c04049eb86c627aa2b4cac30ad127ce52c8b3f0a45276e24b8388939f0de447ec8fd161526ae0568118922f245c52f89ce932f0fe427f433b887e0cec2eb49619e5e0f4a48fcb010242128221bc5b1086d140e28b8503123d253675289fd0295069e10381a69183125c1d746df93e61b7a454ceab1d7d1b2e75486ca8d6b3aa475f45b58b6a1ad2005c00b0d691abe35786b4912f16d4358469b80161ac22e4cf570b91125e7ab84968c8f025432346598ae61dc405887f28993003c60b44bf935619621fec1c5097d0c760c8869a834b06941fe4315863a0c544a68897099213da269c50109a5082e2d4820a876316cc1d841fd831e07f2422c00d14e520c64b08b068b670ea42d9437986f2178453648078b521522401c5bf132d058e2788162834f069c61247cb894a1b223a2c3510a891c96403883113b51c861b585848a6b22a43a241eb8a6a07ac401882486f30de411b441f815e23d21bccb0702ee0de21a2c03f0b620d145db441b8836107c3824465926e009a1bcc379160e2acc3e588c1107a2b34392842116161c845898a9708960dec579846486f30de4531870f96022de233dc7d516650de65838b0b159a211417481990e2a0dac2df883d156629a455f8ad90a2e27e44fb8a8d06fa1bf41d2870f070e24941bc8a530cf6010430b873f15a226da56cc83d0e2a2acc55f82e906d616fc4868b130ee62cac1bd816f100a04b41f24ad1840a080456c4acd96022d3233dc3a505d2066412588e309f222e4221861d04ee19ec34e8320959300cc0754153830a054a33dc3a505d2066412584f9100a110c19a87ad0cf52afe20f83970f9e05cc1bd440b88160c7a551cbfd0e4d2a5e20d841f152129a64ae875894b714f45a1470f85d22c1401f870e94a72cac45c4a01804a008c46a49fd836206dc47b41c38386071447b49fb8036007446a49db95fa26d24dfc78d1335176644785d893772f5c30a49598db6256449c4845987a2c1a147cacd051d18fe31f8e90905334e441443ef960a0fbc42249af981e1d12257c957095d265e2a88a0292c330043a347439c7a1d0a45ecbf9159905de30d81768e871d0c45e493b8bfa12ca226c9d30899245627285a50a4524362f085268e8f2e9c4868746851f0a3c361456f823615ba482c5f71d3a3a920d4cd431a8a2cec0d489b48f830f046b589d48e6738f4399473d80aa1f02391c0950e7a17321dace3f0769162e3918b0c8417082c2c548f795e22c142fe8b0691ab2bfc58348c9960a0c8c1eb8844917f15cc45f48c5875231ac68f48458996211245fc1710ac51d76698875c917b1d1c454ce4b1ca5229e59f8b14911b29cc18f486f85ca2afa1cccb01009e0e621bacb0507d20dd2410c95d10410efe58283e906960efa12cc21d09da0b9c2738b2104b121964698b0a90bf06d4451485b98762d0a42cca6916011c06173870090ab18045ec43a9875230944cb8aeb18b910de2708436909b2fd4335484580760ef2421cb45136a2fd241acacd0e571b0c3958833851e1e82414c20718491fb61038bf48f8f181c57347c180a6202232cc9af100620a21fec65907fa13b23dfcc3b035d196644686588f4335fc5fa479786962ffa3b8c54916ea15121a4c349184a265c5758bc88ebb032c69c899718d6347c5e447498b662fe445a41f18d5e07c2119c5b50e0e1ac41e08232834f032c0d347479cde2db23a2ce6f16e11b1673786c48d7b245435e4743922a396239dc8610d791cce4308e588e633684577472b9b422f7a38fcd8d1b49)) (q (ReplayFast.packedGroup 6 0x1d641be83270cde0e5c3db86e90ee52b7e0ae819f0faa0ba448485350aca15841618bab148215c401389b909ca14c40eb479f96161e7c13c4ad995b2003c00b819f15692b665838ad5161a2c2c5368b07096a2acc1f38a910a2e1dbc783846111a6014c69885f91afe002c47c8e331b56116c1b58f151072193430e8e871d8e3a742258397064e235c316862306fa32b464c86db13c22c7c15a83c106a21dec61d827d0e761b0c3a1871695ab2c0446b84728e2f230436389e7004e2e62320c5b70ada110a1f3c795161a2b441f3835d096a2acc30d8b0b160e0ba453e88650a2e0c1c1178a170896106420e839714260c9c46b80330892275c58084cf0e2e1b6c3d780af12721cfc2168b10895f307423943e7961a0d7425a8b0705d22c2c4ab8ad114fa1c4c218822f08960f9c46b839687cf27dc5598b0b160223945de8a8d07ce198c32084ae95a32c2c55c8c1d033e2d72257c4af008224e4268813a87cf27dc3ea8a8d0cde0f9a4f8ce4b1e2a2d0c5d388c092cb20f44b289f09183231c46048158f52205447384c510a20a0a3beca17117e145c34145d1882a1df42e847af86261eba4d3cb0d107a269c5468a7c837f2b1c41c86fb037d1ede5598839111e1b8c3db87731101187e01c8bec893f127c580866b0c3e171a522c34b06c6291210acb01024632bc69886710d861d0c3f686cf042a26aa567c8c70e862b0e367822d15852b364a681b70d692b2e3678ac394f226aa55fc7ad0a6928762308d310e3218ac559874518762d0c5d387ed0d9e1b7c53c822d10721f3c36349ab9e2a118436f462f812a1ce43174971817a02c450e480f90322df2379c6f310fd0c1618289aa8d8f1f147588eb312e227244e184df136620dc262433b8f8a3ac475989711392270c26f89b3106e118c407881100aa23a4255811f06751ad674e8e87045a1ad43638bec8b8f2c0465781230b8d273640e88108ef31eb43bc442f96020c1420689cc841310bc580415396863a1c4a686c30dfe350c5eb820902a525367438743105e232e743822d0d6a253427448c5960a2e045718656842b29e411686b510022e8475289b5042a0ed245ac6031421222650b8a0284fb0804698899b04f91dde02a855c8da704bc6324671995e1d746988a9d04fb231445a86fe838b1bd44738e5f1cc223dc5f983150da61ddc33888cb04f906fe0e281bf036e239c44445d58b7217521b7c8e706dd261e09a813d0b6e317a28cc9870a3224e2553c3f30b112a4e6988065102a32642628a9c885f086421789b888c7236c23149718aea199c4b849058e9e199c30e85750ad522a65c68905115126ee4cd8cad16022fd44dd8568951313e41d842bd9d0e0af2539c14b139e2d1215ec22d0d6a0d4c15e469b93d61a6a52bc39f0d35281e38c869a93d720a438c49e192d61c624edc8bd0e55273e50089fb172525f653c822d0d6a0d4c4be463f845a18fa4d4c3050731230636788c08c7f1b3c53c86de8b17162c58643b5876a18fa364c6c912ea1b1236fcb470dbe1b2c4b089da918308b436e8a790d962d1c46049839c9620ba460c961118117063d685c092fb0ed431f8ea487db2c1c2db83ed07c922263b183250f5222222bdc53d01f20bea0d3cd6b034d020e20e822701050c1e2de83070af5132600b819f099120a63128829040125ae3ae80cb1051258679389608d973cbc2e446c58d8a1b2a3f6c4a50d951b2636286c88e8b2fe42ed43b18c16281c3a2420587622c320d3c1a704091d2649c896a8ad31fb42e2449f893e2c0465781230b6508be1178c1e868b27842b4431b868a2c1218ac31b0629069e0d3874885c30b8462148c39ad6295c4908be88cf7230c4b2867a84a725f4129455f9a86351459d855e92db26a4586496b9526260a4a2cbb5101d162e4ae8c0c834f069c10042f1961a27b4178858a8a330d4459840ad815a1462479cec714f10ff650988a280cb1a644688a590f8a0ff202fc06500bd121674e84850459210e5008842918b16cc6c441ff83fe27ca45cc36b0b7e158a229c7d108a5229e4ff89450b411fae44e87ea8e4b2484392484d8b62173a421c9fb0bce23ca2c1c15f044a19a202fc05f0e7d150e2d485430a9204ac2c18322906b13dc30c483385ca06640ec4051960e16fc02881a08e4b1eec3924803924a2402363cea513f6052a2f8c36515a9161654587208817228c20545358d022b3a181c563172a1582147cd6b0c4a1c3410089d51afe35cc6c48d311a3e31741478e4b1686092c71e8e53060614d2213c831084e2e9a2bbc68109be142c39340fd8fb21f5407e448d82522d4a068c50701a10a36246828c89db2cfc5d5447d974e1d1c50089fb17261b0a23ac7930be510be188873c87b3089c3c9872707b10d4e6b5880117420e14421424b9ad608046b98d311a3e3174125430386a60c0c60742ff91ca2a9c42782ff0cfa229a213cd6b140227ec0e18b9317c221321d8c3b317610e263618742870b0e7454d89e686f30c040098584861719f43398320860728040e18aca85f714f44198730850b2a2c18f411796020c1410e861b142a0bec056839708ea045c276828502e217c217dcb01060a0e12147c53d124214f439887bb170e2fd2102c24b040a0a3c45a83b084ff09fc440424b9afe3624102c6c301f220d2100c625118901b64f5832280a7) (ReplayFast.packedGroup 6 0x2c1c58688150c760d3c0ff89f910722acc52c836b044218743e7849f0eae24dc49286910cae13dc1f242219616028431b8b0d0c76014c1a787c514b2130c22280a503fe27e40328c990c4a0c4c6d58201046634c44f583c1187606bc7638a6d160e205441c82f11e0e145c74e8e8705d2392c1b586350c662814363856b030a231c09886cf0742207c4d540a5888a3a1c1a78b0b014218ec02987c50c6e2c3452c84c31c9618ac583836b1e2a34c430d822f0efa101c28b89ed13f23c1c763847b1d3a09141898dab00ca3264052820113d61a045d58925126e07447198221088a0d3c58580a10c6e2c34029863b160e0dac30d840713f2145c3e28a59098608bc3be847b048a0194052868117562cfc36d8ab3124a24dc49c883f0c9a0ca464c82e91a62171c2538419072e284c46b8033114632b44db84f913362d8c54986148b8f186c1b584b711262cbc26884ad091e32b44df42218d36116c3a28c3b035e287447385f50309019655989d30dca19f434c806511a215fc49b82210ea511ee58580a10c6e2c3431d834f160e0dac30d840713f2145c52c87c50efa111455984c312ae07245d5868109be317c0528a5f085d07265868925167e20fc4ac89990c990296117861b05d218d431986fd142215b4098805709f2029423d807d0912024424880f1189e0724197447b88f6129c5648396883f231c36789ab14f208b45d3841f168507fe586858b03fd10ce625856a880f1f1458685c70c4e2afc219430b97d60ed45dd814a85332c344ab84311566101c33e8a5f06160c842f182991326262a2e3c58b13e5107e61d853d1b56107c33840ad845e02b22e0c67d0c4516ae47989aa869f2c2c0508637161a2c142658ab305d200fc09d8b07136229b441c836b0f9e0d3c2d8874900e22c2c5828b07014218dc58684cb136200fc1de83ef156620e43e7836b1522145c13c84f917321fcc1e8816d114a0e5c25b4071892a11c4039807101e513b60ba839689d717e458580a10c6e2c340298d310d8619ac6d5841f0b8d127e58580a10c6e2c3455983c50c99107e33d8c9887c30f1c4d543ad918e2e9c56140e589ca296443340a18bc22c1c58680e50666028441c87a907c21f543fe88e10e9e1e8c1b5861d015e11bc5508a7d075a2c0420f8a250e7a2f9408a441f8142014c6988b0d07c22c1c072836b0ffa20e4470874f0c3a2c2c3d180af11ea11bc5508a7d0cf632644f583c1073a35fc100878f075a2a7437f853d00160db447c8e330e763b1c6198b0111ae0e5c0ae88d3036e118428b8f07152a10745098e871e2a3a743ea835d06660ba456f809b09d60b74187841f0d02137c4828e4b0ae2097468f8b43081a127c3a380eb0c3e230220fc8ab170229021d6cb0d07c22c1c02980a101ca0dac3fe883911c21d3c30e8b0b0f4602bc2378aa114fa27dc54a841d142610c43ea835d0f520ba440a86f50eea2cfc3518663123601041d643e18f2a2c1c5858b0d01ca234c1b584b511f2107c58088d7014229b4559883905d2014c3e78473002e067c48e850702ba026c16b8c150c8215843f987a30aea02bc33383e108e1107e586835d01ca0284536883916162c1c174805311ce1d3c3d1836b11a6187405786f5037e2a542378471154210745098c0905ae23e40fd832b0a0e057404d86410a6a15843f984ed07c107ee55981b7072e078c19381fa87c30ccc0138457003314ac62d8355129e208c07a801906ad078e1cb88a318621f4a0dfc83911ce06fc3a787a30c3a107a050cb0b160e0dac11780a103c62b443ca89a71616039456880530faa08bc472861b05d226742258419083a0e5c509803310e21cfc02a88230502170448d41e39602235c5c140a1961a2c2c25a80e501422b44117883d1566078c44f899913ee25643ba832716b902865868b0b160e039419982e9160a132c01f84bb077a106420e83d7142602844db8a63157109e658284cb007e2daa0fdc9070ee903965868b0705d22c2c0298d3101ca22547258e8715661e541ae8923124a112c0e8862d1d8e2ce42248951107e107471984cf09ae2e3c326861d03f603943ca835d124a09e44eb875884f303940298b0b160e2254586879506ba112c31681d11c6629b46d584d705d212c4224879f1e0e0dac1f041fb960232bc09188d70eba27841cb81fb140e0f041958d7f16e62cfc13c85f914da1b6c7838f151d3a260423087271252398436083e714fa19ec64c86710a7a2d0c5d388b711810f9e1b582e918120b5c2ef809b061e072a1f0cb0d1566118469885f91afe002c22d8f151d3a248c492883f0c9a18745c78ec71d0e392c54b86230a2e0df464c86db13d626041e08351125230ec73081af16862e9c38b41d1925e0ba458584cb007e24c41f040e581ca1e520e5c7990c822c5a0deceb309d2259c11a868b143606f430c40e596162c1c5368e9d00a634c41f385f91afe002c586883906ba0ba476388f9096a38cc7438ab30cba193430e8ac506d62b643ea88e10bca29f421889651e0e145c64c88d308c227ac1e08b730dd2067c0ae87b713ee014c47087d5156620e43d78ad70eb2198c2d5837d0082072c39f81d109ca291c53285350b1e1eb43c485d901c91ede5808caf024609f429e873b15be05b44f3818513e11ba6583836b161612d422484d115aa27dc3ea8ab315ae))))) (q (q (q (ReplayFast.packedGroup 6 0x29f4546883b13ad05c60508b0b0c6e18ec1a7861b160e0dac19c8065045e03043408b0d03fe01dc3c1832308ae31644ae895b12a60c9c62440db961a2acc4ab843102d227dc0e4834502e20d144ab8ab3045620f4420883f148e1a8c52a8377098a2ab418888df05b612fc49c80950462284c25b891109a2036a0b8c96d0c9a26644ac893906fa291c04a83270d4629341188aad0602237c488858f01b505a6586858b188e05a44d2867282d32c3431385e30fae114a060cb0706d6030402b415380ca00e40508b0b05d22c1c31a863302a6014c69880651a3e0e045f38c570e320f045038b0b014218dc58688390c3a127c7198b731d8e165c7838a6d1d3a27ec196863b088a3a1c05288e70e761d3c274833682a72c04024811d022a0e4422f82c50e7e01a45c4821281df106420e83fd072d030602980a1161618dc31d834f088a3a1c5868ab300ca347c583836b1a62030428b8b950b1605a44928bcf12462cfc72583e51d8e311c1bb883f08622994533889f16262a8425b889308de01dc2b18b5109a204b405787ad1c660c8c352865f02e23c1c11988e70442221c42b8a60818302845858637069e2c345598b0706d618d431980ef124a248c41f81bd161603bc1a781a100aa028431b8b0d1246249441f8ab3160e0dac02980c115421c243e78a31144a15843d6815281832c2c077834f034201540508637161a248c492883f00a62acc583836b14da239c06089f91462289449b88090f9e1d820deca6d038a2acc06089f9126e1f3c502843282d32c2c05086370a2e2c345598a97069e145c58580a10c76014c2918a55149a18dc5868ab11e0e019448a8b95088a3a1c5598d1f160e0dac698824501422c2c31b834f0a0e2e542828517088a01941748b0706d62c3430d85630f5a06f4390846f064e068c433826d04de05a416d883d0fb62d7a122c83914da2c4c486846f00ee158c5628ec716a202bc3d68e331c960884119cb0111ae2a8a110ca6d1d3a17e46bf800b161a20e41c088e70bb2221c5c386851116315c05285d70e322d0c1e08ba716e608b43608244837b145c5868ab312ae227c2f18999134a24e4339809514a620fa0a9c8e7101103be0508b0b0c6e2c345598b0706d618d431980ef107229b40e28b0b014218dc5868b0700a618ec1a780ef037a29b474e88390bf234c465789e1078235fc0328d1f17921d745588f07088a3a1c1c086350c6608844008b2b1372187418882c9093e1d3c6d58e331d8e08cc61d873b1c96231c0a98aca84432c2c0508637161a2c1c029863b069e03bc0de8a6d04423a7441c85f91a6232bc4f083c11afe1d7450380651a3e2f245588f0706d61bf42228e870c6a18cc27c856b0c3a127c7198ec716e612dc260855f0dfe14f4275873b0e861fb436789ab14f208b45f681b70417392c4a641c595421f3c502856b140615b40e241bd86d6186c62f8a11067210ba077c0a1161618dc1a78b0d15660ba4583836b0c6a18cc0ff820b094e2a8420c841d062606f441c85c10f9e23ac2b58471026201f4077420b9616028431b8b0d03fe08844fc8e9d069e014c31d8ab11e0e2c1c1b586fd088a3a1c559806505d2347c31a86331a62082c6bf85f91072239c00581bd06622004595861d0f9e127c3a789371c663b1c47b867d193227ac6268b7305e30bc4260855f014a0cee39d8337918e1b3c4d5891e862702845858637069e11145868ab305d22c1c1b5861b06022224019807114150bc6475840f00fa023c07741bd80a634c42fc8d7f0016239c58580a10c6e2c3441c81ff044227e44fb8e9d069e18ec5588f07088a3a1c55980651a3e0e04583836b09f215ac221861d0f9e1eb424f836f0e9e1d5c44289371c663b1c1bb88f7170e224444586a318ae02944048e4b0e3229945338b43189a163c5d38b73037a08b439d824594f2231c1f0422181422c2c31b8b0d15662c1c1b58a97018320e458980c08417186c19c8c6283ff2c2c050863714d9055e05e816d0a3e1cfa052c38118ae1c641e085f91afe30ec29e8dab0dfe298c504406596162c1c1b5834f014218dc58686350c6618ec0298d310f8a392c559833f088a3a1c0528d7f0bf220e453681ff00160bc474e851713f23c1c0328b01195e048c46b89e10782082c34085b71756249459f8ec7126e0ca436d87cf03a2193449c833b038a38cc5628b7302ae2c042498337071e206c17e877710e5055e4498419072e284c3c9815711aa309c20f420b80ca2c0458580a10c6e2c3431d834f014a07fc4fc851710720bc4536833f15662964583836b0c6a18cc110861d0f9e127c550893712ba24943488a470cae299c1c68881015e103c10589b909120c4417e81cb1109082e580820b0262279427c420b86d61bf458084430f5a22141888995023216a4515820b091a0c8a110c06501422c2c31b863b069e07fc28b8a6d160e0dac31a8633140a15ac2b681c51406015a0e5c7ad0395071658089b901460bf461a406581422c2c31b8b0d014a20e41788f0700a618ec1a781ff13f229b474e84451d0e0cfc55987c514b2130c7258b071a620c4c032881511ce36ac7638c990c4a08044f58233078230ec0d782210d022eac4078925167e13a449b88c703a2197432686cf1c662b144d58b4314f208b45d386d103890886052805311ce2c2c3e280a10c6e) (q (ReplayFast.packedGroup 6 0x1a042dc805513da28c47838ec70ae201b44d98e8710122384473887510d236ac6578d7f1b2e014c3ae89e1189a35ac0f88c3b0ebe1b0414d427d8b1e1ed2129c76f1e0e35fc6988b01195e048c065875d13c2036c3e08b730d820eb45a18c3b1b56094c0298c991ad609f44cd857a85371b0c60083ac84670a6428b8b0706d6187458283e916160f2c26584410d020154518857106962a2c49387f31366202418888e111ce2c046038233013230da14cc5170c3a1372139cb0706d627d41ca426f8e1a27546268bef18ad09b65a183ac84933a1c1d642459656306c45c4239807e12e2101c039040620ca050cf0716863a740504233844e088e0438c10806b2a2c265805305ce1cdc051803512be1e4c4ee42219d0e029207bc093098e102407b847e8427084c59240659c66014c6b58e9d04263a1c1a188c70d9e26ac53c822d160e1d0c0328892842b014c3c985dc8427014c5f883470f25082e2bd80a483ff0aac21d41c9831e05a20dec053044a09ca0b8c5bb0a22278a0a9ccad160235ac4ed86c313360e74525413b844a2dba09bcd6b0a7a1c9417d40a1905e26bc36286cf014226aa08dc9370e09029605287ed0d9e25f44d540ef87521d7c0298d6a81b716d444b85f91ad61c32066c9d31041031e046811b01d903062d288ac8153031c06640a59c9620c2050ca7900fb121402f4071918e18fa032c1a913b5017e4178e9d1599014e58580a10c6e2c341a780c10d02014c28b813b1071014e06080a1161618dc1a7844500ca0ba45868071007201f401e835100a601f4038860d02a5014e02984a71542106420e83c91426017c075405380a62c2c050834f01821a0431b8b0d00fa20e409d8065007a0d4453680710072007c00e8b070b6e18ec2228ab305d20dac31a8633112611bc05780a513f227dc1a88839065a2acc47387a301522574542893706ee2cfc43e86a3148e26cc40684e50a6e14ca054c3b90dc6277a052cb0100920474209839105fa0e3c4bf407d80e22c2c583822f01de2c2c583807100ca028431b863b069e08bc30d803901821a04174836b161a18d4319807d16162c1c03887510c36019401c80c10d02014c05086370c760d3c2228b0d15660ba41b586350c66255c14c80db0f5a1e643f9813101d603c426884c1012a084c49c89810e7e1fec1a881a301562444180407d8f0611bc03e89f9014a257449b84b7167e0c9c2608a4712a6139413a836b0f321fcc1098537039d02960328039160e03042db84451616028431b8b0d15660ba41a786350c6618ec0138351037a0f241c7813701d603c42688b2080fb162c623862700061f64451837880e30304340805301422c2c31b863b069e11147438b0d156601941748d1f160e0dac69880711afe00f42fc883914da002c1a88e9d027627b478380a5094e2a8420c841d1d8e1f3c1e48a13193227ac1e0807d09f202a4038805311ce2c2c0508637161a20e455980a51542193456280650832107450987cf069e0304340813b13ee00f41a8844505d22c1c1b584f90fe626cc0ab816906460df419a86db0dea260444389d113961d8c5fd823881531fcc4d98b01195e055c09188d704fa0c8c1cb853d066a115c3cb835f06da38cc057873b042a36ac3ea88e10bf6204444382230ec501f64758471092a01f404785cd1311029658580a10c6e2c34029834f01821a040388839027627e44fb8a6d00ca00f458385b70c762acc174836b0c6a18cc0b8861d0f9e257449b8377167e29040548b0b014218dc5868071107205c430e849f1c663b1c029834f01821a0409d89f915661f3c49b86350c6618344f68f0714da3a7469885f91afe002c31d84451d0e01941748d1f11ce19f43a78757193223dc4f583c116e6029440082f0814b2c2c0508637161a01c441c81710c3a127c71980531a6217e46bf800b069e0304340813b13f22acc3e789370cfa32644f583c116e6019468f8c5d040227dc4ae837711ce1a8c40687570e9e18ec59f8a4109ca3b1c2ad89ed1e0e29b474e84451d0e2e1c05286ff0e76072426c824909c107265d18323118e0cd43678325135619bc53c8a8d045a36ac1c440a9960202a458580a10c6e2c3441c861d093e38cc0298d310bf235fc0058caf13c20f045b980651a3e2f243ae8ec7069e0304340813b13da3c1c5368e9d0c761114743833317ae1bfc29e84eb0e761d0c3f686cf135629e410540a9815226e405182fd163502a61938323066a04a41a18477015e02a4440831f1426223c3b1815d17021a7c233894482e30284585863700e229b4029863b069e03045838c45161a1a0441c813b13da3c1c74e8065007a0d4469885f91afe002c2db84451d0e347c1c082e906d618d43198c5900ee11bc3f989b3064626d405780bf017a05b462b8719078207244fb88391566239c43e8a8502d20df436d8171130107265808caf11ae2ff45e4831f0dfe2a2c29e84eb1c660db43a186bd0fda071421f822d078e16aa0e2c2fd053506f64c4817189a212da0b4c18b170904ee31b8b0d0c76162c623895b0e1101c6060868101422c2c31b863b069e11145868ab300ca0ba4583836b0c6a18cc30d822f067205c42538aa1083210741cb8a13064e235c0198b0102761cfc49c842d00e22c345598169133227dc41f864c80e301c458884f9015e1fcc136826f05b6) (ReplayFast.packedGroup 6 0x266c15e40699d0e20c400e84611e0e3a7478a807117da10fc4fe860501422764719406384021d7c4fb86c30cd636ac2e288e1195e05a42e9837c80b703344f68ac7160e0dac28b861d00560ce46bf8053153635ac2a88d31073e31342b987f302da02fc05e86af140a16f42db81650042007419982e708c23c1c0368a77150a392c2f08e9d1e2a182412682270c0e18143008e87027a018c0338c9904021d7c29e836d035e016c2de85b705ce26b44bc81c50c05016e65685c50cd620c402d87ed125638cc4a683c70dbe23ca02dcb0706d60e5c18f895f06822c1405980bb016a016c15983d500b20f8c0a28405093a1924618406380a603344f6802b160e145c30e85730fe602fc0b282e7049a181c3008605158e0dac19c8a9b0aa205b45028f0714ee2a142f08eb111260e5c19380630c46235c5804063960e16f42db813d1d0e35fc0298d6b1a620e7c62686af05ce3a7464c892b040238cc3af8b730a7a06bc03189ad195a17143358ec7159d019e3038b070c0a0b9c1b5806705ce2c1c193862316020714027818107c5019e1cb831f0682244458283510b82274c4c48b01038a0e3a015c05305ce01b453b8a85158e2c1c1b585e10c3a01a40158323011a2c2c5958419005a18243c983270c46018c047807308e1018e173803301e100b603a87a480572c2c01585170992057c1738099008605d43d680530d72057c112806905ce2c1c1b587c5005a0254304824f0306181402b88e713ee2c1c1b5868102d220241be80550dea1144152860311e100b63e2806911ce006c22289f700da29dc5428b0706d6015c340881102d220241be80550dea0f8c2288b0b00c6019c5d289c1119100ae00d806905ce01b453b8a850a2e2c1c1b585e11192170404582e700560114016870101e2270418f86b71231022e1f1806300ce1c0407889c112320d4448888a5063d00ee00d8b0707ae00ec26588a1088101a602982e700da2b1c583836b0c3a2c042068069165a024c09d80a3064601241c8832301162c1c20582c5095101a67438caf160e2b1c0368b01081a12843ae80531ad628546bf875f019634c413780cd13da3c1c1b58e4b0bc23a7430e818b158e2c1c1b5806d1602035c1888e87081a285425080cd13da3c1c4fb89f9150a392c2f08e9d1e2a2f1c30e8069124a28c45128b0b1d8e05c446a83230a2a01247198115015e0a444f3825280d32c1c580805305ce0dac0d58b0706d62c0406b8caf081a12843ae80531ad628546bf875f019634c4137870d05ce11847258225044e0b0c15f8dab03e230ec0d781110092015c1f1868100c601a45d5873e835704fc191808d01461e94304418b960a38d42fe85150356022449081710d8214f4762826c82e32c0402982e7011a01dc10c80a30832013c23887930122182209fcb070092015c1f1868100c601a45d5873f02ce1f642c881ce82232c0474e832317462e4c10c80a30d86013c4af88311d8a01c206bc38b13720c8a066c06d158e1874583851711661eb42ea88b10b720dac58583950c76015c6258055144e28d4191813f04122b84404817104e501be04c8029072d01b65428ac7160e187403680d700de2b1c583836b0ae201b414c85170c3a17545588a850ad61a045d584570f2e38cc4fb89f90b7a16dc4d987f31e422e845008a771c96178474e8f15178e08cc743802706a20d0c10584e514421f8c3008605019a2a344708b011d8e073439e89ad031609040888252819b2ac45d5816705e63c1c6988b071c9636ac02988671ad6295c22d86c1161603342768892819b014c6d58e87160e3a745858ec7112610740388a13180e0a3c1888c99019a0732105cb070a2e187456385710baa0a64036836b0ad61a045d58a85156208cc013835100de115c3cb8e331a3e0e043f98d31140229dc72585e1158a2b045208a470faa08fc6d589391302014c76382cd0e5a27446b58c411932295c1cf847118ae317422d82750f8222f44ed86c105f6028206bcb0501ae16e41e540d78a2e27b42b885cf09be29142728b9080df2b1c583836b0ae201b414c85170c3a17545588a850ad61a045d584570f2e38cc68f83811e0e1fcc6988a010046392c2f08e9d178e11c405782751afe036c0298d6b073e08cc743820b178e0a6458385170c3a2b1c2b885d506d62a142b5806d0d022eac22b847908e201bc55882331616106450980270fe609d405789b3004629dc5628ac10a76074c06b87d511c2290445d881108a22934149827d08cd035e30e8ac7160e0dac54285170ae217542b5829900da1a045d5845708f22ac40298233161610641798167004e14ec433879308e201bc50981d30c0a18040938e871a3e0e043f982751afe036c3cb8e331e0e3c845d08a011c96178474e8f151b5611b416d845b1d8e129c07a86c100e2180c14784ff01ae3262105c7e31482291c3ea86890b0236ac5c38c9908b63b1c62b8c5d049603bc36087c1041508ce0118025003e181c1a6406d961608cc14e8299158e2e8450083350046009453b8a850a2e2c1c1b58e4b0bc23a745628ac1178e1874036812d07ae04bc0938a8708e238cc2ea87f30ad626cc74380af04ea1a0401389f9124a28c42318ec704a6239c2628451103609f441b406d853234c45638ba11402008c012801f0a2e2c1c1b58e4b0bc23a7430e83e50882))) (q (q (ReplayFast.packedGroup 6 0x204c0f5881d102e20645f98be3011632641d989f30fc22eb2022cd1f1426059c5e483a300da38cc5b980451ad630ec2bd8dab0ebe1f546bf862717ee099429a4045835e2d0c02281eb160e0dac173816700da107420c8a1308123a1c7838e4b1d3a06bc5a1806900660764763820d11aa0eb2034c3970f261c9c0aa88d5016901166a288bd1d8e02f47588eb317420e144b789731392270c342878d014217a43358c9917ea0ecc6bf806904b2011445240bd88c23c5403883ad084e23546bf828917ed02de58283ef09962c14173836b1426059c3de803f0b6201b41df83bd086e13e426a86a7013a0edc2b140a385ce1fd2045cd6b01961c344ea88971c96266c45e853d06da06bc1d68b430f7a38ca034c41d06d60e5c393806906562cfc0454069960a196413c4065960e01443c3837a80c718ec563861d160e16e428088b106d615ac625802b152e2acc3058395116601bc02b8a030b3a14b4173806c806b2c1c56380690c3a0dac01a846f0206068434083950056018c032862701cd018e56380690c3a2c1c1b5803508de040c0d08681072a1dfc03b802b0146189c3e287d905d202dc56380690c3a2c1c1b5803508de040c1ca8b790056068434080a30c4e1f546d580531ad61f1468f838100ee1dfc4da8d3118ae1c1c0f889d5187606bc3ec887b05d20b6c3c98003188e1db46bf875f0fa21f5c2f08bc7023600f41d98f07021632642b987f318ba3b1c03140b78646059c02140a381ce00d630e8ac7160e0dac017802b178e00d405b800f02da0ae454b80a30836182c58287270cb102de56384190c3a2c1c1b5802f11ae0c7a01acac708321874583836b005e02c40078ac700d21874583836b005e00ac54b860b155e2acc393815f006a003c583836b005e16e41ca82b907ca015c081809b143e11c201ac0a3160a0fbc4a1808d006902c618f8c5281472b1c0158a97155e2acc0af861d160e0dac017800f0e4e182c1958419154201a4473808b167e1bd4173879309ce093c04a85d30146003c3c982e7160e0dac3d6809902ea114461082db055e0a943198105021211c40d083e3028a180a051c5350cd21f64313408b82be148c17387e309ca29642b8806d03ae1f6404c8535147901b60168c0a80d32c1c46b861d158e2c1c1b5802f0e4e32bc5638b791a6227843ae808b00d22c1c015836b1c96178474e861d00da1a042db85bd0162028c31387c50fb21f546d582e900a635ac4ea81f1187606bc1d18e33168603dc7438aaf1e0e059c0b8804311aa2e8c05acec70759028e3058b0706d600bc5828053149e2abc545831f02be250c4dc802d0146023423880cf05ee0932036c069160e2b1c015836b0c3a0f6c1f280570ad6158403640b18d022b1c0458069160e00ac1b585e10c3a2a5c548877300ee02c43138711160a0f0c28a40b18fae1f4449b408b80d218745638b0706d600bc01585b9072a0f9428580570a1e0ae42b5806d825e312c06b8323072e040404b809b08e22a5c3058ab304a101a630e8ac7160e0dac01780690b7222c4285850e80d301b4763806880db2c1c563802b06d62cbc54b84190c162acc2a0821f04d60e62034ccaf1afe032c0298d6b0e1a00740128b93189a036c30e8ac7160e0dac017802b0bc22f1c2b980670eba1d7c29e836d035e022c30e8ac7160e0dac017857300ce1d74698802b00da189c3e287d500ca347c6d5872700d22f243f98f0700c5022e58284cb1362164c38288d70b621c9c587406d960e0dac2bb40698ae600ac58385e10c3a1c9c3f984df02da0c7c001831b188e25743b74067960e0dac0288a8080cb1f6443c40638c3a2b1c583836b005e00ac2f080bf1b2a1b0c03180650e4e1564285406586d600bc0b680bf017a02c42b98a0509be16dc2de86270f8a1f640ea82e90b5e21e42d881c502ae0e5c21f80651221018e7258b070bc22b1c5828e350bfa132c05089b10edd016e719826c809f2c042068b071c960e5c193804f10b20864057845d11aa14547588e3304a500be20e8bfc80572c2c0158b070a2e18742b987f302da2b1c1b58a85178e016c04a8067112611c420c8397015e0c9c1be80631932038406f80d50cf21124580893f009e0b14017406380b62c1c563836b0c3a019c2388053019a00ac28b89ed0ae61fcc0b68893072e28143408551150a024c53b80951d8e16f403683390b6e02fc20c80690c02181409e8eb11d0e35fc54d8d6b1a620e7c62686af16c611847838e4b0bc23a7478a820100c61d7c29e836d035e20c4038406980a6024c043857302ca00844ec84e70a8a0d441aa891906ae23ec05b82cb10f202ca033c05b010e00ac58385170c3a27b42b987f302da02fc05e836b140a16f42db816514ee2a142f080691932019c4ec8545089a2c12034cb070056145c30e80cd13da15cc3f9805300b6024c04a8ac706d60ce46bf8a9b1ad61544698839f189a02fc05e86af140a16f42db868116c60b9c5428e4b0bc208043af853d06da06bc0458123038a018c7638068811703344f68ac7160e0dac28b861d00560ce46bf8053153635ac2a88d31073e313435782010ebe14f41b681af01263a1c04a8a050d0215cc5b1801d08c23c1c4fb806d150a392c2f08e9d1e2a2c0465688e702d20df42e98ec71b561b0c41887ed00e21b3c7598bed0dbe270c4fe8a790f1a) (ReplayFast.packedGroup 6 0xee44c7864d0e4606e4200812114d22ea2074cb01068a163c19e8aa50a5224e41dc87690c5e06e459f866305b62a7c31a82610209018603b89d11a8a350c41688270bc22c344e584471796274c1cd89570fba1e3c20a810101c218ac5f38061011a263c12389b508ce2a9419a858f0fd6299c3298b0101fa189c28b87e680c32c344ab816700a60b9407680e9010a071c0dc80610c161cd42aa840080c3193c28b80608237193c552858f14ce194c31380fd1601041e083808d131e26d43058aa50d26163c2aa8a670ca62c0427c854b160e0d0c0dd410b960a00fc0858107022202140794111960a16c45eb8d430bdd042e58285b1007e2f5c6a1808d0bdd041e304824d0c1614a2082c3170562086c18c40fd8fde1fc407e86f280ef040c2f08b0d12ae1f743c784150202059c070805305ca01dc2948985131202541a88609020e12f4487832517c21fac36a81050213178454841078bc22c344ab80770fba1e3c20a810313120d4458285b1161630b2082c5711a8a145c4fc8547167e139452386810fee1fe45838c5f08a101de315860b00ee182c315810102ce014c1728105006e16c41ec89a300f626d2082c60b0202059c0828b230c56059c172810510ce1784586860b02061f743c7841500a62f9c1a88579012a1004126822b043a03343c98a770686041c29789b51102268403a86fb02260b0422540779616059c1728b05006e01dc18d8792820b182c08187dd0f1e10540b385e1161a014c1728be71a86071c272810506a215e404a8401049a08ac10e80cd13f229dc2978a1911022e1c37c89a106fa2cfc2cd80f0820b1784586860b0206255c08080e100a60b940828925124604046a181c70bc22c34305810312ae014c172878f0fba2f9c14a895702ce145c1be854b09f20cc404689a10e9a1b64078410589ca350c0e381670f1e1f745f385230a2e152c27c8571066202344d08be10e9a03c439c829e8207178458689570202059c02982e50fba2f5c5f38d4301262fc43e3860704560334294824d0a2e29dc297834d1102268437c837d064e084c58581c7098e03ca080cb0b160e03842f08b0d13da2f5c6a180f7154225744ad879512ae0ddc31a863316a22c1425b8a5109821a0c2af836b0c1a242c1f240f78ede1782072c5210fc503864328b0681bf121c1a5840281af18d4319849114de1d94306860103fd0356585844916722ee2067c1df03ce159a066cb0d0456149c01540c989ca29641ba40c583ba079416d40c380a20e5a05dc02b017502fe423802b0c9902f617384388177115432640b9995a25ac3af80cb0e1a2754580853d0e622a6c30a80b8816f1d0c05b8ba6817332b44dd40b7939e19aa05ac925119902ce3aa86628157014c04bcaa91425022e26782ec8113274c2e64077960a014c173896307462aa40d1831b063d01b645e813680d702a40b2877080d3010439c856e80cf038c0b58187162d0196586802b151d018e17380e480bb2c34015890280b7030c064402b80562c2a02cca5b075901165828e350bfa022436040358f26277418f402b8c3a2b1c583836b178e00d42f0802b008a106c03b846f0ee60b9c0fe870516a225745828c4718521a040ce805707ca13e409684df0ac60c8c03685051426055a022c63b0f2a2abc3254035960e2b1c1b5861d008a1dcc03b80b5006a16fc03440358c3a2b1c583836b008a11bc03380ab002a004c00680b500ca018c01a802b178e022c31386810a6a05ec0bf805d00b62964381805880b7014c1738067044e18745638b0706d60114237806b0c1200d458088e7015e02ac031802b00ca2f1c0068013002a022c31385350f5a114444e8d6b1afe32b43ae875f01961c344ea8d3100ee02d446a88971e0e392c2f08e9d1a3e2fc45e489e71d0e15ec1b681af1d8e2d4402d408b8fae1f4410a893680cf02d41738065008a018c5838ac700560dac30e808b0c3a2b1c0228067016a014c0328b0706d601dc2378063006a00ac5e38275016602ec05c817d063205ec195800f002e141c04b8225013202dc583836b0d02137c62540b78c4e1f543eb874b180e24dc31a83170b26038c177408b8a6a189c3e287d902ce022c0a08042816b00d465680cb00a635ac386889705ce019430e8ac7160e0dac022846f015e018c7838b010056392c2f08e9d158a2b045e3801d004a15cc54d8165048a34c43ae88e713aa01b404587ad04ea11446bf875f0a7a0db40d780b500a62a6c17387c50fb21f5468f897102ae36ac5e48e3308221b0c7638220816b189c34084df05060f6c2828727102600a414b815710323b1c5a884451c663a1c5a18bed159e0eb43618bf3061a36aa045c2e706d6158c3f985350e4e189c19387c50fa2219c28e846480db014c0b282e70652089c0358257018a02fc2c9895b0a6a311a02cc05700b101a659b8057141d019e583837b02de16fc1b58067189501960f48045960e2b1c015861d083a106454b860b156602dc563840900562a5c55982e71ad600d465680cb0e1a1874032875d13aa34c444b8aab0c163a1c20c841d1542018c7838b01160e0dac72585e11d3a2b14022803516021874563806511ce10240158a97156632b43ae8d3115563a1c0318f07160e0dac2f08e9d158a2b045e387c50c5629643138ec70e061a0c532853500aa01bc02b87810f5a)) (q (ReplayFast.packedGroup 6 0x2b671981771afe347c1c080db00a635ac386871f16e616fc1d28203174606641b586fd05ce30ec39d8b4301821e4c05684111d0d033e0cc8203160e16fc1d2802b06d62c141738053019a02cc02e842b020224943ff84f903ea033c1d38ae911890306241857d0491012e58280c1160a296458385bf074a2c2c35c870f06d60df44fc89250d2203f432b82270106029c1ee805500961cbc27c81f50ace07b416d40c1900602ca05bcd1f07e203ba056ce33159e1b0c1ad823a81432a8407380a112ae014c6b58d3112b625741088b0b0f2a18cc31a85e117a62a8400480ed1a3e0e0462b80b701d2087430d8105031a0c9c06f8c29063e045c45e850506d219f45e880ad0672326465680c1160e261c26640e9816e03b44ad87950422257405085e117a6255c5508d7f005603a40828f07001234c468f838118ae014c6b5875f073e275452b8b0b1d8e3a7419380df063e1c9c17d8bf515160db4719873b01820b3c6d589db014a3a1c6118b068183014c6b58d31073e002468f838118ae275452b80df05f60db45858327063e2a2c719873b08c23c1c78a82e71d8e3a742418e87160e392c5a18101018102de4ab80531ad634c41cf800901da347c1c08c5713aa1e54108895d1e2a028452b8b0b0c6618d41738ec71d3a17841958017044a067c49b8c2901be3c1c45e82fb09061184051822f02b20db47438e331afe1e9c39d8bf500e202dc3c840ed92b61e54108895d01422c2c319863505ce014c5508a5901da2c1c3408b5106d6041c0c689250d2227cc32b85170dfa03f41128b0700ae0f941fb83ff0fbe1bc2083c5e117a625744ad810586fa02ca081c31111c2301a080c08d04ae024403a840e81fb0c9c25b831f07362f341a88480816700ac05940a18422255c58582e700a63b1c2f08bd312ba256c1138087010613f411182571afe00ac07e83c5160a38cc07480ed0d0202841be80b281fb2a840738b0b09fa089c1118cad1542014c17380830422120c74380fd1c662d4207ec95d17a6178401580e91a3e2c1c4ab80531ad634c41cf896b13aa295c0048d7f0ebe2f2417d836d0e763c545fa8ec71d3a178478384611c962d0c06040b388aa1952050cb0706d6392c0298d6b1a620e7c656896b13aa295c5b9875f1602239c1bb8009031a2494351867d016627cc4288c991b56145c05c815309e21cec46a80a081db31244928baa81d327b461488490ca9030605b80711d62030475940df9a62126a060c385139219ac34280a08103121435a404f8166198c02080c0801318ac1728b3b1a8a350c10b8bd717ce014c0b38009009e26d458580df0a2e13e41b18b07010208745e8861b045e0c1c2b280d514de121c0a183f316220e5c1c182630a7e219a040c2070202013c4da80df0a2e178458680e117ce13e44268e33001211147438e4b13f22c2c0748ec71a8a350c23387bb17ae235474e8f0715d6014c6b5839f14ae1f743c784e91afe31345b98c27075a2d0c61d853d010236ac3af895d126e1d741008b3f195e1c7464c4081961a00ac6bf85170f7630ec29e8dab0ebe211c47080bf040208cc12f8b030101037e2f080e1009e2c2c0748167161a037c19380630a46248c01586ec81bf18ac3ee878f09d22bac0298d6b14ae0e7c07085e102023c1c0048e9d17ae013c46a8d451a86119c3dd8b0b1d8e03345f88e8717ce13e410b8b3b136a037c71980ed161a08bc6bf802b189a149c5b988471b5630ec19d40ed872e178406682e501c2013c58580e9136a059c58687dd17ce3514076816705ca1f745f380fd1a8903b631387ef0fe203b207ec7f70ff203b658380ed0e4e0c7c1ac40ed80a6021c118866504ae02bc297802b10fd037e1b18b0b02ce0b9401b85b112c6268c06f83970c0229bc43140e9960a00fc2658110811f145c27c8bb28103145c53f84f90a3209a413f407780a60334327860b080101ce0668c2f0c9d0186304824d0c1608ac326404f85ca014c0b3808d0bc20024586802b009e0214039808f13421824305822b0c9a2a84207404f9a86081c6a282170c562cec07085e1161a002403b802317c2243c0308b0b01d22ce47638be705ca014c0b3808d0c860a2c0158e9d17ae02240408ba90a4e27dc4fc8449098e133c743804f12922c1c1b5860307c9013e30c804101e2188439487410d1e28c422584ef040a24dc112804e81d32f9c31582e500a6059c011808d0c8601845f08077121e0cc459d8d451a86085c3c786350c6629bc0d484c1026603cc27f8089008220d2040cb0b011a0b940cf81a303720e5c07984c101ae112a030c08d05ca00fc1d18061161612e203bc16705ca2c1401b896316160c6c040406180a602340428609059623e2004c1670bc22c3402982e512ae01dc1cd810b00ee178458689570fba1e3c20a810102ce014c1728d451a86209c4168be713a2272c5e58447020e01dc4e9839b05ca0024046808501d9002603b89d11a8a350c41688270bc22c344e5844712ae03843ee89b508ce0cd43f5811b040e1f744da83350fd601840958d451a86119c03b8b0b105a209c2f08b0d17960e6c08189570f1e105408082e51676085c5eb89f713f203a458589d1161a272c2238bcb12ae014c17280fd0a2e27444e5844713a60e6c0b3860b154a29fc2a4858f1432071c2d780090c522bd207ec5291272) (ReplayFast.packedGroup 6 0x32ba083c05305ce041a11dcc53161608ec1018231047908ee6298b0b047606cc11ec63b16b908ee585863b12a22c2c31d82e7182a00ac4868517044207d4305805318a61e4c16f82dd061e08ec11e8793044508f618f858302be1eb42738885055e167c59a423b8c7600ac4868517119e2c1a0f8c053011a0b9c01581f1055a21fa119ca3303f9061e1158203030d08c60098017044a061a110c16700b1017602e8046828f044448640c5818a2c12040c081036e051a10fc02b04370cc43bc826682031784080405d8bc201720c0c5e10301062e2f0818a8223178408841378bc204da0b8c5e102e1060e2f0818280e7178403940598bc2016203bc5e100ed02fe2f080be8097178402540bb8bc202ea050c5e1014101862f080608057178401540718bc201c20bfc5e102fd08662f083ac814b178405242158bc21702109c5e1135508462f086de83bb17840ee417d8bc205f20bdc5e102f505d62f08174841b178432e40658bc201920b6c5e102d905a62f081688417178435541578bc2055a0a2c5e10289050e2f08142828317840a0413d8bc204f2104c5e110b9081e2f0867f161904ee2f0813a8183178406042058bc2304a099c5e1026504c62f08130825f1784097412b8bc204aa101c5e10879048e2f081228237178408d42018bc229aa08bc5e1022d07fe2f08a7a83fb178432841f58bc219320f7c1b903dd07c6115821d10f907be4548a7883d32c1c72581ee81f335ac3af81e913b603e20f7cb051c6a24ea0f6c47d0fd907ae42d847c83b70fe428941d980aa11020d3cd6b0ad2069c4178a730371066e2b58a0503331b4c1f241258bc206ac0cc822b00a602340158b070036008c0ec816705e601845b0809100ea0dac09280530036008c0ec808d02ce0bcc015806116c206641158b0b0336145c0ed88e3020a221405087ad064e13241cb41db8332076a092c477024a076e16189b8824b238c09241d982ce01620cdc5270055066621e81990c3a014c0804199887a2c1c1b5802b0332023417984010c1214340164101811a0bcc0b384010c1614343268aa1020106660158a6d0e262a84595405d822e29ec02e416b8e861f2a0b1c9af0d91051e74e84851195041e1eb83eb169502a6054842881ff0d2421183a881df0b9c01981c503b61f144e640ed804a007443e887f0456155a03ccd6b105e06e40a58b451402070c03c8be10f4103ae3f689750f95037635c888c809b130438d80ea808f2c2c0b180d7059e011c0298167028e016406b82030d7224b458282f3017e01943058517026e0444085807b080203b404a85d3070e2cfc60985c3064e0e9418f810703b1011e0b186350c66035c16482cf00a6059c0a3805904061ae41798b011492011c11180bf00ca182c28b82550802150c06e8b0105e600cc0cd804d01fe05ac2ae40dd863e0e5c08384b701ba03ba0b1c6b90299035e06b85e0829b030c22540d796162c1c38a816703320bcc0b18b070b7e00ac02c8053011a01cc0308517054607ac3c9823d08320d9c22584b70c6a130412e83e501ae05342a441eb960e16fc35c867505b618d406184b706d609740f7416380562c1c38a81eb160e058c0cc82f305b6059c10184f90b7e07b41b081ef8ace07bc33641ed8b7e0e940ec41eb82ce016428b8727010e01da0b1c7150b7e00ac0b3805902d21e4c20c836706b2058c0ec40ed89ca1f8c07684f88337066c5ab41e98cd600245fa41e782be1dc2072c0e51481079615d838713d20bac34083091632110c46c87ad11760a4c442407380b2014c039408f8046007c047407f802a01fa066c22901990436029810c82a720a40a941df89e614620eec02b040900d6029803483b30b9c40241d585ce1cda05ac7c50169073617380f2811718cc04541c793522c020b7c14702dd071617388668377014c34941b986162c1a0d5c0530cc106a60298bd080db35ac036419793aa07c43df418b824604ac59f835c82e319f40b88320830700ac0c1403b803a00ea0c3c94105e9060e0a08a8e83032c344278abc80b3016458640bf817e2c32025c04b161902ee05d8b0c805700ac586417f842a2c32092c125161905f61a28b0c82f70bfc586417588422c320b8c3b3161905be3228b0c82db0c7458641698aaa2c320abc4e3161905165238b0c828731245864141951a2c3209ec937161904ee22a8b0c826f27dc586413394fe2c32098caa5161904be5558b0c82572124586412390962c3208dc84f1619045e4f68b0c822327e458640c9960e032434183ca821b0ca437a86470069042e02982271551041e1a184fa820b238c37a888281ff136c2a580ff021a065c3ff40ef8e1620ca076c03916b103a63ec87c50745033e58086ef04f6220a062ca590901030622c8b0c816f10641ad40b38ae204c448b40ad8dc20f32050ca711619020e0b387c680b32a844ab80a10f2a08442f08bd312ba256c583836b0b7e2c2c0288b51160a18cc31a82e700a6016428b8727019a02cc02e80870106249412789010332180428d81d50a121b9c0628a5d07e60e9a02ccb0702ee35fc585870f06d616fc0288b511c662c1472586330c6a014c6b582e71d8e3a7437e83a50096347c101838117461c3406d80cf13da0df44fc8f07124a02dc38f8b73015a36ac1c382cf15ae120c080857d0d3a3a1c6138be300b1)))) (q (q (ReplayFast.packedGroup 6 0xc7c393831b0fc600940958123026628fa012c60b160e235c00980bd02160c7c20c844b1afe014c6b5801315361abc0308d31073e313405f860b160e235c085872713b238cc5b980bd063e0c6c2b987e3161e05841d8841910a60d9c001812f02623c1c2228e871c9600f401288e111ce236c4748dab195e2fcc61d875d0d822d0c3af8ba70d8603ac417814b115203161e3821311e5009608885af0026018405f85730fc605845838333018a2cfc51284b70982031c3d68567004a015440684d905420a9c301402580260094029802b019a1eb40098025003a088402982e705522d8443580d309b214fc323880d05821d6c1c840cd910202bc37a810f022a0b0406c40c78026014c173802b01da221439e836f015e1ee415440c5805629043408a6514ce0f6c2b383e500aa1eb44428267102613dc14b8b40817f004c010801d044200ac0b781f50c1607fc3d840bd844a067c0ac405b80a605841738b050636258c01b803f0b620c7c3c981cf010e016a03ac0dd00d310641a04061960e004c110802b0b7e01840b483a480c3018458385bf160e02f411185f1035901860098221160e019428b85bf0749004e0098b78809308f462e403d805623fc29189250275006e53c821080272c2c009822101ee2c1c46b80df02ce0b9c015803d018e031400d8049011a021c19180a714260c7c16d81031212080c05f87ad0c1622140dd8543054a0abc5374049807a031c062801b160e08ec11080130c6618d404488d701be014c0b38e4b05ce00ac20080610c16180405f857d05b6067c0248b07018a08ec110801300a60b9c31a8633080218042be860b011200f4725821500d2103407d89ad07ea1102034c0530802182c173806901e101260248069022603cc03a84a706460d640a840a788320d62024cb07081a047c4d683610c06105a00dcb070442004c319863501120b9c029811d00920e440668b070036012422080a7023202bc08e83910442004c3198635011200e44e08a4f11ae037c0b380ff0832214c080811d160e0124255823b05ce00ac0018367027e249409d888110fa0a940e5410186a22f0c0dd40ff810e025411082e714260c7c16d8043065601943ea85d302ea1fa42a940cd880225a43058214818b031c01e8b07002608ec11080f711ae037c0b382e7005608ac1658793019a07d418d83670832214c1ac81110b1a182c1a8840d096e0e6c072801b0086012409f811907161f1406284410956289459f80af03ba029c4b4861902da1f943ad880c81cb18d4319805302ce0b9c191808d049a190c1518a6f0eca201a063cb0711ae1304063879315f1031e2608b0703b600f400986350c66235c06f80c70111037e110802b0a2e1c9c0438076818f08ec11080f700a62fc451781671c962c1c17380e500d2182c03d832309f22a9c094854a80d300fc719822101ee014c5f88e8708c23c546b58d31073e295c78382e7001200ac6bf81f5021202fc0958123026e36ac16d832108b607043608d1f047e037c07f882f117a2fd43a2814b0e622d0c3a1816300cf22a4020c3c7042223ca01ec03d0832010426084b6808300f411d822100262c1c282841906b2214c1a88367000618cc31a82c101120bf425b839b0082023448c83230c16015c0dd86810b6e0634033806911b9010611080130c661e6c01e8505160e0d9c31a82c101120bf4029802b080201dc30081110c0601a42b3403d80260b041118b070442004c3198635058202240298bf1058a0c4446b816705ce00ac393831f065624243d680690242076c26080e5008200fc01e808d020201ec03981f1018e0184091860b026e02bc0488b3f042a0ddc2c481150e7a0fec50d8656807b2c1c0ed801305820b14188832311da0fcc55383e5088204a43408055089e00f2072c12104422c1c17380f31382075404a832309f2077c2458aa681132c1401f84cb020e0ef2034c23b0442004c07b86330f361eb416082fd0c6a2c1c01580e50c16180442a81f50c0616a40918b53167e0d442a7840d00d2023448c832300722702034c40d0056088400981f50246042409b8377040a16a43d6805305822fc4162831102ce0b9c044898102fe01a411c85a9018a196c0e98a1b042e20420bfc515018a27ba072c31102ce00ac0dd87e30a9216a40338b17055e22140918b3f09be0512009cb07044200ac47c8b0501ca1124492818b16722c2c4a881f5099e182c0ff801500ca145c009831105fa0c3c16182c70f3606ec43c816702fe152448485a90f5a271c58b4013960e004c4a888d714261a1a072c8f9160a004c0c8816700c60394092895108e902b645486a90159039611d88f9160a064452c816700c61394009822101ca004c0c888f9160a059c031872714a213940de823b11f22c14583836705ce04fa0dec32309f20d0c5a940e58f26284c23a874b10de019405f84f91436182c0724191847600543ea8a4114ce299411080bf025e182c032851704060834583801316161e2c470812511f22c14173802b11ae059c509831f0f2600d40de8909037602543d688851132163c58c87850fd60cb45448234802b2c2c58380130f16235c23a4013801a004c00a81511615022e30285ad011506360c68191028502b605683c7042508fe6bf80531ad600246988d1f0702315c3af872b049608f65e48c9902e2) (q (ReplayFast.packedGroup 6 0x1d7474382150ebe1f040cb8c991876054c5a1882f106207b404080c4807f000c0168049007a01ca001c0231c66048c095803d005a2cfc5838e4b00423a741018dab0456014c6b58013195a032c3868b0104420b9c6bf800306ca00fc00184190046048c01e822105ce03dc02085170266012c0234041840600f411080f7024604ac0168b3f1202035a01fc75d02e21d7c3e08197193230ec28284111686029c74381ed007e080c6d580531ad6004c65680cb0e1a1d743e08c3b1d0e00246bf875f1a62054c418882f0102045c78380c4807f311c08485230d02182c02b87e302ce02a2011cb0700d22c1c04584cb024604ac01e802d167e0124010822b01460dac1f680731756145c1028681064e0f2c02b831f00461bc2016cb0700920084101822b007a0b9c58283ef0996022c0168b07160a012403a402d95160dac01682210056045c0ff8b4911f100b601686350b7a185c16a84bb034201bc181402d9e0e08ac5838b0506d60fb401184f91c9638d41018dab00a635ac0098cad01961c343ae87c118762d0c2308f151afe1d7c0228e9d007e024c74381e903da00b41238d950d8601f4020403f960a2c1c02982e7045618241f5803f077900b6582802d160a059403584e70e4e0fac493402d87ae249c18f872703cd008e1b5805305ce008c04687df0c12179c0168091010a185c49e4049883a039c583836b007a088407b8f0700262c04029808700423a741018dab025608ac6b58cad01961c340158d7f0092048c095803d167e004c58088e7083a014c11582e7010e18244f987c51756145c0998137040a1a0435184f1009e2d444f3804b10a1012668f80d717e22aa403b83491a623a1c30581370f82065c5e48215047e30ec1dd8e331d8e0292010c123025600f403c8419083a02b4051802113e638d40108079083a106401e822101ee02b40518f0708123a1c76382031b56014c6b58013195a032c38682e71afe03a478a8461160e392c06480dd0bfa01141f78b930eba31343af8c3b0d860122010c0ad011601e4234841d0832048c1158517040a0c9c1cb8089002600f41108123040a028c09985170116132c0958b0105ce2cfc10a8bab09be008447c86350165022658388f90c6a284c0aa8088815b00f411080f71e0e01e42048e87083a106476385f7040636ac091822b00a635ac0098cad01961c346bf80db160200245828e3308b63c5423080ad0a2e04cc1028327072e1ae4698875d042a1d7c3e08c991876054c39d87330e8605ac367821114f222a41da88c31426055446a8983003502b601e8b0500f2107420c807384420424305812302562cfc173802b13e6148c2728a1302ce21bc03981c509f22c7203ccb511c663b1c01e85f7040636ac11580531ad6004c65680cb0e1a08840048d7f01ee3c1c78a84611c9601e45a8803d024604ac5828b3f0bee296402782050a4501e668f80d717e20d246988e870f82065c5e48c3b17ea03e45a1882f0e8605ac00d86cf139e08445a281ee809f392c01e822101ee118478a8f07024604ac5a88b05167e38cc76382031b56014c6b58013195a032c3868b0105ce00246bf818f1202145c099804b1a621d740b8875f0f82065c64c8c3b02a61ccc417804f1d0e1d0c0b5801b0d9e28040e1821100b71e3453c899b034e22a2027c05304560b9c3e14049968620bc00dc9af02c6052c36788a9003500f601e863b009206cc2394049807a004c58082e70c760884015805b0092182c03c8065028e060c4a88a0d026e28cc086804f160901e631d803d00cf08c4239405b8456080c17a403d807a2c1c2dc8b0710be00340088187036a004c580863b11ce088401588af0412016c030c1b50c76134a02dcb050c5a01441ca850100aa233c428821f16ca0c9448782330b450126110802b03e900f60068011030e06d40098b010c76239c110802b04120096457802509a62c1a012c1b1036e2c1434b8a5916ca014432b8a2d101d004e0098b0a80430c9c05e831e80270884015820b160e235c00980250fb21f543e287d100b6037c010802b14622cfc091890c80430084187863508d500860298013153635fc6b580611a620e7c62680250faa36ac61d86af16ee06bc58380bf088a3a1c72582e701d238cc5a180090f8a347c1c08c570ebe11f407586c300b61f4400e80210b0e3c1c78a88d7007a1e4c033403d80a6004c54d8d7f1ad60184698839f189a00943ea8dab18761abc5bb81af160e02fc2228e871c960b9c0748e33168600243e28d1f0702315c3af847d01d61b0c02d8bbf0fa21f5c3ec85731e0e058400e82210e960b84319803d0326012405d8bf50c162d142738079108602b201ec221040a0514084860b0fc5009600980bd160e235c0b08221005600940fa822b040604ac09180c7007a004c05e8b0711ae14140a8403d819a2cfc0158221004a07d4101805300262a6c6bf8d6b00c234c41cf8c4d1b5630ec3578b77035e04ac05f80bd003a00842c38f07160e11147438f1511ae392c004803d14b2347c1c08c570ebe1b0c41880eb02a2019e001804917ea2d140dc8066807b004c0158221004a07d411580bd160e235c19982230079033602982e7160a0c6c265803f01160c7c0ca83bc818f0c3c31a82d2807b088418f841910a60d4435f84b6804b004c05f80bd0ae62c1c46b860b0216) (ReplayFast.packedGroup 6 0x219428b862680872c2c001868100a613f410e82e710ca186c0b28a170f3a145c393851b038a1f14313402780062c2c00e81ab09f216dc183821d05ce0dac30d8323002600d431980270fb21f1416d8c4f02ce130424383f3096e0e0c1cb80431616000c3d6801d00a6004c2db8681043a0b9c1b580470fb21d2c16d86330622096c627816701de121c1f9853f0705010e0e2851d0fe5009e34088650c4e145c0248026806b000c016c21d05c60352013cb0b0006007427e831f008e0dac01383d11149009e585800309fa076401a8311142619da00ec00310ca0dac30d8047008a239409287d5005a007427c804300961a0431385170222285c2b2803506461eb435183351022081409e8181106e076409380268097000c30d836b024a0074016802306060c8c1f2812d178209d2021c0030c360dac092801d09f200ec58280431616000c58284cb005a161449388f907a20b44318404380461a3201dc0d10005007600e82e702ce010c16884d6803b000c5858ec7003e007409a83ef13f62f9c196802d1d3a219402387d5024a01144728d3100a605ec6b58e4b19320e7c52b882913aa013428b81171e0e0b9c1828cad133601b41b681af00961a0401d84451c663a1c5a182190bea13a2026cb0b07de219452c87d506d61a0c02b404b80060dac30d819a80832c2c001803d86d61304267825d116900d6001861b00821592016c02d0402140a016cb0b00062194092861b142e09e4022805302ce0bcc02387d511ca0dac0cd86810b7a189c09b8141005a1eb40e488090182050c0ec86f702da00f401a8605034900b6585800310ca011402387d5024a186c50b827906d6066c3408627028204442db85bd00a600b40b382f30fe6023c27c80390096013c117805b167e1bdc0b68207007a00d4026860515e9016e43287d514822eac272806310de0b44239404f8faa189c0a08137022205f410088e5023604cc0608157167e198c35185cb149a29544998935050217444c4404b860a000a024c0b71615011e0bb8002808b238400181250ea213e43ea8b0b000605dc27e861b038e17ac39380550fe6010626f8b7a807b000c17385ec806b2b94001402d8106000a015c00309fa0a12011c0030037186c1b588be8027000c004c6110519000e585802b0442000c0fa82e700123a1c0298093098e182c0098b0102162da45838411006a226c19381dc80133b1c0298d7f1ad6004c656802d0eba1d7c065870d0f82011471980db16e6392c024801b001236ac725802b0442000c0fe8111008a2c140098b01005a04dc0b88c991c66014c6b58cad01961c343ae87c11afe1d7c0fa812f041a011c01e8a2514ce299401187810e861714398403d9c96011c016803d0faa08840098b0103060494583802b000607f40888045160a04dc0b88c991c66239c69880531ad635fc4f487c90dd602e434284b2801300b401e801b1b561f547258b070056088400181fd022201145828013160204dc0b88c990a2e38cc0fa81ff11ce34c4783860b195a014c6b5800901d61b3c0208a791152012c1108013160200f40c181250056000c0fe8111026e145c0228b0511ce07d4097860b041a39844fd868509f2033c34487e3167e0792025c14b105e012c0158221000607f40098b01005a00f43ea8175030604440228b05026e05c464c81f503fe118478a8d7f00a635ac656875d0ebe239c6988f07025e182c1738009144a2cfc3e486f50dd6191c08285d303e60aa44bd897709d20c9430a80710b8a17a474e866b1a3e1fa40be8619128e229a025c02309ca286c52c8b0f0f92347c30a84f480931b0439d89cf0a79011e01687d5024a00ac110800303fa04440228b0500262c0409b81711932145c71988e71a6207d40ff860b00a635ac6bf84e514362c3c3e488d5017212ca011c02b0442000c0fe8013160200b401e87d502ea04440228b05026e05c464c8d7f00a635ac656875d0ebe34c40fa812f041a00245208a6714ca1e042e285e90cd6347c3f485a10cae252c453401b9c9600f40158221000607f40888045160a004c580802d026e05c464c8e3303ea07fc2308f1500a635ac65680cb0e1a1d743e08d7f0ebe34c478380091876054c0118197168620bc075801b0d9e28040e1805b008101160158221000607d40ff808b0996004c580860b05ce07f428b813702222764022857f089218d405981670ee10116022802b0442000c0fe801316020b9c193820503ba1bd4023404587262a2c0228b06808f191c49540458056088400181f503fe182c02981fd0a2e27640098b0105ce003c112896302be043403d8943014202d41f7402d808a00b458340458d722c1c422839280833c1c109402d8056088400181f50c1600b447f85170d7216fc02880c3074a042c0158221000607d40ff836b11fe145c305831f096e015c05384c101c900b6016803f8cea08940a6402d8442019428b85bf074a0dac09281990056088400186b9018601442df836b00ca04dc28b8b0500ba29640a380131602238c221856b180a09dc057832100fe03f2011ce4b160e014c6b58013004332b4065870d1afe1d7c3e081ea800701240108e9d040636ac091822b007a014c6b58013195a032c3868b0104420b9c0048d7f160e392c01680231c66000c07b803f1e0e04cc1028327063e057c35c84831a62))) (q (q (ReplayFast.packedGroup 6 0xd40298473002e067c48e850702ba026c16b8c150c8215843f987a30aea02bc333801308e10066586835d0016022c02c883916162c1c174803511ce1d3c3d1836b11a6187405786f5037e2a542378471154210745098c0905ae23e40fd832b0a0e057404d86410a6a15843f9808500270ccc018807f0031002e5868b071616112c59c844912a2107426784d7004e01a44a884d7156a004c01a8b0b160e2254586879506ba18b40e88e3300b236ac26b82e9096211243cf8f07156628dc5148ad308c234c42fc8d7f0016116c78a8923124a20fc0248ac505ae0c4474e8a391d8e3a1c72588d710e232b402a89e1101a202400e83c1104a21dc59f8c3b00c61b6c0d78b4319322adc15a88c100561dec68f8076804f2c0446b83970e4e2b6c1f340138f2a2c3456d8b0700b22c3458584b515660dac41c80490c3a0d7417488d30026067c48e809d02ba0b5c04d86410a6a15942b080790ae216f401883510a7214c42958c5b0792075c07a825d05da23ac61a4013960e2b541ae808b16162c1c02c84490f3e3c1c2688b0d096a2acc469836b1072012430e88f905d200d4473844b083210741cb8a13006621c402a8027172a004c3e28bbf14461cfc35f878900da0d443d680310ac5004e0458b0d1616016458384b515662e5447c8e33006a34c42fc8d7f001636ac22d88d7195a27841e08c3b0e762b4c23088d306d63c5441c8049158a18747438ec706ba0ba404787ad0a6a158c03c80130062139403d402780b22c2c58388f91c6600d4698808b0bf235fc0058dab08b6235c65689e1078230ec39d82e905ae00cc473835d0f3e3c1c26084d1099e2c3456984b51566234c1b5883900922b1430e8e871d8e009c3e28bbf14461cfc3c480f5011a01b2013c4610c3a2c34013868100f2004c404803109ca2d8c29b8866804f0dac78a8561140a1eb40c28026811f239c58688390bb223dc013408d8f5a2372013ce9d1c962d0c5d388c109d22094013408b961a2b6c56840819e2a3c1c2308b470101021e24b846112c1020e18881f7010d01be3d484508057205c40d802a80db1764037832480d7394c035806c80eb0ecc03a40778c4a0ea438385b30bb630ec3a18ba7010601da044c3850d85021e02a881280df20ac0374085967e01e2041ca0103862f8201ac083161a01c45ed8b070e2a2acc41c8085006a1e52042cb0b06f605cc5ae40819e5e0202041c03711f9020602385c91e4e0ebc1e98496809f1b0c027402b805620da01ac61d0c2600d203fc129006101ee292886680ef264403b407994b21f14009407792aa2f7a021cebb008500161ef800507b501d6582869914b22cfc32d407393fe0cb45c9404f809e3a42035cd951b2e008c035404f9c7a013a034cb0d15b501760348f18809f394c6074031806200de56d8236806301c426b8b0700ba36ac0388b0b006e0b9416a82271872013c6288e3304522c347ab8f0709621184235817902ce07e455d85951afe347c1c0837f0b3235e46c687cd1b6e2ca443086ad0d622c9c35d85a700623c547978ec709523a1c1388e4b00e5013e585807105ca0b542358189062200dc02e8b070452244c5868aaf02ce08ac0298424806f2c1c172807102b62c3402e814902ce36ac2a68f211eae3c1c28284b1156a11ac0bc80371c663b1c6bf8f151a3e0e041bf85990d5a3cbc45181f909522aec2d38e870b2a35e43588d8d164e1f3435d8db7165221841388e4b009d01ce76382e502ce00dc71984a91d0e00c41b9804f9a3e0e041bf8599157616546bc85a71e2a3a743568f2f04863c5474e8d1f07020dfc2cc86ad1e5e2aec2d385951af21ac46c68b270f9a1aec6db86c1165212944308e571cda1dac04f8e531d2a38f475483ab0d9a36cc3678bdd009e0782038cb0b0c7901760388b0b15b62c3402e849880e301c40d1819f161618f45ae4071960a2c2c31e8c2b05ca0b542258225133e0e5a037c6a1101501b63618e3c809f2d9c027406b854a2c5a022c3cf131a0112034c98d1e1d0196173879305b101665868957156620e402c40638db219e2024c0491619016e75c804380b63b2c021405d8c722c2a027cadd0c1e013a021c69500850116477804480b723bc7804059961a2b1c02440538c3a184c024404f9e2a118436e8f191e4e1d9a024cbdb0069011e78e8f2c808b3c1478940439dba010c7718ee88087128c77a4041898e2abc2ff403595322c32015c9bd138a2c62013c6a11025008e6ca82af1b2d007647387ab1011004e5218bda800f1acc003400586e20012000c14f0001000e58380031616186c1b5805305ce08740d5802b1616000c00e84fd060e06ac10e82e706d6186c013802300260dac013805680270c8c44480130e4e0f940d0841707e600a401a803b94de0be416d402b960a0fbc26589b109f200ec015892707ae285c3ce85170c160422013c003045e2c2c001801d09fa0c1c10e82e70086009c02287d905b6228c17c8727072e06a402084b6808b000c58585b70086009c0238633003e08742228307008a012401c804f050e04e402081cd096e091c20c83970156228a027c0031616014c0b380590c66007c183821d05ce18240dd80950c1624e4027801f0f66083c001804b85ce012a027ca6f008201361c7871b132d012e17c832e809306a400140478006007425740458d02) (ReplayFast.packedGroup 5 0x3a1c2638032800335fc00a8cad0196036c0058d6b0e1a00943ae87c1006a38cc5b9800d0002001c008802f03fe11843af8b0111ce3c1c3058071006e3b1c6d58c3b0e76010401f800f160e392c01080eb114a1b3c0188a7908920dac01384cf002611a43d683030b7a16dc1e88e5f00550106038878a807f30843c98004806b132c019c071089100c60188070804f3a7478380eb0d9e3c540188033004e29e2012c63d006e00fa010ce4b160e002c6b5801500410046007841d0832080c11580710be5003601b863b00ce009458385b9160e217c0068011030e06d400a8b010c76239c4578a3b00c22c143168051072a140402a88cf10a200d45b28325121e28e42d14025836a0054580863b11ce28ec012401580e200dc00a4035843600062f080008067178446040318bc20202017c5e10091004e2f08012805722a40a58b3900d5009e044807c804701c40348c1c803b002c34940198016198200bc00b17a100060008b0c802710d458640078f2a01c2002c00b012d000658580e100e22b6c007841d083230245838ac706d618740028471001e106456d8dab00e223e47198001195a032c0058d6b0e1a225c22d8b05096a3a1c7638a7515062c0472585e11d3a3c5410e87931afe0144224862d1a621d7425689d50ebe30ec0d78b4308fa1fb4003891300822f14009861d158e0004656807115b636ac0058d6b160e12d474388f91c66003c20c8793044a112426b821d1afe01443ae875f160a2a0c53a836b000a11c431684ad1c96244c02081e3091e27f4039804e802712542478ea511521a143c68a79008a004c02d80430dae1aa41a98bc91336347c64c819d00e9001e7438e9d0fda3c5400b4005958e003c20c841d15b636ac0388b0711f238cc0008cad0196002c6b5870d112e116c58284b51d0e3b1c5698a7515062c041b58e4b0bc23a7478a80af08ba3ac400e805108922ce4316875d099e239c4ea8c3b035e2d0c4638c09043a35fc3af847d045a29e402280130102016c5288913178a3a9426b88a308d600640a5882f0d8636546cb839d00462e4c5f180e310da0adc3018005004e28dc0038082804f2c1c58289130c320fdc1f2401d88320e5c3c9891c80332c1c5628ac11cbe39845f988f7062a01ba00bcf0708c21b3c4608081070a29e4361805e80030004007c0710895000656384190c3a2c1c1b5802f01622c1c007801700e22b6c23989510002308200bc36b0c3a01c456d8b3908e611244a884cf00ca308417e809911b9004e02e80470d96021c1d78070801701c42f080690f2a2c1c5858b0d0016234c1b584b511f2006458088d701160164559883905d2)) (q (ReplayFast.packedGroup 3 0x14006800906d6001402b400986462224004872707ca068420b83f30052004401d4007960a23e40384005800208bc0008b0b0b6e004c00a80210c66007c10e8445060e006c00b8039000e0a1c09c800f039a12dc1238419072e0014451400780022c2c00580070c66007c183821d05ce182400e80950c1624e4011801f0f66083c000804a804729bc007804c802f005c0004021800200dc257401b9616000427e87270bc2008a009cb0b000216dc01b800b060e0874173879d0c02004a00ac00100320c8c0008b0b006e0c1c2db8009002701c4008c0010059003e585800100790036000801a80130024000cb0b0002) (ReplayFast.packedGroup 0 0x32c1c0038b0b000200dc27e830700320874173836b0c36))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 1, ReplayFast.get4 done.1 0] = [0x4000840042040000080800000000000000000a0408004000820200024000000, 0x8000840042040000080800000000000000000a0408004000820200024000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4000840042040000080800000000000000000a0408004000820200024000000, 0x8000840042040000080800000000000000000a0408004000820200024000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 1
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840042040000080800000000000000000a0408004000820200024000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4000840042040000080800000000000000000a0408004000820200024000000 (by simp)
  refine peel_all [26, 29, 45, 53, 59, 74, 87, 94, 101, 103, 175, 183, 206, 213, 218, 230, 235, 250] 0x4000840042040000080800000000000000000a0408004000820200024000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 47 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 46) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j17.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000840042040000080800000000000000000a0408004000820200024000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8000840042040000080800000000000000000a0408004000820200024000000 (by simp)
  refine peel_all [26, 29, 45, 53, 59, 74, 87, 94, 101, 103, 175, 183, 206, 213, 218, 230, 235, 251] 0x8000840042040000080800000000000000000a0408004000820200024000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 47 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 46) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])
