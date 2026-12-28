import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c6588b)) (.fork (leaf 0x102159) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2844e895) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61b43582b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d638c658ab)) (.fork (leaf 0x19623c45883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc9d8c240)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x10a163) (leaf 0x12c828))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61cc3583b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xb9d6c236)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1bc2782f) (leaf 0x133836))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xba15426845)) (.fork (leaf 0x1da2b44682d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1161ef)) (.fork (leaf 0x1a62cc49883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xd95ab248)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b6354698c3)) (.fork (leaf 0x10915f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb1d5c2b6)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3746d8cb)) (.fork (leaf 0xfa1b42682d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xee19c1b827)) (.fork (leaf 0x1d22c454889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd1d9c244)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844e821) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2022043e879) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61dc39863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ba3544e895)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x143856))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdfdb836e)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de33c6384f)) (.fork (leaf 0xfa1742a81d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1be36c6b8d3)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1d61ec3584b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1111a7) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2744680d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xcdd94242)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ce19c31827) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x6a054)) (.fork (leaf 0x1c22844f891) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021fc3d877) (leaf 0x13b846))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11d88a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61d439853) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf61cc35863)) (.fork (leaf 0x1822c4568a9) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2744c895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdcdb224a)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635c69853)) (.fork (leaf 0xd619c31843) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023fc778bf)) (.fork (leaf 0x17e27c4781f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021e42c839) (leaf 0x139842))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xde1ac3382f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16224447889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd5da4246)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1d21c434867) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1322240c809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1111e9)) (.fork (leaf 0x13224444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc658523e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe2dbe24e)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d636c6584b)) (.fork (leaf 0xc21742681d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1d439835) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac678cb)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61bc3582b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xea1541a815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15a2744688b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde14427847) (leaf 0xcbd9031e)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b235462855)) (.fork (leaf 0xee19c31847) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x4f01e)) (.fork (leaf 0x1822844f89d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x10817b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbcd722e2)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021c437851) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2744a893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xdbdb024a)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e635469893)) (.fork (leaf 0x1021842f821) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021e43b869) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x11a804)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe21bc3584f) (leaf 0x107607262))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1da394668ad)) (.fork (leaf 0x11318f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x123896)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee3646b897)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12620c09803)) (.fork (leaf 0x1662ac51883) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a472869)) (.fork (leaf 0x18622c41803) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc4581300)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x116a2b)) (.fork (leaf 0xf61cc29833) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2d459893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe0dba372)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe17c2781f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfe1dc39837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc728e3)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1b43584d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x7a0d416825)) (.fork (leaf 0x1d22a453889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x122814)) (leaf 0x10d1bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee19c23827) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x79072)) (.fork (leaf 0x1822844e891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021fc3b83f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc0d7a2f2)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf61dc39863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c456831) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae2644b893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdedb624c)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1c61cc33863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x2023e470881)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3a473867)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb7d68236)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1722d41c835)) (.fork (leaf 0x15a2ac5288d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x16228448889) (leaf 0x141852))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x124898)) (leaf 0x3883906a0cc19031442044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1d21a433829) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19226444809) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc7d8830e)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1722844c889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe3dc037e)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d636c658c3)) (.fork (leaf 0xc21742a84d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744681d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21d439835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac668cb)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61ec3786b) (leaf 0x130830))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xba1540e815)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d638c5586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xcad8e240)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ce1a433827) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7)) (.fork (leaf 0x14227c4e899) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1de39c63867)) (.fork (leaf 0x102a03) (leaf 0x125643274))) (.fork (.fork (leaf 0x109147) (leaf 0xbbd702de)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3746d89d)) (.fork (leaf 0x108a0f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xa213c2684b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023c4778b1)) (.fork (leaf 0x13a2644a893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x12589a)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b635469893)) (.fork (leaf 0x1021842f85d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x10ea1b)) (.fork (leaf 0x1be2844f88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x106a0b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb2d5e2ba)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x106605262))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x10d18f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd2d9e33a)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be3646b897)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16629451883) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23a472869)) (.fork (leaf 0x12622c41803) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc357f2fc)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61cc31853) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144681286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe05b9370)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 9 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1742681d) (leaf 0x129822))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc39837) (leaf 0x13783e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1d239c728e3)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23646b899)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1422741081d)) (.fork (leaf 0x1622a453889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x10f18d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xced96242)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x72064)) (.fork (leaf 0x1c22844e899) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021fc3d83f) (leaf 0x128649276))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbfd782ee)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xea1cc31853) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023e440879)) (.fork (leaf 0x1622b454831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2744a815) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xdd5b324a)) (leaf 0x10d1c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e635c69893)) (.fork (leaf 0xe619c31843) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x107145) (leaf 0xb6d66234)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b4558a5) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14224446889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd65a5348)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d21e434867) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3b47586b)) (.fork (leaf 0x19224444809) (leaf 0x13065927a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc758723e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ce394718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x1722644a889) (leaf 0x146685508))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe35bf24e)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19e32c6384f)) (.fork (leaf 0xba1542681d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13a2544681d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ea1d439835) (leaf 0x11862926c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ba36c6a8d3)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c23646b899)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x121892)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba35462855)) (.fork (leaf 0xce18c23827) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x5702e)) (.fork (leaf 0x14227c4e821) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021f43d83d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbdd742e6)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf61dc3a873) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x20238440861)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xdc5b124a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e43b839) (leaf 0x11f637270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21bc2782f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x12223c46889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd4da2246)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae34c63897)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x18620c21803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239454869)) (.fork (leaf 0x18624c41803) (leaf 0x13d84a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11f80e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023846c8a1)) (.fork (leaf 0x1e61ec39833) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13225c4a889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12789e)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb0d5a2b2)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x10e1d9)) (.fork (leaf 0x1da1b43584d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d22a452889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd0d9a244)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b235c698c7)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12e82c))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x610a212422843084)) (.fork (leaf 0x14227448821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d239c728a9)) (.fork (leaf 0x2022043f879) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11e80c)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622b448831) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdf5b736c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1aa34c62855)) (.fork (leaf 0xe61ac31823) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023c460881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239c63867)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb8d6a236)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2b45582d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1121ef)) (.fork (leaf 0x16625449883) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd85a9248)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1d61b435863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x11e23445883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x120810)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1be35c678c7)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b22e44c889) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe45c1380)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 11 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d633c6588b)) (.fork (leaf 0x109159) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d439855) (leaf 0x1368bc))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ba36c668cb)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61bc35863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2b452825) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1962ac45883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xca58d240)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1a433827) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de39c638a7)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x124e42274))) (.fork (.fork (leaf 0x105147) (leaf 0xba56d236)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x2023c4778e9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13e675282))) (.fork (.fork (leaf 0x10c153) (leaf 0xd9dac248)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x10aa13) (leaf 0x12a824))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2844f88f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x104177) (leaf 0x138840))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb255d2b8)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1da1b42682d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22e454889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x140850))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd259d338)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14e29451883) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2022043c861) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc357f23c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61dc39853) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x10e1b1) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe05b924c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b235c64859)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15229c52889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xce595242)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee1bc33827) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x6b056)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbf57723a)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xdcdb2362)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 12 6 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e635c698c3)) (.fork (leaf 0xd619c31823) (leaf 0x12b826))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1be27c4781f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1a224447889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd5da4346)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21a433849) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x15222414809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1de3b4758cb)) (.fork (leaf 0x15224444809) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc6d8623e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61cc29833) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762d459833) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe2dbe37a)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3346288d)) (.fork (leaf 0xfa1742a84d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d639c71863)) (.fork (leaf 0xea1cc2a835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1b235c6a8d3)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1d61ec35863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15a2744888d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x121812)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x5602c)) (.fork (leaf 0x1c22844f89d) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021f43d86d) (leaf 0x126645274))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbd5732e4)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1aa2744a893) (leaf 0x142854))) (.fork (.fork (leaf 0xb215429815) (leaf 0xdbdb035e)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021842c821) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be27c4b88f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021e43b859) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb4561234)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21bc3384f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1762b45588b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da3945686d)) (.fork (leaf 0x11518f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd45a1246)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be35c698c7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x14620c11803)) (.fork (leaf 0x1c62cc51883) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239464869)) (.fork (leaf 0x14624c41803) (leaf 0x12de54278))) (.fork (.fork (leaf 0xda13425845) (leaf 0xc4d82302)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61ec39853) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x145683286))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12781e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1be17c2781f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xee1cc33837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de3ac738e3)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xda1ac2682d) (leaf 0x131832))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x15a29416825)) (.fork (leaf 0x1622a452889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x122894)) (leaf 0x1101bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce1dc33847) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239c728c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc157b2f4)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf61dc39853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e22c456891) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e27c4c897) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xdf5b724c)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e636c69893)) (.fork (leaf 0xe61ac31843) (leaf 0xf15db256))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x2023c470881)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239c638a7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb8569236)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde19c2782f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1722dc1c837)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x10d1ef)) (.fork (leaf 0x1a228448889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd7da8248)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d61bc3686b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xda1341680d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1922a444809) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc8589310)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x114e22442))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762dc59893) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b22844c889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe45c124e)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 11 3 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d636c6588b)) (.fork (leaf 0xc21742a81d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1d439855) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1be36c678cb)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d632c5586b)) (.fork (leaf 0x15a2444688b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xcb58f240)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235462895)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x87)) (.fork (leaf 0x14227c4e891) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ce31c53867)) (.fork (leaf 0x104a07) (leaf 0x125643484))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbc5712e0)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021c43786d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2023c4748b1)) (.fork (leaf 0x16a2644a893) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb215429845) (leaf 0xdb5af24a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b635469853)) (.fork (leaf 0x1021842f859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f81f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10a177) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb355f2bc)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x10716d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762b4558a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x11018f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x123816)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c63897)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x11620c05803)) (.fork (leaf 0x15629c51883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14622c41803) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc3d802fe)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11161b434))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe0dba24c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xc217c2781f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfe1dc39867) (leaf 0x1378be))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac728e3)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f23646b859)) (.fork (leaf 0xe21b43584d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1722a453889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2444788b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xcf597242)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x73066)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc05792f0)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61d439863) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c456891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2644b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x12681c)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 8 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 13 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e635c69853)) (.fork (leaf 0xe619c31823) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x2023f470881)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3a473867)) (.fork (leaf 0xfa1ec3983b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x11b806)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf61cc1d833)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16224446889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x124818)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1d21a433849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3ac658ab)) (.fork (leaf 0x15226444809) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc758730c)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x114621440))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e62d459893) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x10f1f5)) (.fork (leaf 0x1b22644a889) (leaf 0x144858))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe35bf37c)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21d42a835) (leaf 0x118629450))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23646b859)) (.fork (leaf 0x1d61ac3182b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2744680d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xcd593242)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ce19c31847) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x5b036)) (.fork (leaf 0x1822844f891) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11d80a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xee1d439863) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2744c895) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xba15429815) (leaf 0xdc5b1360)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635c69893)) (.fork (leaf 0xe61ac33863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e434839) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb5563234)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde1ac3384f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62b45588b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14224447889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd55a3246)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be35c63897)) (.fork (leaf 0xe21a433849) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12222408809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x18628c41803) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x11f88e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61cc31853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762d459893) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422644b889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe25bd24e)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae35469893)) (.fork (leaf 0x10615f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023e47a8e9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb155b2b4)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1101d9)) (.fork (leaf 0xe21b42682d) (leaf 0x105603262))) (.fork (.fork (leaf 0x104139) (leaf 0xde19c17827)) (.fork (leaf 0x1722c454889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd159b244)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1ce19c23827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844e821) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239c72869)) (.fork (leaf 0x2022043f861) (leaf 0x13c848))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11e88c)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xee1cc31853) (leaf 0x110619430))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e22c456831) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdfdb824c)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ea35469855)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x20238460881)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13a844))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xb956b236)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x20230440841)) (.fork (leaf 0x15a2ac4682d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x114a27)) (.fork (leaf 0x16625c49883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd8daa248)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61ec3686b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15623c45883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x120890)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1d639471863)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de39c678c7)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x128820)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x9be1378a4e85ff05840f781e885f729340f9804d0391080652c82070402274217ccba701462ea20f2cbff1802197432b80dc83c329340f0806903c90bce52c89e30dd6275a178c3bb076a036a13cc279149d0bbe16f8a5485db13ec52c41ff8372036c02781fe85cb2964502890513a10b8e47d88fd01b10b7e4f2850d14b10b6632380dc8423083c10880d685af2a2412642d184fe053c12742cf84220202162c43d0876035a052c39b073e29fa04bc005014a025c1ad42b983720df2159c05707350abe13f8276855b0a0406d42a78cb2196c53242a592ba25644ab895b01ba194c32a8a64854739bc4af8e708543262447f8a5483970bf40c481ca853f197c3308a64846f293411b84b504520e540f0807b053b01a406d42019076080214dc7f101b10a2646d8a5284db20b452942639132224c06e4261953a079a12fc96112c6299212ec87714a50966484890701b1095e6458ca084ab335c1428cd884a7105c5314251949a07ac54f81c88487253457f895084830bf408d40f79d4603dc752423f9b8e377211ece3301d238d211acec50469045617e811484772b2c27e42398e6a293a11bc4b50731088e1118ece846b088c766423392b2255c5324231929e295a114ca4d096a0722111cec901f23b2a110c7050e060362103c7010dfe0362101ca57120a25245028a5283d707ac52641498292295a100c83901b107fe1ce8ac3073107ee37e8a588147028c52785eb14a507e617e82ca83b713e452c41d986c20d7406b41cd949a05ac258814283970b2c55b82c48393079452641c7940a29620e2c51b09e9070e08f812101b507065278279154209d20dfc3bf077a035a0dcc3a1074e036a0daceeb1df505160a28d3c8367051469d41b1828a34e20d7c1451a6d04360868c4c835b043462541ab821a31220d4c10d188d069e0868c44826704cc61f41a3826630f20c9c1331875060e0998c38830304cc61b4135826a30820bfc135183d05f609a8c1c82f704d460d4179826a30620bbc00b182104f609e8bc082eb04f45df4173827a2ef20b8c13d177502de05b8ba0826f04dc5c8416f826e2e3a09cc1391705047609c8b80821f2dcc087811d16c905b60878b6082c7290c3dc415b8f9e25220acca0513a1055e41b8a5282ab20b446a88a482a735446a981498fa2294a0a2cd31000234ca0a1c1e11499050602d8a4c827f244448980d882772e645cd80998132294209acc1501c6305a099cc33186a048e526816d02de293c3468a568233313c62881a31499043662080e71885042e6008bff152a2f5a005cbc50016049409e8bfb02162ec45e08bd1001604f405b8bfb02162ff45f18be517ae2f345df813f175d042e5f68ba7151a2ea2005c141028604f45e18125176a04ec5d28137172e04d40868119024604cc085800b1df23bdc593400b80162cd2085c10b168504ce0998b4c8247048c5ad411982322daa086c10d16f504d609a8b8882872f145ea4141827a049405b8be717d22f5c5e28bd117822ecc09fcba117322a1c5cd410f821e2d3c06f8b50821f043c5a9413d976e03945dc4125816e04ec5d140b7827a04fc092811d021e2dd45bb8b6f16c62d945af8b53016e2d4209fc139170904f609b8b92827704ec09c8135170d04ee09b8b9482732df40018b7e826f2e2c0708b8c826b04340928b78821b04640868b688233048c08c8b58824704cc0918b4a826704cc09a8ef71dea2c9209ac00b166504ce0858b40824b043408e8b66821b04640868b568233048c08c8b488247048c0928ef51de62c8a092c00b1661048e0858b3e823b04340878b54821b04640868b468233046408e8ef31de22c8208ec00b165d04660858b3c821f04345a2810f02323bbc7768b1c8233002c595410f82162ce2086c10d021e3bc47778b1e821f002c596410d9676042e5228b3680172904594400980122b64005410980122b5c00540f980122b5400540f780122b4c00540e980122b34005400780122afc0054005800a29d400340e7800a29cc00340e5800a29c40034003800a29bc0034001800229b400140e3800229ac00140e1800229a400140df8002299c00140dd948e290c53040db948a290452f40d99486291c52e40d79482291452d40d5801628f400440cf9462002a066c7e3000d030e351800681831a6400340bf8d2e001a05ec667000502ee2da8006817315fc00140b78afa000a05ac0070af60012059c0070ae60012058c0030ade0002057c0030ada0002056c0030ad60002055c0030ad20002054c0030ace0002053c0030aca0002052c5310011025e2978008811310a4004408386b2001203fc355000901f61a8800480f70d240024079868e001203bc323000101d618f800080e30c6c000406f82fe0012036c17b000901ae0bc800480d305cc002406782e20012032c1450001018e0a1800080c304fc000405f8186001202cc0bf0009012e05e8004809302ec002404781720012022c0b70009010e05a8004807f02cc002403181620012017c07b000100ae03c8000805301c4002402780d20012012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x37446f3442d9b5236fa215cd7f1b25060e6bf8d9882df05bc0c143e599ba33c2189ccdd19ed0c4608c8cc6861b32c466343099962333202ac055194100b60168c7c85f3318c63e42d7805a31da167cc6318ed069e0c0831319e506060ac831119bd056608c830d1991046608c82f91965046602a82d71945015602a81a719190156016818118f100b60bc811918c9003e007800d01be01540ec802c82af0efc52c815702b2294a0daca250f79043e08783e48277043c5f8813b059e301a0bcc10f02f206d45f940f781ee0c221eec3dd06110f8607b83e088530f741f044279cd639fa212ce6d1cf9108e7358e7c8843392472d441f9c92396220ece17035d10566fa8e08882737cc70444119bea381a204cdf31c0d101e6e38dde8807367c6da44019b4236d21ffcda11b6d0fe60a98d8a86430c846c5414599fa05121f8ccff02890c5e67f831687db335467443eb99aa33aa1f4cca91979002e0058c9887cf002c64b43e597e205e2087c3e5021e2f2a1f2cbc717b904f6769813c835b3b4409e41a39da63b5a0bfced11dad04de09b8c8082db04dc63f400b826e002c641413982da319a09bc3e502fe06b40d18139026e30ba1f2c16d18d50f8e0b68c68827b3b5409e42239d8e088a184ceb706110f8675a830886873acc1a143df9d620d0a07bce8d01ed0f7674580f683673a240d9430f9d0e06ca0d8ce83036106be71281ae8357388c0d5423d9c4208f41878e2c847b08f471c41539a9a054a190cd4f02a506a66a581a8832735240c941839a8a060a0a2cd1102890c5e689814482f7343c0bd43159a1a05ea0b8cd0b02e105be683816e8627336c188ccc5061b32bc17ccc9f05af32240d3cc75030304646304179980a04ea08cc2cf0232069c0c08c27180605e208cc11918a50b3e5f781b5978e2f6208ecb5f023905d65ae811c827b06d409e81751dc104f609e8ee8836b06d416781751dbd0b3e09e8ee681ef03dc750830d1d2d03de07b8eaa836706cc74f830d1d2906ce07b8ea8836306c474e830d1d2506c607b8ea6835f06bc1878e30835f08f471e41ab83560c3c71741ab847a38ea0a9c1ab035e054c6ae41af862635aa0d5c3111af106a60d481ab02a6356a0d5c3131ad106a61888d768327064c0d481531ab106a61898d6683270c446ba41838306064c0a98d5683270c4c6b24183862235ca0a2c14503060c846904183862a34ba0bdc1b302f60c8468f417b862a34b20b8c1b102e20c8468e4171862a34aa0b7c1af02de0c8468d416f862a34a20b6c16d035604e4615819282db046462b413b827606a40c1817b185104ee08c8c54823b05c417c813b02de04740b68316855f294470d840f1c390a9e07080a1059d020607080c701420202152c27f029e0b5c16841d3949e057c15741d192ae256415382a48013002451a40e59496074454c81d2818b039406243db89ea29621ecc4ff14b10f5e2308a5687ab1ccc52743d18e5e293a1e6c731149d0f263968a4e878f001c3d243c587c629421e1c0010f510f064a58a568777254c52b43b9929a295a1dbc0f914450ed64a48a568767254452b41098212153a193c001064d051e071814687630f8452843af87ca29421d5c3e714a10ea61f58a5081d303a4216439387d229421c8c0e101010e1e06f802c83cf079c526435b800a0d6a1b9c46314ad0616073818483c7078c52641d783ae292a1b8c1d1149501ce001807283ab0754525436d81c619b2139c273149d09d613a8a4e84e309c4527427784ee293a1b5c92b14a90da60848a2a86cf21cc529436393ae29621acc00914690d5e4e88a5886ab276452c435393aa29621a8c9d314b10d3e27b8a58869b03842e1417d8012156a0b9c46f08e6298a09cc17d02e630240858bff1802302c3268bed17e22f6c5e2813882e705cc1a68173178a04e45ee8bc702e20be409d816f023a0c5c0b68b5d14f22d7a1a6cbd717b62f1409c42639bee098c6fc41cf839e292a1a5ca4d033a05940a14349914a2c0c4554347949a057c0f781ea868b26445828988862f0c5c5b8430986123afa1a1c3091d7905ce0b98bf6827704ec5ce42f985f22eaa1a0ce991d360d0425e8a5686833a644da8e9a866b368c1d48da48667335c3a08cd8864b335c3a18cd885130c0c144863502250c8e00280da8643345c1818d14863f33946738cd719b2332c55d8cc2863b1cac52741e983d2293218dc303149a12ec02d81428633059c52641c5838a2962116c4b5031a12520bbc22f045a035a0a8c197058504d61fb8a5082671ac435980d8824b037c2c2410d82a2292a05bcda307663692005c319063604340998137186204d40058bc5016e2f340bb810b17bd002e0bb810b024a2f8c5fc800b18250c6e08c8c5a863331b462f417f8232316209bc17f063205cc5fc8137024a2f9218ccc0f02e62fd45f68c0d18022a5c5ff4173826e2f845e28139821e2f2209bc10f016e2f3a087c17306320c6c09b8139062e043a18dc13b173d0c6617c8bac862f29345b7805d16d90c5669180071a490c4e6af80051ac10c466b688091add0c3e71482891c4d0c365258e8f09463a42184ca551d760b7c75c41759db6042476e413d9dc600247724125816e2f4c09e82f9024a2ec205bc175061204ec05b430985f22eba0a9cd531aa2054c19f8a56860f0a04125809314a1) (ReplayFast.packedGroup 6 0x6a46c341ab9c2a06aa296c4c31499147e5298a190a3e293a175c2eb149508de296823688d31f0c23444ff94b2086c27f415b82b6295a282c51b0a090e961d28a5888db061c236445186ca114219fc435067d167e417847e82c70cc40b142f983260be22cdc0e301ad1666403880501b1165650283548ac70bf42b1459394120d4a219c4310866035a2c8ce1303550e1e02b83868b1f1284084457b8fea298c24f857a827f2964403813f06ad163633c836c8b17241452c458988b6295a20fc0d101a6035a157c2af083d161e2028a6287fb0ff4528405d80ba293208dc14d037d045e08b8a7f0235161601880430495160e3fd88010af113ee6ff823d89f6383c11e44758042006452782ad013e11d22c0c9651ce1045602d81148aff11d4527457d8096017c1254047808e0164125457b90120e8c1c145798df61be406c43fd9bee0ff46fc457798022ffc09345758ada229446c8a528ae71ffc452446988d21eac1e145719b462b246d2456f914a15b64188a528ad7298c25681f5039115a640281328acf148414dc7f7053515961518e631c9a39422b1c05b0225158602d8a4c8a8b29340d085448abf1ac4484898883af292c0eb8a7b03a915762a780d9100a22922adcbc502162fb427980cb17ae05e20adc9b302b515662e486e90999155e0c8819501ad155603f80da8aa7091c024824c8aa3293c66083331996338224ac4f909290bfe17f8a4c855b09fc156454f905620bc06c454d900a20ac45344cd905e17941a6431986320c6a1beccd719b20c943a48a64867f0ef4196835d09990c7e673831f1982332a10bc82d11b20d2209dc13b042e0372190ccd7064233620a4c33f0291082e1bf8ac106f90826104820b14c5031e06380c901ad152e22388aa8a93380c73c8e131cce06ac2a3c4f91ca9151625a81428a872b041d5453b8f0e1e3c23c453582222a3c08945339412276a298c1d5004e0a72297c78d063907fe20d81fe8a3b293428e852d949a014425a8399005208a2295c6fd140e276a294c03d039d0ae61af82b88a4f1f341e1452593c6276a139ca4f04ee2a2c13941e7949a079c53e81e88a47053417382468a43230c453451d80b608da23bc40d08ed113e452844f100a0882287c305028514364798a0513b5142619680d68a0b29642558a53105a0d4a27fca0706ad0b6632282d889231fb420ec8c3115101b6123806d0495057619783828297052c0ae814687c7142c1e24175949a05840f781e6827305d46398a4d1496317c25f813918f6323a1a0c34109210f761a083dc855f0abc20e41b1868206c211ec2af0479064e0ba83e282df125c0b74181892e064a08ec175023a060467b41a9892e06a21fcc49707f113f60ba8138805b04740ba802c826f05d409b431182ea0474188415982ea04740ac42d7823a05d416b41a782ea04740d344d7823a05d40c08cf080ab05d408e805482f305d408e8178821705d408e810a823305d408e811919990fa600583e888530d0421440f7868203da1f0c34107c106ce1a081b2861f0d04187442189ae108220fc4d7083d06ae15781aa835f0abc70c81ae89f7135c72244f989ae391a0b4c169028d009e0e7802703a9067e0cd819f01ad12ae2558a5289ef095467244d5932e267453243218ea61d3c06e431799ae0a6466c4039874e00e41c0417b892e0abc26b8341149e330c12a830d19c20c4c67d817b062e06a41908d870806366c11f8db10812371420e8dd9083e37bc2118e030852384c11181ab09aa391c11a8e5507be399c73c830e89eb296437e8a0906ad13ce600864d17fd13c617a82c889df04740ba8c7300a90e9647c835487470e8c1d28a6283ff0a0413f81ff09d306e419c839e859705ac0f442278dd61bc4527822705ea0b2a271c3351b61138625f8a4a895f0cd46d643e784460f7c11a84d482db267c4c9400b82ea0f9c0b68c7109b612bc005416d82da002a26dc4bf18b9135e71f84391c8105d6611810d1849047652581750082047226aced9027912be09c813687af12bc1eb448f8196123a269c8f913b513463e78954899b0cec193440f881e2942265c035070d0eb61d680da8993146c28044c7814609ba1b3c5e706cd08166428205190d04ee66b874519b1043e63982ce8217043c085813a898b360c6cb44bf990a07dc64344bd9ca2398a25bc17f035912ce6568cb4842f335c3a38cd8817f0f3405f831c842b085410b80d68957281428f8a56894b1ce425244a98146129e17e8110894b1cfc532449d9bb212666f78e02892f34fc1988d40867b0cf419344959caa124e7338e78826b04d406d449188520c3c11183df02fe08d40d6448f85b6072a245c73d01b9122665a8cca858f17241a642c185822a941634487818603041ea448594b20864240c50b069d11fe2f1834c86630cc45284479916e23141194477893600f41bd447584e62a7413a4473936e0d62121c24314ad11c617a82cc88df035c108846a8873245452c84391216295a236c14d02ce051a235c14d030e051a234c8f511ee0362233c23915da0f32232c95b12ba0372231ca4b03e600ec0724261949a09840e442df8a160b7c1a84461865a0c9a22ec165028d116e21b843501ad11560f781f301b50b7e16f8a5488a300cc0d28386889f201c452444d829a091a223c40f14a111066e88dec887f))) (q (q (ReplayFast.packedGroup 6 0xce48486ed006502be05580af08d1054e1f88152828b05140a943f987e20fe2111c14507f1068e11181a282ff088c0bf44078c4a101a310c6251bb5186e3128dd8826f04dc314431599f60c5230acc910c4d05a610781688947128c31045cf91aa106c02d8398819323dc30d400f8192003a283c50714ad11ee2dc847a8b3b0174523859c86ff0dfc2a843e58b9e15420cac1950c2900de01b8121824207cc026807282df0f940b745e78c5e035a297ca4f0bce14ba343ca5712ba1a1c2834327866e0c9a153c08d054d0dde52b868b06ed021604d808488e3062423844d789ae05ba31bc7730ece08ca307c2af1c0618da093c1270c1d1a463ff898886eb09bc021827681cb0dd407246498c92292a347cce106250dfe1bf85ce82e337846f5411d823a05c2346c2a50a1616ca341c1b901b60cdc1ce457391aa15ca164c2d304320b22340c4091bde0abc70185910683397452b8a551c960a8c1a0467d84ae0c221f2c31104aa0f9225bc5471ca2399c7318e791cea0c3c0d884b68cf716e423d867791e2295233ac9fd09a91276312849d0b2104e609c86268b5f16bc313462b9b5e18aa1bfc37f19c119c6600812d17fd185606986148cdf0bf4166463583e601ca1c4c12f0c690dfe1998cc286430e24249428b806a0dfa143ccd719b20c841458287064519b63ff865a835306a4733461b8dce186a30bcd7b1b1e0cd421640bb8176185a32acc5f1496293463984bf0ca919ae6cb86568cd3085416646678aa20954670466599f20c522aac0290aa9198e64786268cb7263458b89888cb30e840ae4169829a05a232bcdad0c55193e670864e8cab0b3c12b4653843a087c06b465187420d6a327cd9719ea05c46c1464b955e09c2124c2491532092a324c14d0c09191e12b8cb68c8b095c1864343836208d61a182348c8336146cb463f9b5a18ac6ea44af895e18aa302ca4b05a606240eb413b852a001409d4551996e33042a88ccb0c0918f667a81708c77036c0dc835a8c73095c65b8cca810b02141c846378b22108c2a38e671cf20c3c1f346358262298a0b6c8f102d9124e1c18a7b0701069e0d3816e8683108c2a38493068118ce07c85b48c371a2c2c6445180a6032422840338ce21a1c1b6400f8066003a216c42b085917c60718598817702ec30d43778be2295a072c37701c906ce0d983e6896f03dc1a184b68c5f08740a344af9b1e36146cb84ae8be708cc1dd429599ae0a5466c4147829a051a2f8ca1302b517b648b83ba84871a24121425994ae096406c44b7844608d425b43df87be08d20bdc5f10be605ea277c5ed178a13ba1a0c5f3068110b62f8842c823b2f142f6811c880f17c4203423f8be208fa016cbc500590c465e285ed062105665e285ed02b10b5e5e282d6834f2f142f681a689af2f142f684d680ab2f142f6805482172f1408542578bda095a08cc5ed178a04621f4c5ed07d1002e2f6800b195232fa111c5f3044508d62f982348c5717c46e146298bda329a313c5ed194918962f88dc48c4301040e743b5930e1d8212cc2590d160ed230eca57142623c430cc7cf07750f6652c83d9156a0d3a245c73b0915185601a800e8c1f027c08943e78be60f841f3460d84aa3302305ca4b029e075c037824c8c0f001c531460599c632b418645298b7214a452545ff812a29422fec8dd0ffe22a22fdc5ed178a0b5c12b84db00a90c4e18981708bf32b141bc45f781b606e419483808beb267c47c898a8ae315c46c745f394a617cc52b8ec1142a3b0a2f9cec10a3e3b0a2f8cdb90ada36ea18fccd1063d0a6652c890506c50a5614c829501b517be0c78a4c8bdb326c10d8c9c89ef293c6618ccf09ed17ae01d83a7041517a601d82b88bc7151c73345e18ff6200406c45df87ca05ba020c04114950f0e06c854f078505e65e281788b9f32dc66585ce89e716846cd428f83720a3c1d1417982f2042c2798bec86db1ac41b6450784622c041d9415185a608640a842f19b460bc46d242eb82e2338467a404b878a012c1d4417185d605c20b7c2eb02dd0c56175831487e30bac1f8414585d605120eac9b3132501a6034806703a9140e28185070b69042628381088a6720b429945dd84d2099c0a1447185a611c22edcd9d09c5175e02d84a68bab296441683568ba71dac3b045d191fa1632259cce5063e0ccc25945cf84aa33821d6ca57076a2c541e040b79b46369405b83ac8b9b026430b43d787ae295a2e5c2d30aa5171e141827d14c5045e04f81168b87201c2d3439f873e29fc1cd45c1877a29422dfc4bb00b60e522dec4d314a916ee345836c88f714b423d89908b5329642d483568b73128c52542eb9a060bac6804137826e31cc63d45b785de0eaa122c09505ce091c5578244890329640df84808b6b07d40f88a628b67036c15680930b63011c2be8585018916be62f82f91496323c64884bf18e20b3a238c20d08e116b6126855300de06e22d5c141028516a641b8a52849f2a2412745a7905a236445244f999ae0a5466c439394a20e4c54483a8840f2014403820685870b0c54982c887db27ac1db43eb87da0fac66b8cd9199e330c55d8cc0892f217443088a48843201c4c541ff84320b320d7c8d503fd06060d7842082e305c40c04137826e3252210c4f9084106a627c8e5682a706a424b81531b19168e0d48d888b43) (ReplayFast.packedGroup 6 0x19420f863b00ea0e5231dc077004a035a22cc1230d6a174a027c459072e013c31d472b91861c9c58888a88e4f1fd429047258ada15cc52947238ada06fc2f888a680d702642668a4e80cf01ac03381e88b5317042d44707949a07cc383459f8b92167a2e6c5cd048d1c7e52c89050b2917d6526822d1495132e403812487031fd42fa4365865e0e020a8c54102a106660cc836509950e0e223838283d329340f48a8103d51c7620c85d28e37241c4028992846308c452b471791f21c5a131c263000604d238cc51f141208ea367c0950d9d1c5e4f183628137021c04d83908cd30b4c33447158bde14b410f44e989d2036a33bc5b90cee2652325c64b04dd1c4e502859515ea0d5a368c1230a891b2e11e843f887e38021a7ca59069e0bb2125c2b50552092a2dec2ef0b791b160fb83c683ff0b4c0ff46af860a016c0f6464d8a360ab2165ca4d09620b2a30cc0410c3d147e28f8a57142a294a0e0c6d1038112ae09b84fd18bd0c861ae8320855b12ac52c419d8d5e293200ac015055904b6326812c82330674526405580aa0462292c0550a490fc605a861884af20b41f841a5834a293210fc2571499081610f82048d3f1b2c52645d393661b12061c0c1018508b61af822c87b7126c34f43d58f1a174a11dca5904760f6a1b1ca5906c62c4c1a84081877e020211cca4f04720f52316c3030c591ae620d86b8826b04d46fb45958b2a296200ec01d003207f2388c5b9070d1c3e17789e30bfe148a190c32d064211822ecc5c50bb1096e12d862e8e131c24528470d91e6165235ec6bd14b10d9e5298a1306cd19d607382628a0b14b44c844ab8956141458c83568bfb295c47887ff0bfa1f3c4d98479116e265413fc675077509c60868679049906ce73a8ead0365017e02f804504e1061613f81ef030904d66fc83fd0269070616985eb0b6503f607e81c080ff2944197815d00fe0e4a384c32d07891c1e02881c88de7293417e82fa8dd3126c10546e78426171c12646af84c207a402886ae870f0e1c4c646e3852e1b8655181e2820b14bc08181050246050a045c08b14b1164e52c85d5105a2c642c942d184361bf437882d1149d1b0e01e8a4a8b7f12ec02d86c30b7d1556025855507511b7e52c84f5905a022e2c98b1909e9020604580808dbb06e414682498126092236dca4f094a1b9423346d9905e15ca36bcdf1082a0abc2118429027a0f7c1878e791cce151c2c886d582e23812369c2ef0a160d8a368c20d05a60a92052c41b014a2a041ce43d985de278c1ec426d883609b445246cf8432142c03646cd911e225c5324525823218f21c2c32f07090a763788524805300a414e437f81260dfc12445e98936006400d85e88d03043434041e7949a115406d816103cd0126024837e890f057c24346cb83de057c0f446c98ba21662286c9e3105a1432363ca4d031a12d412b42e185c209320edc1db14b11b162968141072a1b0e5628396870f2c6c4c5419f81ae07640cf83868a8729442a183ae86ff294402f854306fd043e0c98a4d18e631ec08746c1996a13dc66884b2883b1fd420e46bf806201141d7437f80be01241d7411982f2064c63d8663196e04641bf811c87cf0c3c1f3457f8dde0d32156ca4f04220ab42bf44d79986135a2ecc5d90699081600681bf011a0e420fecc85190e293410281fc8c5b028c31681108d7b1bf41ab46bb94b220b4172465394b228142ea425783e60144130411d82f2064c63d8663059e095c2698cad02b20474306831283b7146c0ed408581ae194c06380848d7305244078394852f0c0c14b46b7847e102235ac14907710a0e52782130a2a0a0c13a429b8536229a146c3a1074e0a32357c15f01b515fe04e857e890f0634149c45503d9030e0618239090d0a36149828c84cb048c283408f855a023c06d412d824e04b212dc25b04ca09322c9ca590dfa164a0cec19d01ae015c0e641fd83fa036a356c05107311aae20d88aa8c1f360c2ed8d9d0c360ffc6f78407082a183a0d2c305039906760d2819c852f048c0a14293852e0a4c06d46a9949e0c14352446d843a11b2087c10f09b6198a2d8c16103d916062c08e6e811f023c2d846a782921f3c1cd46a5949e146c351c16b04dd08b624d822c821f0be40878614822f047c08b419d833a035a350cce106291a7e2dc8677132508c61dd8aed0461199e2d086668c3302cc33f8618825b04b406d469d826619b2233c467149d1a6e52b88f70d160eca14cca590dfa281c14c46998192166432d46979b62101a349c5df066611ca335c6931c050a2e1b0828a842b363c19a866a83470b4c10a82c2827b068c09e46958ed61d82337c1770cdd06ae6ff81aa8cdf032c337422b8b46366a040c22b010108e65738238853f300414f8bfe8d030b4c12342c9847e186c3404151832e054454982c88c331b94245870a835b295c502861882ff05fc0d646938c5237ba24ec5a10812366c1578db1093a0d021a7cacf069d1a160ca833f02ed125672584948cdf0b6c0c4866e8ce7042c16746679b3618a66d8861a887f378421f44f1831213c2313c8fd0df219cc342836c8ba71b942e9462583120b22295c8f30a550eb652b8a130f9e0eb2269ccad196a0c243334473995a05642ef860d09ad11a65088472851f2364455428d851e0a341d14191832205a21f8ca0909a5)) (q (ReplayFast.packedGroup 6 0xcc52b8c730956002c27e8c7b0cc632ec1f580270dca13dc52a875f070e267c6bd83f91366363c19a8403062a16846cd8db1080e14b415d82b1149e292c34f8707026a3a043788e0b057e3abc7258dcd0c36104415783410b22380c6f08dee80b3360c2fe403f91522c444534033804e1bc452c843d0876107a018ca4d03d2115401f805904f100a63fa899f070d009e705855b0ed610e452a82bf05760ac42d58103024e295c2868eaf004e106c58888d50e4e363c06580d301a235ec19a82c50d6a00a4091812d1b9900a64508b1114ae17442cc85c9058e176405d887110de09da013ca550b56040c0938a570a1a3abc34a80cf1c16156c0138439057e0aec15a82b1055210745288dcd1af600a452b8695087229542cf83d50c4601a42c6803302460b640f48005149629342cf85ab03ba00c422a40698aba16640928603115100a606980d1058a1a446c783350052107452b8691066a363c6bd8dcd14aa14347578e0b024604b2014c5d1149a04b402d8065083e06fc03880750592293402d8a570b5616e40348a4b005214b44b985d30e3a07244548417088e073a014ca4b0b72293402d85d1083a294452b85ab08720a8428388070b3225744ad854f0ab20b1c2ec850b01ba152c52780a30096197403f849300520c0c089828907160e0c455402980520672164c4211322153c29685d30e3a152c0f081c9082e073c525427788ca0ee2096ce8114ae064c09b800b14aa293408781e909a632ec1f58a4b0caa07cc0f78cb7026a0c7c1fc8403047e04b42ac8698825b392c66183e51bc20c5424e4127886e10d420f410394aa16ac2aa86b30d62153c3ae80cf14aa16ac2ad80270ed6392c15d82b505620a8c2868eaf02061acc358854f019e29542d5843905760ac446b80d301a2116c09686b30d62153c2b98a4d11b2016c20d87271496033c52a85ab004e0aec15a82b105520d1c09381b90b9e02942608075083e018c03281d708aa01e42498a51081e101420588a70b6a15a428a8559098e0b1a096ca4f0ab2284c2cc8133114e00043e688c5083e074403282c88207229408183b51d01040e0c98137021e32ec32a8cb7063e1acc358854f0ae61c9c6bd8a4d1496382c2ae88ab14a237342ac82c70b3e111c3048a4f1986028c5f68bd70d52016c72e834704ee2ffc2bb80f1020604b22aaca57086e10d420f44df91b2167c2ae42c989a60eea081c1b900ed033e52a85ab1c16156c0c981371c9630040818bed0196034c0688bd708b616241628dcd14ae39747578e81021e0a8c65d80cf149e330c27b82c9083a35ec26f86b10d66133c13b44df8206032c6e6855b032604dc0058bed18022f5c0878cbb07d6033c27b82c9083a35ec1fc843914aa16ac06980d1058a116c52b8691066a363c201823f1986293c1518e810b123abc72e8e0b1c96293463985fb07ca0c542d08d9b1b62186c36b8dd5042a360c525855b1802032c5eb810f149a31cc2fd83e5097e0dbc62f44cf8a9e15ca1b7c31104aa0c4a164c55b032604dc0818bed1802032c5eb810f1976033c27b8cc3149e29542d580d101a6116c52b82a3058a3a042c48eaf1cba37347058e4b162223543938d7b04ef363c19a8193026e002c0878cbb07d60fe4201823f1496317c32a8a4d18e612fc1f28311062a16846cd8db10c361b5c6ea82151b06095418940cf94aa16ac06880d308b6295c162843905760ac42ac80c90b32033c20d8b1111aa1ad409980010f9a149c20f806509a608c448b8992819f29342ac8a550b560344069845b14ae29441628439057e0aec15882a90b32157445486b31496108422388b7118a1a5434c86910b72265c06787870a5a050435a810914ca072420b84190c65032635880c8820723642cf810307aa1ac4022410391b229342cf8a550b56009c15d82b50562292c06980d102060404083802b058a295c13b812300ca107c00080750266174c36482a084ef293c1a382c5149a10e426981eb04de09e40f984cf09be0124021855f13120116359855c80871ffc2cc86830b3500c616480310086133c13b4031808a00c452886bf15820eaa164c26f04f2133c02441dd949a10e42ba84df0ad216642c6812303d209bc13b804308a9073e52881dd0736140c2aa4077865e124a013c48d0872202401385b9132614b403b82bb0562293420f806500b6050a013c02500ee20247258a55057e0aec15a82b10552156c0c9872b026e35ec2d7800b19760fac1648bed0196034420f8bd70b12195465b831f07f2294424684391012018c013872b03ae292c52681ef026a07d425f8c73039e0dbc03280e318be35ec7058e81004a2964757845b0212295c72e82a309a626244c986b30a9e373402d81430982183c509855902661f342f685268c1f293c66183e51bc20c542d0860f04aa0c4c1888c0117fe03b414183888b571c5c52c45898a1a162438b44d38a5a16aa164c193026e002c24688090b5e32ec1f58a4b0e5635ec74088d90b4e294432a88a514b232dc2b6882f10560c7c09983f907aa1a5426982a1149e1e243c883150a5a168428582c88bfb08546ea402b88b600ac35242c98d3e3abc6e68e0b1c9629541a785fd1bc2363c19a87071b36100c09a8db105911cb61d083a70b65134e26983e507aa330a348c9b30d211ad606882bb05620a8429681410286) (ReplayFast.packedGroup 6 0x14ac17788f305620ecc1dd8123029207a45268025014a16b4033872c82f720b452b852b05de22942a58809060e292c30581b909260cb406b806b1499057607382b5057e008c38c806114aa20b427a85bd0992170415d841f02d2292a0a3c8d906cd039e15a82bf0046034c5268a4b018701ac24040bf816605ec52540b38ab204cc34a406194a21b9437e8a590046295415f82bb056a0ac4154823b0a1612141de856d016602fc452841b0196107c030814b009e18bc52540618df61b9437e848514b215b437c85670e3202fc01f88c5114a235c20d84470a161d5c3af8a5711e2030c29685d309a605040a48a4d024601840e483b9048e16b40e8809907a6173c30c835f0e220de2061c65b0cee0d7c32c8a4b028e05342a98530817f1be437d8598816723542c1856e8087010c527802314aa0afc15d82b50552034c0688a510e3202fc3ad85930186293c2c9862714a20c640598a570d120f440d6815c8187107c0df81d9067e0cb452b833d02cd02fe15a8043149e0afc01182a905762954069862714a21c6407380bf0dfa1b9437d8a59047616642858481090a02cc392856f0836030c091862f1495030e1e4886f02ba013c3178a4a817f295402182b1056a0aec15f8023149e189c05f87190b260cfc05a841e817f293c0618a5714261a2447880bf035a0ee20b3c68902b9013e03084530aa6091c1e983cb0372110c027415d94ae257447883b8816b293402d815c816702d4059848b0e8a059c52541ad8bca21bc4368599114905ee52c848102cf142c0a6824c82bb29340b381138976050a074c5f90225010e021802314aa0afc15a80e90086008c15f82b5012503a652b895d11e21f3c4d981ad0776147c11d8a5081271ffc2b9815510620712021c04305760ac452684bb02d6050c02d407594b2146c11d40718a22163a021c19d14aa295c5268043004a25740738a4b14ae281452a88f1105a0a74526802305760ad415882a900d6107c034880700ca07cc17d81e90a5a0992034c82d007e2944207832d09261cb4177850b0b290096011802506ba292c068841f02ca11ba021ca4d00460aec15a804306ba292c20f814d08b9010e02180691b1e008c15f82b50196034c528823b1bc212ac0058bd702f2043c65d83eb1c16293475783351af63a040738e4b1b9a292c32a85eb196e04d418f83f9080608fc20482af068216447018def0c3636c46cd85a1062a0f94661848104d611aa035c16508d5010e01182bf05760ad415882a901a6294452a8a5711e229342dc8a5912ba010c33f836b07b206fc22e816503d206dc525404384762964240850b0086292a034c023057e17d2032c001140a08842d48a510da616cc031c32b064d010e0a6825a804f37dc1f98df880472934013843914aa0aec15a82b10552008c52c84f5105a293c2b98065149e29640b584bb0d5e010c22482ad00c616fa021ca4f02d611d413780ff0b7e0ce4021406594ae02ec06786530e3e16643af82ef04da0c1c35a848d0a39018e20d844e808711545254041837212ec35684e8804729340328041095a13040118a51012606740dc8759090614b403880270a16034452580cb08720afc15d82b5055201a4207858f0926202431d838f071a264c0318649049a091c2518455012e026430f85b50712010a034ca4d00ca010435986b10a9e15cc25684c100462944049819d03721d7c03880270a16292c15a82a90a9a00fc45581331012029424980750816101420f8063048e1b9c035404387de03a2020ca5503ba295c1518e5d00ca120c740852d00e2009c528850b01a2024c6e68cad01962f5c0bc8193026e32e42d786c1196a317c5258023033a35ec70583e907d6293421c8e4b057e0aec15a847b131226443368463101220144038d8f026a036c19a81b9150200140ae828b088e01044048107051e20bc021404197da05ec0ce843900ca120c29689891012294423d80230126295433681b90416010415d8027149a118c06d815d088e2a040ee8a570a16032c15a82a90836233c46b80a50d06052420f806900c617320bdc54b0ada20b42a782ed1d5e1a1c28f81e51bc213bc184817b0af21a6c48c85ba83bb019425d8a4c80cb0344032845b01a5019652b81dd105620bc099807114a203440498a4b00460674526843901a60b1434881b900ca124c1cf844700ea00fc2f8841e80e329440498a4b149a01c419784550c92107a0eeca5101a2024c5258023033a293415d82b103720774526806483bb0774197870701b507762e781dc80cb18ec03282bb0562016c0a141dd8a96124a0e7c585008e158a049c0270a160ad415480930aa615f4031854301a606fa011ca4d003f008c00f8a4b029e1154302419d8fea1caa096c60503e6292a062c1330d210126528857d0126012406241278b72118a092c3a106c9044e2dc86c306f5040e52880950a161c2206ec99d0ee623144ef8368816f363c05b8402819f296438186528177296438286ba80d31d9c31b8068804f009c526403380ba14b40a1402b931214b40a14027805600cc01386ef0dda1d7c2cc854f0aba15cc20d86b480d3295c13f8990805700cc01386ef0dda1d7c21c80bb05620ad401386e50de2296406f802b149612fc37786ed0b3201a205dc599131101a66398c5f09fa31ec33180270dca330c2ad865507ca)))) (q (q (ReplayFast.packedGroup 6 0x8863608664804b29340c4802480eb01d452b40c58156029c0624215894a06b4234420b85de142c14c41ed804a2932030c061149507a63e683c283cf19d409a410985ba14dc250810883bb10dc23641cd87fe10042b88d9a838b05e416741b782d6013a0d8ca4d02d6143a0d7cc7b0cc506b63c784a4833b295c1dc8b1b078105fe462803e82d3333c672413b8ce204ea0b3c03f115620bc2cc415d8e4e2c4420e414b8fea00fa089c8090bd5008e4cf8022821f1bcc0f341058012294a07ec10d049e09c207bc7870ec103a66568255034d030e22a8648817f281c179409385de17fc1e2407588ca08c2037c8b7115501a6404835f0cb5010e0b38a56804b057c0f781e880471b0c2dc80e880130ad415f8023004a0024527804300ea2942032c05103e607b2030c03b03e60dc202cc16b00ba00cc0e6865a808729540048a4f149a00940b58023057e0aec15a82b1012620b425d805b0d5e0184326826f04e6027c07f806f03720e5c19c84551495009652680091986293c02180231c96295415f82bb0562295c72e82a314a2382c0ce855b1af6064c09b800b017e15cc012875f021e17d402d8a4b0caa32ec27b8e81068e0f941f583f904c60c54032850d1b9a32b412a830d06260162032c2b5057e008c0048a4d14a2292c06980c3149d009615a82bf004600245268a51149e009406980c3149500960048a4f033a0ad415d82bf0046293452880bf14aa295c4788a05053a009415480d301a2292c47882a500d6035c034880700ca17ac23d86f281cf1c4c52c40599bc2363c2d18d9b07fe138c11f861b1bde105415784231c0616442a38e671cf20c3c07b817f046a06c473a8e631ca208f46ff80591bd502fe41688310909019e6fb8df907e6181c366406180ce03440048a4f00460aec15a82b1149605a420f81d906760182033c009149e008c15f82b514a201d4416844e80c3106c5278395035e03f2004c00914a1013e0898a4c8013013c03082b5057e008c38c85d501a2034c00482bb05620cfc05a80d6809f002403380610046295415f82bb056a0aa406988f911f6296411d833f083e0c6405980bf090a1c94525856d0296142c28b85130c5e0534091804f048e08e420d8417079e0f4c14888a50b1e15ea004ca5514ae23c408288d51b1e235c467841b01ce382c0658bd717da156c0c981370016018415a82bf00461c640048a5514ae0a8c72e80671982010c72582bb056206746bd833502ba295c22c84d282bb0ecc1dd812302921f1c4308a4d18e6043c0f28de11bf2373402d8cbb0bf615141f58ccf0aa23a04259831507f216842018d9b047e36c4204861b055e37bc2118e030b22151c1a08e671d5e39e4299850d061e277465680f7061a05fc11a81b11cea398c728823d1bfe37ac6ea82151b060c4c19284f9062e13540dc815d132505ee2b086d082bb2024052410581a6002452b8067056a0afc011871900c2295415d82b1020a05ec0828009056a0afc011871905760ac40d6855b032604dc005810f19760fac0338cc1199e12cc07380cb17ae2fb45268c730086295c3e381e50bf6154418a815305620aec082852d0f9e016c0f082631b1e37343c787871c16018415f80231c9629540ce89ad1af60cd42d084031b3608fc6f08db10812186c1578def1c0616440ae8eaf06823a04242897d0add06b61dc812309a505ee26989ad1362048c1dc831d0f9a17944368133114a1d842cc876701c612040aec82d0a66037445589dd116e2992082c0d101a6018415a82bf00461c642ea800905760ecc1dd81230292293408281bf08d6292a082c485105a22944048a4b08c2179a073c009056a0afc01187190576018403380e70776052429781230baa034c0688a4b0c5e107c0df81d908c1039e29681048013018415a82bf0046032c5eb80d314ae019c0218e4b14aa0aec15882a9033a0574065819d1c162f5c52b806719820ad415f80230e3201840218e4b14aa0aec154882d01ba14342de85731b9a039c45588b700121e1c3c78232801320b445588a514aa018428682b5057e008c38c817b136200220bdc8b700ce0ad415f80230e32018452a84790c6e1d842b485e5099a0f3404c8743049505760ae87190baa382c52b8cc111aa06b446788d70c6e29344ab85590192166401f88c508f212940e88787078e08e40bd8a4a835b121424086d31b9a039c4628723099a0264123814d149505760ae8719090a1204369856f01c616642668099048e0534525417b824607dc0f4415d8ab203242ae8599015600fc29d80b281cf363c0bc8193026e002c0878cbb07d6333c2598d7b07f20cd4201823f195a32d46658c73149a295c4ad81e512ae0a8c72e88d9119e235c5f6837d09c217ec670830d18be182c2fa83150626069c1318e810b42360c25786170bb618846ea8441082237c436a8dff055e164411e8423096d019e15a82bf0046018452a82bb0552039c0ae8a57105a13d4295850d05de277c06980d10ae61c9c0bd841b119e235c0338233000e2934525860b00b601ac3968025083e06fc1cc85010642130425685150816161a033c2a9056a0aec52a802301ce057452b80610a1a0afc38c882d01a60344393817b083623cc158806708b2134a033c2a9056a0aec52a802301ce057452b80610a1a0afc38c882d01a60344393817b0ae6) (q (ReplayFast.packedGroup 6 0x2cc2cc80090156153448387cd105607a4525817f114a22dc0a3841b11ae167417e838b0b4a119c12e81b50e720334119816283d712fc6f08a531d02382c37785c90ab220bc23f869503122fb40f58c5f02720a7463982ad06260aa433983eb07f2191c20182f9047e13cc2048629055e37bc132420594ae23c402c81610b3231cc0058c5f09fa04e415683eb14a600fc45b817f054612fc3b582f51bc23a047058e5d00ba2fb43398647063e0fe4201823f040a02e40c7813303d615741e0840911ae0abc1328def0c5213cc33282f9071208cc1ac85d70e72197c3628266840b37847408e0b0d2a26243728189004a14b417c82fb026a0dba0b0c6ed0d621a520abc6f10a1a295202cc75b00b1022632b82dc80b3016452980618fea081202cc05914a616ac52a405982c201843c787870f1a0ecc0ab8a53060601742b986d90ffe2354415803f02fe04cc45b82bf057a14dc29e8059136606dc52a405994ae094452a81b7062e292c02c89af0246085453280f913fe16d41e880a307160224120416180c20ecc0ab8a530606017452a8a51149606240b083b302ae0184529855914aa292c0c4830300ba23c40648599007e05fc45b82b10056048c2ac80c90b3200fc45b817f142606243c7878706061a641c385370a7a14b44d684d50392129407c81f103ea0ed45318417045d058652b827f016a013c25d825102c2048c17d875d067e156415f828f0ba20adc29b853d006a166404d803f01b6103c19c832f04de16fc1d484170a050ac6478878f0f0e0c0c05c8133078208bc119406182ae294c181805d149e295403082b114ae05ac18bc1b7149614b40a142b180c229540ab8a53136606da132c18f05460bb40f58e5d06d506de2b986d910561a72030ca4f07660c0c02e806114ae0af40db41eb868e0bb44788df71bf20ff4131813507ee11544ae871504ca07aa030c3351b1e31cc005839f053a31ec18b82b107d635ec18983f90806292c25f8c5f0ce6191c17c84f30d2e01741818a4f05da397452a82a31c960ecc0ab8e811bc2294c705850d0312373475783470c5237bc20a82af08461d7415583e71cf2399c2a385911c0604d410f867b00c10dbe204836e84af278c12b423394ae284c11987cd07760c660ce812302810a3e2b6806f077a0efc0c485590012065401a872301c60c64462859914ae0e1c32d856f1426265c296841b035a18b414743c1883615721daca5711e200fc0bf88b708f2141c0ce89ad092e0fb453243b394960c0c5298189001207fa1bdc22b06f50b3e40481d902ca00aa15ccdf707f637e214bcd83059d08be18d845f0b7d055e2a081a10eba0ecc2178a57087a10ec23e84390606017425a81e1052e08a45288a5514a617440048a4b006a03840ab822f0b320b3401f81bb081e0ae404d43b3845a292a1b3c64706cd0e8e323867c83fb0fdc0fe439f97da18c2176c16b0976050a167c2cf05d90dae211836a872f0cd4333438f9366157a1b7c2af09e6108c314836e871b115c22f81428717028c2534389820a33b21c1ca4f060a1a8a1bdc3350c510dbe6f7836b8a920f9a1b3cccb04f30954175423d84f208f21b2c09507c501ce0f9805100e50d660828114858f360c1634341936228341ac41839b0a060a195c4bb06410a3e1e6828f07a10a0673789691ce10926140824885db18a417685711b2d09a60cb82d3059905e60bc861518e607120a1c1431499099e133826903d50c9e28f851b07750c9628a851907450c765eb831c864709541834321949a016c17e81e0863b071462e82d304690c5e33184db02150c56218833b07ad093e52682fd049d0c4e15684f6861b0714322430991aa294a183ccc10c890be65278cc304aa0bce66586a08217042c30a8c730ce509de14c864704ee3172110c3e90441051615482ad07d613dc0a2402d853a00b2176cdb30c350b766d9862085b336cc20341cd8b460732167c5a31b390b262d081cc858f16846ce42bb99c60c5215acce30c790ac62558cba801712ac0054137826e32e2156c13719750aa609b800a854f13bc18442a189de0c3214cc4ef196d05e60bc82f8832705e40c9410b82160be202cc059149909c60c4827081671b94059405580aa0dba00ac019002902fe16280be81fb19e407e420f8e1a29620a3c14714a50426205810880d7083c0354291827212ac150829105321952110c3eb044105163328144844308840a242a1997613da14ec10b03250a6608583d517d90a4665d8cb7063d05a65278cc304aa05a205fca59087210cc52b80bf14a90a2e0e180ea830f061c0b281ea82db26cc0b6415982b20a2a102c8c3007d004e009820483c7026c06d4141828214b452681e31546134a147ca4d0606048c371421d812a142c10e852285171a4c26b42898f0e1b6a142c5770ce20c8c0f2411781960bdc08b427f949a12ec0b5819f060a016c37042799b9a110421f40f78dca1d8c07b4277897e2932139c6570c5615c4215417d883212e40be4239847229420cfca4d00b612ec0d8403581ae00d40cf406f919e01ba138c2fd0cd109be1fa83ef0b6909ae06882a684b71d141428a4e849f293402d8544849714b4258865a82871b840a142479b1e0cd4201423b829217ca03dc52d136605041308395149a0e6403d845483ab1ffc0ea4239881a040a11ac18903f1) (ReplayFast.packedGroup 6 0x16fa127ca4d02d6093a140c28114ae09fc525428194b2294c5278a09105a29540ac8a5702ab293437f870102aa086c103826d0b7e0cec525803501a208520aac5e102a900b60168a4c806b29340c480b5083e00d2101ca13040509f625486da84e71a24509895d136623c42684265949a31cc1324267892a047c187818e84cb12fc186415994b205641ab426194b223e41ab4231863208c2088ca4d060a1774088418582be0612042c3050109056658c8352803b2fb400e815884bf373412d404d8312013212ec41f05fa0b020b6c7ef02d9096e22086ca848705c40b04185829e0612101ca5712ba090a085cbd7038a32b40bc8cb51996042a00dc1230405006600c801b0081095e527816b05ea146c1ba416386760d741cd413f840e04fa09dc27d05c1042e322813a800b32b45f6810b196a332c5eb816305d60ad400282950ce20a8210ac2d30469058e0858cb517ae332c17582b502c60852119c21b04260b92117ca63095a173a09dcbed17ae1a3c09d811c845b196410681c0845304dc0ab40cb98022ffc0f2865f0195089e19a842c83331a8419182ba8277066409d41598ce205620f3c6710332079a10ac1e50541081641685728197198412f400b94a6002c52c8a5511f2278c52582db03120d8c11380ca836739e47288e6302fa06ca026c1f305fa013205ac2fd0169039e52c882d120a039a0fcc121027907de24f837083df032c0fc41af835e05e20f5ce81061d07a672584bc8017002c2478a4a83c719440f0c3ef07ea298a005c00b14a9070e22a85b101b506be26d81ae831f044c09e4187899a1662016c10b09b600b20bace5102e905f62a3842482eb151c73441619be238120adcdef0825055e15483ea828f3ab421441219d5a0f7a08fceaf0851045e75783e082273abc1ef409981320d32060c0d10181040e2b58a4c81d71b1c089404983d20362023c585008e012206ac6eb04ad03361b28a50817b0bb4526401586562932006c00d002902463258a4e81030c5452b4073854e01660bc8298805b00b4331404591e2265c4d6899280730e841c2400b8016018452940238a2e0c2c0be400b80721acc52986b1001623642ae86ef0b3d002e00580391496063c5288a4f060a07b40118a4b081a00f440481250386045c0394023828e00e4525818f0016293c18281ed14a2294c0ad808102ae016c35886b3008a295c478840d007a153c452803f083614d4051809f0c2206e42bf81210266036c000832f01ae008c0b2814113250116527827e8073051c0058a4f00b2292c40482db14a200f4529815b081a00e408f8091001203aa01cc03d081a0494040827f14ae23c40ab805b060a11540c3804501ae008c01c85f71322057c0a0405980b2002c525827f149d016652b81471496196c1c3800b149e294c0ad8305028205940ab803f088e008c528804581021422005ca4b028e294c005818f0d621acc2a7805900161acc3588a4b031e294c2ac8045019a157420d805b097616fc0ba833903860d6202cca5711e229442068559008a01bc2b481330aba05fc01f81e90836235c02d860906620bf4004802304660e2c4c980d50206058429680bc8017292c372814714a6002c52586e5028e294c3b585590d2a062407b82db00b21e3c0f0859903c61742005ca5701921dac00585590d2a062407b82db0b321e3c0f041e382460c6a0f0c55902fe00fc30988b70c22132c171898b132e14a426a84a5021a27ac385414794a6056c0f08a57149615040a341e194a6021c52c8a4b14a211441af8477065a150433741618512293a022c8d90f1a0f542ac8161008906d65278cc106660bca0cccc010cba2ffa0c5c58105022992026c04d04a1044e10f852d08f626241a2811280e706e403980da82ef3734335416399b2096c66b415b94b21bc42d541578316003a0a3c42f045904e652b89b30c39040e3b187870e720f1a06fc375052503362a7857281830c840f140bf84e63752005ca5300c2002a05ec1f704c10276112809c8167330c1b38a4e80f323841a0405d94ae1f3c4d983bb0182056a005c00b14ae296437886bb14a5002e0058079149e017452988d50ab202cc05c8a5512fe0eb405e855c816701e452786e500b21a5204ec2f500120b32043c6f10a1901e65298009001615042388a4a80bb002c2a0810506be294402c805d02c2021c005805d00f1021e52786e50d2a292c05c85f5033210ec21e80bf037e05dc52980e10342157420d82fd01361472042c48701b501e60828541044a068417a82cd06be12d411481e10696292c116819903760b140df86e90372021c04e83908017295c0428a57001601e4529408594b21bc435d8a5280f326cc0db8a548067191c17c400b80b2058452b805d14a6033402c816114a60bd419a8d8f1af6295c02e8a511b9a055c5258eaf14aa392c0f58599040a15d452b8a531496295447882a31c9612fc0ab8eaf1b9a294402c816105ea378419a8d8f1d02382c6bd8e5d00ba166401f840f18e6317c09c800b09fa0ab41f5820511b2157405580df0172165c05989890522330c0c4852d00660fe40e4870702ca100c0f38287047e1024157842307ce39e473385470b22380c6f7862909e61a846658647038a2f5c135810306ca021416781ef037207cc26180db065201e415980d6819b293c3728a130ab2))) (q (q (ReplayFast.packedGroup 6 0x15fa021c12f0506040a01dc04711e2000452987ff018a0e3c267402d874e00ec31a400194aa000452540159c16052c6bd8dcd098a0dec31f8499031d000652684bf14a6017406a804711e20a8c5eb819318e606bc156815705fa039c2ac8a13066633b47258219042a382c0ae8d7b0446005405880ab000220ac40287cd0a4e02bc267855d02e6107c02182311b9a245c0f28d8f11b2397438d833508062fb40a082d7005a05943328cc109e618e4026401597ae064c63981af055a055c6768a53149a011c07382fd0c4a08640ae8d7b0446382c29e8e4b031212fc528810900ba035462f801f038a01cc33282c9002a14b44d986f31b1e014c09a833509e639746e6862903620abc08985911bc2126200aca53149a011c07382fd0c4a086410a815d1af62f5c0c98c73035e0ab40ab8ced044612fc02e855918be071403986650592007c06880d30a7a29442858e4b0312042406a88f10546284c199833500b6005472e804f0152038c1bb868704b206fc06b81d91b1e0a140a4832d067a13cc26c8059098a0bac292863917da33040808107073a0a340dc827b009603940ef839480b3382c0fc404f94a2011c52980e7149a005472e833502ba35ec5eb819318e606bc156815719da088c25f805d0ab2317c0e280730cca0b2400f8e0b1c96062406a88f10666166406c817f1326196c6e681270172378409a86b7055e044c2c884990c520a5c27982eb1b1e18e446a8273075a04e466082850e421ca4292807917da0744321404d8c9e045a00aca4d00b606540c4810905fa011c342833f016a00d400a804d071a013c128825d083e06fc04d80db088a07c40fa853d01fd00b60c9802d055a01cc26d805880bb294c0ae805c80cb060c0fc405d80ca011c52a88f11c96294c7058a4f1af6293417a8a5119da2f5c0c98a4b18be12fc0bc8313028a1994164816f1cba05c46c7857318e600946e681c501660a5c6f081eb055e044c2c884991bf2098c42f805c82e329340238a55149605bc72e8ced17ae064c62f8179028a35ec1898665059212fc03282a31c96382c19a84f303f213140598c73038905be0c4819f149d0196529882d008e039c52a850d0dee1bd42cc88a511b22fb46e682051c16293419a8d8f1af633b45eb819318be05e4189866509e618a40a28403149612fc2cc882d008e29541518e4b149e330c0328e5d18e6071405984c50c7e066c12182af0b2207a42f1842d037a05bc0f3817109f504f66f082af09321644089411f881610142a58325045d01960c48a4f044a0bd425d825700ca229402d841b050e070a089ca551c960a8c0be85e3023e080c089813c837b295472582a30379059e223816683f3045c6e641eb83761adc14b8df71bf20ff40fe80b2831f16446f5818109f6063a0a3c4fb030204860d48427028e04f409082030aca07aa05fc183017d07de52a8e4b0546178c0be8147040607e20f4c59104b6178c0dec4bd1cea109c0f581bc822f022431f819b0486045a0eecdcd0c7d03064f780c0837b07dc0ee813c833737840de4117855e164408b418f8352109c08f813d022607a40f541178bc605f408b8203031d01c620582e900e102d6526819b016906be0c981af149907ae73d81ea822f39e408b42039cf207aa0fbce810685047e740811e828f3a040a341dd9d020f720adc69702b506f616c815a837708fc0ad41b58d2e10220d8c6970821016602c831e80e7191c18f40218406295a006c0210019019e0168c7305ae09dc526867d09b601ca023c047050229440338a5714a608140118a4a809b0134526419193ba27ec4ed418b832a064406b406d85a6182c036808d0aad05ce0ee828880cf0a0429e853714a2295c033804709da014c5254067808e0814529404794960a04528804700ce295c011c685021229340118052806b0cfc01a40c1918a26741b44067808e29441408a570a160864392834e80cb05ac25d8064808f0a0452b8a51156e14dc29e8a4b008e014e19f8a4d009a00d417e81890976016c1df80d10136005406081c903720cbc19c826f03e20d6c2df841702e5011e52a8a4d008e0a043ff8725156e295c25d8a4b149a295c026828114a20bf40c48309092222a4207833f00b602d401a841f0392030411a832f074206f40dd8378808f292c526818905021ffc5288725156e295c52986d90ae620ac099824b008e06c40298066808f29440238a4d14a60a0429b853d05560bf4525818914ae1ffc36c8573105604cc12582ff02fe150434e89b7135e009c5eb819318be05e415684bf18e60714323831f02ae052c6bd83f9007e22dc6e6876b1c163a0472f8a4f198206d419983d501ee332c1648bed0316299411f89eb1bc210240fb8499052e1a3c1888c01050a18041f841f78b220604211826683b7065403384e5032206fa0a5c8c30295026606b80990899019e28581db04d6116a013ca4b004e0ae409a8067041200ec0fb41298252127c531424d851a1b740a7824c808f011c525410f877e09aa023ca5114ae0a0419f8035077e293402d84bb067e142c55b85370a7a0bf41698189006a011c0878251011a0cbc13783ae8513107c10a428194a6295414086df149e295c13f8a4a83c729644ee89fb06a9020e1b98083076103fe19781e281bf293c17b84bb00b605ac10a8383031203fc06f82878672) (ReplayFast.packedGroup 6 0x8a4529833500b637340158d8f1c1601846bd83f9080600ec33883a7005a17ac72584a118e607141d1819909e618a4001841901f603c407a80311bc22fb400982b90d6e126408e82af0b22131431f8deb09f605d40de80351cb9000e2dc8003000e011c52a88f100320e741cc81490a5a141403a83db0e361ac435985690b8a15e40c340418dbe294a01dca53003a01840158a4d00b6001c0238a1314a200041058a4b14aa23c416982fd031208640848105032a07fc00d853d0372036c1978493080a111c01f854d100e15e401d841b02ce038c345836d021a03f434081d7011a16d406b8337012d00ee0208683073a0e640a4852d04b2038441785e5013100ae5298033003b292c5288007008e000452a88f105a6294c5098a4d0076000452582d3149a12fc5298049066a2f5c0c98cad026e317c0bc86c119da199411082471b1e29440e58e0b029637846bd84f30096397463981c500861314044819b005616440c08dcd0c7e37ac0008cad17ae317c0bc8a4b097e071402184c5066a18fc2c8804714aa0a8c72585e303d206f421684fb003a04d201dca590d7620b410d8207074a00ec290826d0b4e00fc17781cf088e06e4249832d065e030c20f404b84320cfc0b9401b8432142c1bf811b003501260008a4b14a2011c52a88f10ffe294c526818903aa05b42dc81270092142c10c872506fe00fc06d844700fd01261028a5880870e8c021401d80b62f5c01680f30039010e13c8307056900ee04584ff046900ce52a8047136606da00dc2190b95001e0008a4f04aa2f5c0c98cad026e05a46618c5f02f21224350801b1b1e294c0308d7b09e6382c19a822902a6091c0038a4b008e2954151826504fe1a3c72e8dcd098a392c08b402589ca01ac0df401b8036294c0238a5511e21ffc062838f099d006e0038a5914a20004527821314962934182862503b6397412a8cad19862f5c62f8179091233b41758193026e05a43508a5302ba35ec163822902a607342858249003e0bc4705804714aa0a8c1328e4b0bbe0192003cde1149600cc6c78001149e09545eb8193195a04dc0b48cc318be05e424486a114a6011c01d800704ca1a3c115822902a6091c19a8a551b9a0dec0ad827f1cba23c406780bb0b320114639882d03c61aec06e8a4d097e382c0a5844f0b4e35ec46b8bed098a0a7c074863f0056185c2c8818104be0482003c00114aa00ec06e8a4d149600cc02d8047149e294c4168233140a0c1452888f10a16052c0378007149e292c01d8a53149a29441b0835d0045001e00d85150a3213740388031000e057c0a7814102760092003c001149e011c529823314a2142c12481b901b601dc52785190a2a146c5298a51149a011c52a88f10a96047c46b85cf014a001c296823a8037292c00d803a804b009419281490d4e0e7425682528063016c016812b025217aa011c18905a6027408784e700d6035a00dc001149e011c529882d046629442858249149a0c140e981b90296016c0c482d3032a0274011810f09d6139c03580d7065a018c19e849301b6111c01686ab006201ec00d403b9bc22934525803300b60cd45eb8193000232b409b81690452293c12a8cc318be05e424486a102a6091c6c7804714a620b41198a5114aa23c46768215003e0b4c06882eb02ba382c278822b1af61314044815b005616440c0803b0b2a0bbc39680431cba037c25d81630896062a021c1f7008d00ee068819505a6016c52783050a1613ac26e810909ce14f4396806b01ae076419680630382124c346849f080a00b42e380ed04e900ce1028a528057090c0ee4025949e084c012402997ae31cc0d7402583a606144af83268047043c0ca833f08b6062a000ca5500021dac060804714a6293401286e50ab203242cc804500b600fc45b80230d66137c2ae841b11ae00a4526802500021b9452982fd0ab2011c06480230d66157420d81330f9a137c47885990092016c5258189142609fc118891700121c6c2968110805300243ae827c8047294c0128559008e00040648599007e22dc526805b0dca23c45258189008a284c528876b0182039c17e86910cb603dc3b0802b021226c423c8a65035a048c4f583b7092e0ee401186850a7a014a012ca4b149e2934182803b1b1e2f5c63981af03260c4c19a82ad02ae2944725804711e200045298087097e09fc72e802918be071401981530806382c0a58d7b09e63734314875f004a06240758135036204f2014ca4f04fe397452684bf060a016c01d8d8f17ae31cc0d781930626330c19a82ad02ae294472580010ed6030402382a314a6021c073818900521ac43598c5f038a00cc0a984031c16052c6bd84f309be2fb402580a314a6000401486b10d66137c5f68bd718e606bc0c98313149a12fc62f81c5006600ec6c7814b1af613cc7058335055a055c0a984030312293c13f8e5d060a016c6618a511c96011c151808701ce00240848241094e106420b81f9098a01540218c008097012c2cc855d008a373420d88d7022e131405980550712042408a8c01053e11c4097813101f214f40814029949e29341828001031207b413f8e5d097e00ec6c78bd718e606bc0c98313066a0ab40ab8a511c96011c4788a53010e00a40758d7b026a0fe470584031bc2317c0e2803309e606d415781130b2205da025c5c9105e)) (q (ReplayFast.packedGroup 6 0x8401a819d0a0e1ae44be88a4800f0034000801514aa294c011802d000e14e429f82d3008e008401482ef14a201bc24d84b5049a173c2a588a5069201cc0078a4e8013003401880190012294c0aa8a588033293c1278000800b006c00c82eb0c1a0012009cbd7038a00641758015195a19142ef8013044e08f200dca4b00022954529804714a2006c527802f004623642a5802905de007201ac009038d0036004800c806700240064031801200ea007c009001d00a6004802880070024001402f80120192015c00900c5008e004802a80430024025401f8012011200dc00914aa294c46c802b008e071c1308059009e014c2ae4019803600645f68015195a007c004804714a6295401482ef14a200ac46c854b00ca000400e8cc0803f12245eb8c73035d006e00a8cad17ae31740bc8025074631cc0e2401980120054656804714aa012c0008a5317ae29346398067035e2ffc2bb84891986330436f8305004a08340d083a3063a19cc07780f118ba0d1c0d28285004201bc11b40099496294c00d800b149a08642a080090031006e005801b05a6292a00dca4d0a82068410c82c280330bf413440179b1e35ec1cb40119b9a37840dd400f900a003c034400b8016292a007c0ad014e01c2005c0170002002c007800d149a009a007c21b14aa002c1068a4f00320984005802b14a5002e0008a5100160004528806d012a0b9c008821d007a1034285800f00620102007c06d14a2000410e8017037e003c000401783122932006ca4b149a006c01a800d0436010c02681fb0b32293c4538447003e293401a800d008601342cc88a7088e015420d81fb149e086c528801714a5007e0238a53000201bc03a858b0b2a016c25a849b0bd2294432c82ef0492021200bc01b14aa0b9c152803d00c2016c182853500ea027c05081b9006e036c092827f03b2007c52b400d801a1aec529400d949a006c011807700760b9c01a8a57097605ac52a80490c9a0d4452882ef0bfe103400b800d0bde087c03d808f01b600bc196821100ae0bd40a1402f80762944206804906a217fc17783b105ea017a006c01b14a20bbc122814d081a17fc52b816b05ce00f417a80bd0122015c028802f14ae05ac0c6835f09360b2c01f8039001a1152017c05d00f20494019802f03b101ee5288a57065e0ce4041407994a2103404780db0422017c19683b0804700d40118a5480ef00d4527802314a900ee02386bb14a500d60158a52802f025401d8a588023004400b803480170b5400586ce80eb230c14d407380da08b200ec00b003901c600c8200806717fc0194069803201a2002c015000901be1af80008017002c00a406d80160052035c015195a2f5c0c9813680d304fc52c401980322962032c21714b1018e1028a5880c3169c52c405d8702296202cc5c314b101562278a5880a71bfc52c404f8e022962026c70514b1012e4798a58809323e452c404593be2962021c70314b10106063828a806300c41d5403f94ae020408c403b85ce053c16882df048900a60148a588047296447c8022806b29440df8238804b009452640338b6e01f4049402d8432296410d820d005a0562018c07d019900b600c8a4e805720b452c4029905a083a013c2d503dd009625f8a4a8047296400c86bc803f2964387820e803b0d7c24d822c8037002c00a40199412294a00ac015000200640a88a4a803300540008541149a292c000818d002a294c00482fd03fd005652980e7008d004e32083350c7d002e0058a4c800f0b4c0cb82c2800706a452a8e4b054606ca000c04714a6000c00a8a59000e1aec0008a55149a1b7c6398bd7032632b409b80290d8233b43328221043637345258c5f003e12fc0e28043039a0854068815d1c1608140aa8d7b1b1e397419a81d90c9207cc09a8de1002500566e68001043229442858a53000620240238a5517ae064c65681370452292c62f82d3021205e4360833506c20d74705801b00da00640228009006601840bf8a4d18e609c46c78d7b05fa12fc0c481c50a7a0fe41d18053016e066472e84f30c5237840dd8015066a37345288a53003200cc6c780611af600046568c5f17ae011c001880914aa23c463981c51496293425f8193026e05e436083a3033213cc314836100360864285835d00da08a41fc80b71bc206ec084800904e214f40298e5d031200fc45b817f008a382c16980070b4e20b437e802317da22940c88cc111ae0a7c085802706fa069c05f84990c2e164412d8181035206f200ac0150d621acc2a788a511ae009c24c85910302044a00ac001195a317c5eb8c73038a292c52684bf032604dc0bc86c10746066402d8a530006202401f8447116e05fc1b0833514a2142c003804714aa23c4034898b0a5a26c409381c9004e0df406d8015065e09bc34783a90c8a00946604019800208645258a510a16000c1ae806d06c2006c19a8bd7032632b409b8c5f02f21b040848dcd14a6202467682210cca293417e81890096085431280191cba00fc0ae841f088e35ec0a68649059204b40f881f508aa04d40f0832f072613ac2ba8725004a37846c78cc10d6e001400a4019860214f40d1810503fd000e0018a4d003d004e1bd84c5037618fc6f581610356051a001c00714aa00740208a4b149a12fc00e8bd703260004656813718be05e43608a51008e) (ReplayFast.packedGroup 3 0x52680010066002c00181a1004e00b452a40038046294a000ca4d001a009467680091cba294c0118e0b00362fb400a8cad008e2954010806b00022f5c17e800718ba05e400286c1044219940e680291b9a007c19a802b0296363c6bd8017098a004431f82430b220604001823d0c2e004c007817b114a006463988d712ba032c239401394a6052c01580471b9a382c19a800d19da001c62e80051b1e35ec262863f002a32b40358bd702f208843608665039a005c00882430b2206040048e5d000600945278cc304aa31cc009401980b6000425a8a53004601bc004804714aa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800081000000000500024000000000000100440a0000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800081000000000500024000000000000100440a0000820000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800081000000000500024000000000000100440a0000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 77, 79, 86, 90, 100, 154, 157, 172, 174, 212, 219, 235, 250] 0x4000800081000000000500024000000000000100440a0000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
