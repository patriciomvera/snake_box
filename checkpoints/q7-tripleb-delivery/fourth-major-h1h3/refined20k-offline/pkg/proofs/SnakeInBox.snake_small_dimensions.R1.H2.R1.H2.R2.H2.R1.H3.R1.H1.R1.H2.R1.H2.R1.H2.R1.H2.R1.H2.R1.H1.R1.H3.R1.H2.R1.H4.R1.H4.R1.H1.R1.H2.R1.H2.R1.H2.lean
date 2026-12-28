import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021e434839) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x610a212422843084)) (.fork (leaf 0x1b627c4d81b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfadee25c)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1a224447889) (leaf 0x145683286))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe05b924c)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2b9))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239c72869)) (.fork (leaf 0x13623445883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x123896)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x151872))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x105e04406)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xeb5cf252)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xb4561234)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x138840)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x2022043e861) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x121812)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1005f93f0)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1288a0)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1da394668c5)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x115623444)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15a2744680d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdb5af24a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822844f821) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x133836)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023c460881)) (.fork (leaf 0x1b22844c889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x10218428821) (leaf 0x12c828)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xbd5732e4)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x124e42274)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x104a07) (leaf 0x13065927a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc8589310)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x18620c21803)) (.fork (leaf 0x1422744a81d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x12f82e)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f63dc79873)) (.fork (leaf 0x12e25449883) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x17a2d4568a5)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11361f26a)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c54869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x124898)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c22844f89d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x10960b264)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x13225c4a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xeedd63aa)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb8569236)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1398c2)) (leaf 0x1be36c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x18628c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb214424809) (leaf 0x122894)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14227c4d81f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1035ff260)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe7dc8250)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc738e3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x118e2a26c)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23bc678af)) (.fork (leaf 0x15e27c4788b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xdd5b3364)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1822844e821) (leaf 0x15787e))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x10de14426)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x5a034)) (.fork (leaf 0x1b62744d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12d8aa)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc157b2f4)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x128649276)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239462865)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc6d8623e)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2744d895) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xfbdf03de)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16228448889) (leaf 0x146685286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12781e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x63e))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x111e1c268)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15623c45883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba13425845) (leaf 0xd5da4246)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x10760740c)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xed5d3254)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb6565234)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x11ee36270)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ce31c53867)) (.fork (leaf 0x14622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xce595242)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1025fd260)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe6dc6250)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c6b8c7)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11762726c)) (leaf 0x1ba36c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3945686d)) (.fork (leaf 0x19e2444788b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdc5b1360)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xde1ac33863)) (.fork (leaf 0x1422744c821) (leaf 0x15687c))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x87)) (.fork (leaf 0x13e2744d88b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf4de2258)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbf57723a)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x126645274)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239c71867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xca58d240)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x19222424809)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xff5f725e)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13a2644a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x109151) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de39c578a7)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x114621440)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19a2b44688b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd95ab248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xea1942a845)) (.fork (leaf 0x14227c4c821) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x10a60d264)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1422644a889) (leaf 0x149862))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf0dda256)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xba56d236)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x122e3e272)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15226444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd1d9c336)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x14227c1081f)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x131832)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe95cb252)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb255d2b8)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x143856))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xdf5b724c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3345688d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1348b8)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x72064)) (.fork (leaf 0x1b62744d81b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xf8dea25a)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc357f23c)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x12a64d276)) (leaf 0x1d2394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 0 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3a472865)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11f88e)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfb5ef3dc)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16224446889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe0dba24c)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3545a895)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bd))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11161b268)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19623445883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xa213425845) (leaf 0xd4da2246)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xde1ac1782b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x106e06262)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12a8a4)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xb5563234)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x11de34270)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d239c63867)) (.fork (leaf 0x20220430841) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcd593242)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xba1540e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1308b0)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a2744c895) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xe65c5250)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1be35c678c7)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1368bc)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13e2444788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde14427847) (leaf 0xdbdb035e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xda1ac32863)) (.fork (leaf 0x1822844e899) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10c611266)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x85)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14a864))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf3de0258)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11d80a)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x125643484)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021fc3785f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x120890)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2744a88d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfedf625e)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f63cc71873)) (.fork (leaf 0x13625c49883) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe35bf37c)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3945a8a5)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x113e2043e)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e23a472869)) (.fork (leaf 0x15a2744688b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xba15426845)) (.fork (leaf 0x1822844f899) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x109e0c264)) (leaf 0x10e1d1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12b8a6)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb956b236)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x121e3c272)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 5 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15224444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd159b244)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e2644b893) (leaf 0x14685c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x129822)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb155b2b4)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1378be)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de39c6786f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12689c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15629c51883) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x10e615428)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x5d03a)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf7de825a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11e88c)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x12964b276)) (leaf 0x10d1e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 26 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 5 (by decide))⟩,(bitC h 48 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc758730c)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x12620c09803)) (.fork (leaf 0x17a2744d81d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xfcdf225c)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1a22c448889) (leaf 0x144858))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe25bd24e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x14227c4e89b)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13583a)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23a473869)) (.fork (leaf 0x15626c45883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xd65a5348)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14227c4e891) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1328b4)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x10d197) (leaf 0x148860))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xee5d5254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11b806)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x11fe38270)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14624c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xcf597242)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4d897) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2744a815) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe75c7250)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c678cb)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x117e2826c)) (leaf 0x1f637c6d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x10e1ed)) (.fork (leaf 0x19e27c4888f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdcdb2362)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x1c22844e891) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x105169) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x4f01e)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf5de4258)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc05792f0)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x13b846)) (leaf 0x1e639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 2 (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x2022043f871) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xca15426845) (leaf 0xcb58f240)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe45c1380)) (leaf 0x37c3f8600bf1742d84f03e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1622bc568ab)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x114e22442)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1d239464869)) (.fork (leaf 0x19a2b44888d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12581a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1c22844f891) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x10ae0e264)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023fc60881)) (.fork (leaf 0x1b22644a889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf1ddc256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xbc5712e0)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13a844)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 14 7 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1922a444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd2d9e33a)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x15a29416825)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x105603262)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea5cd252)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xb355f2bc)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x11be3026e)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023c4768e9)) (.fork (leaf 0x14224447889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xdfdb824c)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b5))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x110619268)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x7506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12e82c)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xc3d802fe)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13c8c8)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11f80e)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfb5ef25c)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023c4688b1)) (.fork (leaf 0x14224446889) (leaf 0x145683504))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe05b9370)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bb))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x110e1a432)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15623445883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd45a1246)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xda1ac1682b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x106605262)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1478de))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12a824)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xb4d62234)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x1388c0)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d239c638a7)) (.fork (leaf 0x2022043c861) (leaf 0x13466127c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x121892)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x420740c815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x130830)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14585a))) (.fork (.fork (leaf 0xea15429815) (leaf 0xe5dc4250)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ea3946a8c5)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13683c)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2744680d) (leaf 0x142854))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xdbdb024a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x20238440861)) (.fork (leaf 0x1c22844f821) (leaf 0x15587a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1338b6)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x5)) (.fork (leaf 0x1b22e44c889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12c8a8)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xbdd742e6)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x125643274)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x120810)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x12222408809)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfe5f525e)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13625449883) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe35bf24e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da394568a5)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x113e2026a)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15a2444688b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xd7da8248)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x20230440841)) (.fork (leaf 0x14227c4e821) (leaf 0x153876))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x10960b414)) (leaf 0x3a03c0700d119832048050)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1422644b889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12b826)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb8d6a236)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x12163b272)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 25 4 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13224444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd0d9a244)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17e2844f897) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1035ff3fc)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x10e195) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe7dc838e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb0d5a2b2)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13783e)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de39c678af)) (.fork (leaf 0x19e27c4788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12681c)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844e821) (leaf 0x1578fe))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x10e615266)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x5b036)) (.fork (leaf 0x1b62744d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf75e725a)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11e80c)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x128e4a276)) (leaf 0x3c43a8730e41c630851062))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 4 (by decide))⟩,(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da39462865)) (.fork (leaf 0xf61cc3583b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc758723e)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x11620c05803)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xfc5f13e0)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f63d479873)) (.fork (leaf 0x1a228448889) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12789e)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee35c5b897)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x111e1c436)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19623c45883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd5da4346)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4e899) (leaf 0x152874))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x132834)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023e47b8e9)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xeddd4254)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb6d66234)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x11f637270)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x18622c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xced96242)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1025fd3f8)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe6dc638a)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1a233c668cb)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x11762744c)) (leaf 0x1f63746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x15e27c4888f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xdcdb224a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xf61cc35863)) (.fork (leaf 0x1822844e891) (leaf 0x1568fc))) (.fork (.fork (leaf 0x104169) (leaf 0x10d613266)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x4e01c)) (.fork (leaf 0x17627c4e89b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf55e3258)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbfd782ee)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x126e46274)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x2022043f879) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xcad8e240)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2744681d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xff5f73ec)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2644a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe45c124e)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee39c5b8a7)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x114e2226a)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23a472869)) (.fork (leaf 0x15a2744888d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd9dac248)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xde19c27847)) (.fork (leaf 0x1822844f891) (leaf 0x154878))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x10a60d418)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x10ea1b)) (.fork (leaf 0x1722644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf15db256)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x12363f272)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 7 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19226444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd259d338)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xda19416825)) (.fork (leaf 0x17e27c4b81f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1318b2)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe9dcc252)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xb2d5e2ba)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x10416f) (leaf 0x11b62f26e)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023c4778d1)) (.fork (leaf 0x12223c46889) (leaf 0x144681286))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xdf5b736c)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b3))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10fe18268)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x73066)) (.fork (leaf 0x1b627c4d893) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf95eb25a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc357f2fc)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x13c848)) (leaf 0x1da394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(bitC h 54 0 1 (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d2394628a5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc658523e)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422744d895) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xfbdf025c)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1a224446889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe0dba372)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2bf))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11161b434)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1e23a473869)) (.fork (leaf 0x13623c45883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xd55a3246)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xf61ac1d82b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x107607262)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xecdd2254)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xb5d64234)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x11e635270)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 6 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce38c63867)) (.fork (leaf 0x12622c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcdd94242)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x13a2540e815)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x101dfc260)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xe65c5388)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c678c7)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x116e2626c)) (leaf 0x1f63746d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da394668ad)) (.fork (leaf 0x15e2444788b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xdc5b124a)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xea1cc32863)) (.fork (leaf 0x1c22844e899) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10ce12266)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x7)) (.fork (leaf 0x13e2744d893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf45e1258)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x11d88a)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x125e44274)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 8 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 15 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021fc3783f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc9d8c240)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x15222414809)) (.fork (leaf 0x13a2544681d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfedf63ea)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xe3dc024e)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x17e2dc578a7)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11462126a)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19a2744688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd8daa248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xda19426845)) (.fork (leaf 0x1c22844f899) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x109e0c416)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1b22644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf05d9256)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb9d6c236)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x12263d272)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19224444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd1d9c244)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1422741081d)) (.fork (leaf 0x13e26c4b81f) (leaf 0x150870))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x103e003fe)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1298a2)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb1d5c2b6)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x11a62d26e)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xdedb624c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c629c51883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x134838)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x6a054)) (.fork (leaf 0x1762744d81b) (leaf 0x14b866))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf85e925a)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc2d7e23c)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x129e4c276)) (leaf 0x1da3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc7d8830e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x14620c11803)) (.fork (leaf 0x1ba2844e895) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xfcdf23e2)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f63dc798e3)) (.fork (leaf 0x340580a012223846010) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1f636c5d89b)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1358ba)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c64869)) (.fork (leaf 0x1962ac45883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x124818)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822844f89d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x108e0a264)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x115197) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xee5d53a8)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb7d68236)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x139842)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x18624c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x122814)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1be2844f89b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xde19c23827) (leaf 0x102dfe3fa)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe75c738c)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c728e3)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x11862926c)) (leaf 0x1f636c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e23bc738af)) (.fork (leaf 0x19e2bc4888f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xdd5b324a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023e440879)) (.fork (leaf 0x14227448821) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x5602c)) (.fork (leaf 0x13e2744d81b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12d82a)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc0d7a2f2)) (leaf 0x17e2bc558a7)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13b8c6)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de3a473867)) (.fork (leaf 0x2022043f861) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xcbd9031e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0xda1341680d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xffdf83ee)) (leaf 0x1a233c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x128820)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ba354668c5)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x11562326a)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d239454869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12589a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xde1ac2784b)) (.fork (leaf 0x14227c48821) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x10ae0e41a)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023e460881)) (.fork (leaf 0x1722844c889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf25dd256)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbcd722e2)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13a8c4)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d239c728a9)) (.fork (leaf 0x11e23445883) (leaf 0x140850))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x123816)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x105e04262)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xeadce252)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x11a804)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x11c63126e)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023c4768d1)) (.fork (leaf 0x16224447889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdfdb836e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1de33c5788f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b7))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x110619430)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12e8ac)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0xc4581300)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x12be50278)) (leaf 0x1ca38c52865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9de13b88f685f30abc0eb42e989e2125a03bc077099223ca170c2f103ad08ee11d8237029501b603684af11ed09b611f826c85bb23bc22e860f0bc10b463ba81310ef50b2e47988bf0c910afe0b4857f0af10aee2cd85fe85731b5c3ba42b58efa26a43bd42b391761dd2158c899115e225a157c7ef0fe20542156c73f0e720562153c8f502b50a9629288ea85431f243e6890884e71e14139428d8f761ecc484427784a21da4139c78902b109c629488ea84db08f40a5426b8b361fc42bc42698c122664301426781c2038c0aa42538d8620f440841b191e606c449f81ac84a323dc3b281370ed1093e47582d300d202fa126c29d0536052a125c28305120552124cd791b11071e0e38bda848f071c5ec4245838e2f5a11ac1c717a908ce0e38bd282f705ec576423182f62baa117c17b15d108b60bd8ae6845705ec572418383062b7a112c18315b908860c18ada841b060c56c420b83062b5a0c6c18d158108260c68abe840f063455e4205831a2aea101c18d157108060058ab083ff068c52c41fd8346295a0fdc1a314a907de0d18a5283eb021c51b4197832e289a0f8c1971449067e0cf8a188357067c50b4181941206ac0c089fa83db06ac4fb41e591d2132a08ec8e302390116473804483c7088436388f883bb2284255863283af22ec36c882a83ab08e41c241d38c1225fc30341d18b2a181a0e6c60b0b0a177a0e5c55b0aba2422015c02b0295072606b88ec838f2f3c0008bd0838b2b0c2c68ac4838301a403141a591de17842ef871b04aa118401a88ea82d705ac2f0402584ae009412f41a1945e28c40c7c4ad11e1063655a8169156d060e5698ad50b4505fe561893d158905f6578814f829e16fc477417b95c205bc57140a189ee028447a40d395422a7c539893714e9033654480cd1515002e0058a9b15122a2c0bc800b030a068c54d80d314922964535800b0346021c54d80d3153a2a045418a7314ea299c52b81c1148d05e652e893514bd034e5458a89147e24ac520400b838a034c0d18a5b030a29340d08a3d032e28b40be817b02fe060c0c681790016361c6c289bc8017002c4e5417982f227620c6c18d13c5060e0c189f082ff05fc500417b82f628420bec18f143d034e0d18185010e065c0cf8a6f14e2297452f8a591492292c51f8a411472289c50c80d3030205f44fc89fb13ea27a404489e681a728245018a0501a606920e2c1a3030a021c5428a8714e629d40db8a6b14b2292c0e0ca37145e249c51841b794ea29cc52e893114bd06ae0d589e502be279a0d5c17d13d1069629a88ec8347293c0b68a50830b021c0d08a3a810f068c0d28185030205f45058a0d140a27e44fd89f513d2021c4f341a5833e286a0d1c197145106860d0819f031e28720d0c1971455067e50980031429065e51081671445063e0bd8185141d05ee0bf817b13fd05fe0c1817f13dd060e0c6818313c106360c6818f1b0a360c4dd418f801627220c6c17913ad06160bd818113f905ee0bf817b13d905fe0c1817f13bd060e0c181851b0636044dc41858016271a0c1c17913a906060bd817d13d505ee0bf817b13b905fe0bf81811b0235fc4db4181801627120bfc17913a505f60bd89db02fa05fc6be8d7b136505fe00589c082fb05e44e7417b82f605f46bf8d7d136905f600589c282f727440bcc8e71399002e47189be801300244b9800a82ef00244b8800a82eb00244b7800a82e700244b6800a82e300244b1800a800f00244a9800a800b001448c800682df001448b800682db001448a800680070014489800680030004488800282d30004487800282cf0004486800282bf0004485800282b323a4472890482ab239c471890282a3239447489008297238c47388fe8293002c4708008828f220c00541459102002a0a0c7dd001504fe3778006827b1bb4003413b8dd6001a09cc6e9000d04de3738006826b1b9400341338dc6001a098c6e1000d04be36f8006825b1b74003412b8d5a000a093c6ab0005047e3548002823716dc00341178b6a001a08ac5b3000d044e2d88006822316bc003410f8b56001a086c5a9000d042e2d380068213138c003410789c2001a082c4dd000d040e26d800681ff135c00340fd89aa001a07cc4d3000d03de24a800281eb124c00140f38922000a06fc48d000d03462458006819f122400340c9890e001a060c485000d02f62418006816b120400340b188fe001a057c47d000d02a623d8006814f113c00140a5889a000a04dc4470005022e2228002811311040014087887e000a042c007087a0012041c00708760012040c0070872001203fc007086e001203ec007086a001203dc0070866001203cc00308620002030c003085e000202fc003085a000202ec0030856000202dc0030852000202cc003084e000202bc415001101561df800880a70ef4004405185c20022027c235000901361198004809708ac0024049841a0002021c209000101061018000807b0804000403b827e001201cc13b000900c609c8004805b04d4002402b821a0002014c0870009009e03c8004804b013c002402380960012010c0490009007e0028023000d00760028021000d006e002801f000d0066002801d000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x1fc41ab408d82da023224ec65111e5125e32688f2892b18b447844938c5623c2248c63111e1123e32788f2891b178447742b7856e23da245c0010d61122640888f888270014378417782ee104a061c0c311d5121e29088ea890b147c47544838a4623aa240c16d09c911fe3b588f688fb1d9c47b41e580ee079223dc001041d11ce3b488f688db000c2474315862a23e2171c17105c50af615e88f688d305bc2dc446382ce018a05fc0bf11d5031606288ea88af0c7447c4313862623e218cc31911f111460b48578835b06b447941a9835223ca0d7c1af11e5113e1c288fc889b205447c444b8bba23ba224c5df11dd111e2ec88ee887b205c47c44198c5223c21a9c80d11f1035606a88ec839f073c47a434d82ce125a103c53d11d900260048418833f0d341a9890682f3081c0bc8aa915562a8454f80d3087a05e455480d3153e2a84555855311da2a2c5478a79033e29740508a5e887b23ac07488ed15122a3c53c819f03f729742808a5e82f310f40fd8a8b151205e40fd8a89089210f4223819f14f629840fb842702fa07c40d5843703da27cc48e89f4889307ec544843d11d629d453c8447033d05e65398a7902f2067a223ca5d012a297a1cacc8d072a323a121c8f1095622842c6862884830904121814a85671b6415944459646184c59242ef85de052a06cc0d911d9110e0af86f708ea11420e8c60b03a11106134810b0c1e056221bc437140d07ee0fd8a9286730ce46a8443f8672353a21ec1fb152905f60be8a32884f109c521443b987e0a2c620443996ee197c5bc4347991a1e2c64742c9800a0552100cbb5030a2eca0fccb85170e2ddc5bc8b6b12a22d8a0facc3f0e8231020f9c64911e506de12f891b04b5068e10e88f683431e1c3c18908833723e410d83470631031e25584af11d6031c48d80c2831b23e410e83e30629061634888f503e607e4479869711d9060e0ce819b029505fe2cf85fe82f70b243c588f6819b23e4175838f0629032e0af8450814723c444f85830c51021e47985970cb21932005c17f087205ec0c1819715a206340fa81a10016021c0c281a315622a7c5598a5d036e032c52f8a5d15422a7c5178a310146141c47540cb946e292c0668a5f14ba2a8454f8a3f1482032c29688ec819b29645238a5714da2a040668a9683430684533820101a629f20fac20101a607d45408a9900162aca21cc15315f505fe5878b0d08722bf40bf8afe8873065c5668225046208260a98af8832f082421c81fb1532065c0fa8a8288732abc0fd8a9315122a2c5568aa112722a7a0fdc19714fe29f40db819f8302298a0cbc181034229a20c0c1fb087210ec0cb819f086e060221dc17d146910e62138a44886f280c23c8a04800f2f040038bc2886b2fec0028bfc886730243808c0a8863330c3e88cc087430e8421888f91a4621a469243a191de348c1d08d248863348c1c98d2486730ce46a683cb1a950ce619c88f883ff35a40bb8d6a83fb35c40048d7283eb068453681ff084e061452441a183fa06840be81f48343109c523417d945e23c451881a100da23aa0a9c15302fa23d42e08af082a723bc578815311f910be5f686db17dd10b60d388f2885723c444f84298b1618a2213ca3f00ee2902212ca9f154215bc2b4815888470564210c16d02a9107e22d85e0883b1654302441b91f204cc096880c882f1d0c201441591e2162c478889f0d0618ba208c62f11e110262c5862e86bb34241ae8d0a88071d240ac44018b4601dc32281a687ff23c4450862a87f723e440989a310290fe631388f0821717fc085860287ef0a54147815487cb1a4c2cc85fe87ab2ddc5bc867111e1075647e83ab03a90f362ed88ee829f053c2e088f4879722ac47843c78a9a05621e1c25f004a23e418e8315009a00e40aa404b809605521e0c6d90efd0efe29388ea825304a40d343bd868e0d240aa4099812e02640a543bb860a0c0c0a540f991da150407c853c8773092c12c43b78eca23da1dac3e305d60f621d9c80f11f10ebe3bf82fd0ee90eb668488411a150e9e4c787b087270e4c47e439f91e60f5c1e781a683772ddc0dd8b78873b1be40a843399a96353419c88a311ed0e563cd879502b10d3e367834f0723210c424890887172ca459f42bb8b760aea1c4c77f13121de206dc0db11d90e1e3b688f687071b6443982fa870313c43d8437f8b0215e20b9cd3702e634e206ec8ed03de037217ec0ff05f90df637a87b086f73424685884f10a205621bcc6d911761dd21bbc0dd11d90dd60ac86bf0ed90dce3e782b486e31a4c34a81c881af23b449480d680ef01dc26388ec86db318463a4127824e05421b5cccd02e2333a1accd5706b10da632988f286b71b3c0ac417582ea35821acc1751abd0d5e2dd83558b360afa1a8c54312f61512168c2d111dd0d3e41689b110610c8e45d8322862f0c5c479434189ce125a168c1170226175a082c8bb056a0b440828158867f1834303433d8c1a1844484433b9a120d2c68543399a960fac6a643378e6a25fc39943238db21dd2190c797121105d66ad81751ab90c7e37c86b30d610c6e2cf882a862f22f42cf8648862313c4290430f8bfe2674300430d820e0562185c8ef0bb226742eb4309916222e448443078da61caa180c31912b20c6a17ec13f02b106ce5bb81b316f10bee39689ab0e55)) (q (ReplayFast.packedGroup 6 0xe2415a86d1097605622dcc4c102a116de3c484bb0ef516d66758cfc8b6723c447b810309520ffa058c17f0b3e02c22d8cb4d16a9040e084810308e516be35b848a832706440c9814a811b01cc04645ad8e5e2694398414391ea050a080c8f10cb204021a1c345068516ae3bf80ff0ee916a60ef81d9120d02c605886068afb195c2be45a78c1618240a745a58b1623ba204c1db11de078420488f0820323c40f081db0822161447740fb95422a7c07d810102a9168622881508b2f044c208458f82b209cc36687808b07053c477457d8cba24222bdcc85193515e603284628aef2f7410f8bde8aeb0eac2274229845211ea2b6c6cd0efe04ec39a45678ace09cc3bd456b855a056436687348acf262c25e85468acb111c060844882f705ec0aa43438686241a2b1c65b02b115860f788ec8abb16ec2de81508ab72d545b5455789460d322aac5850831151647687d50a89151e13981590d9a1dfa2a2c8ed098a11dc103454391e6164c32c849c86eb23dc13b827309520dd22a0c8fd029914fe260834c8a7b23ac3e2845f0a7323ac255867f090d14de47e81568a6b23d40ec81e9039d04d60ac813d026a0d4a1e5c8ad079623da299c41902061042298c8f9072e23bc2c588690899087e0f1821f11ed100e201866b0cde14c2201c6670cde19c43358403121114c63a681588a5f1af420e452d8d860d4a295c87302fd14a62e785d30765149e22c80ca8a4b09644ab825c8a47113409c83b28a431624249451f91ee12a424a810908e5146e3f1851a8a3b20f441f8158831f063c475451b8d761072177c2ed05dd1456109847a87d7085c23d43cb87960fac47c45138fd21fac0a845118f7e0b5447b41d5871e23f417281d480d701ac06144d399d233fa267cce919f508d666e8cb90469132e6498ca4899331a464144c798d231f225fcc4518b112e60038c2e8967306c617442f983630d2100c201085d10de5be8b92886b2df45cc443396a22d9a211cb5116d9082e1058b3e87fb2c0c58d415382a62c52119cb03162908360f88435188d07c600384331861001e11981f1041a001c5f24233846630720f8c3fd03e2132c5d543fd874213245ca43a1852a131c5bf4295845612fc5b4422b845612e45a9422b841612cc5a0420b838208ac59541c182a6082c58b401182ce004412681c082a7080c0a98b04851f0a543a38751051e108a1a0c49f02ce13041a042df8fb2133a14cc8db10d9092646d8754844b0b7c14c404785be011a090c3fd024106060c082248357060454781ab07422a9a101c181040609245484339886e0ce20b9c17309a5143e21b84d28a1b341468b45099a0e3452283cd051a2913e66718cf489ef338c67944ef9962091a275cc89194113a66458c9e89cf322464f44e598c231da271cc3b18a1138661e8c5089bf30f462941c7973e071a26ecba1038d136e5ba8b8889b32dd45c544d7968e2d72005c00b166d08c60058b34844b2a3c1014181844a0604532422594c229ea0fecd6303f908266b18d6682f305e458f41ed82f22c72005c17900162c820cbc1ed160d05e626b8209046208940bc8197159d135e0f68b0a89ab07b458441fd9aca07f20bacd5902e90ce66a4833889a7351c19c443f9a8a10fa268cd43087d05ce6908172886f347c0b944319a3a10da213cd1b084d091e65f8246848b32f4122436b99760dac2188cc686d70dac6694435985a10ce1198c18845f2fac117422d97d208b2110cbe7044110be5f1820c8467001c119843317c210bc5f84433886a2ffa119c4331819071e5d881c6840b2ebc10241f7975a07da100cba903e1001e2658233000e2e9c1008bb6800f001c5e244cb972213265bd84c796ca12fe5a784b9967a12ce593822b9626082e0a98b0084072a940d541538742054c115820b158e2a8c101415382a62bca1d0ca8d0493298453b417d93ea05f20ffc9f302f907f612481fd03fe35ba0fec1fd1aed092612483a103fe35b21d0c1fd1ae905ce0b98d35074234aa0b9c1731a7d10de21b8d33074234a221bc1731a79109e2138d310742349a213c1731a75091e12384311995091e1b58cd6848b09142188cc8848b0dac66a4235846a10c4662423586d63342117c22f046a10bc5fc4235886a301a117c433182908b6116822f085e2fda117c435180908b62198c1284430884116842f17e908b621a8c02844310cc608420d841a08842178bf2844310d4600420d8866303a0e3c1c7041a08045df420d800e2f32102c247040a08045de4205800e2f2a0fbc24503ee08045dd41f7800e2f220f8c23503e208045dc41f1800e2f1a0f6c1ed045e05e4565822083db054c57b41ab835608b41068205159106ae0a98af482fb07dc213817d03e206ac0f684368963163c478446188c200d447542f185e21f9c47c441f9a5a21d469743858fd6160c228420f996e32d41078cb505aa32da107c7bf11ed012e000825f004a012c107402b91fa235446b88f5070a0574015441d80021bf436a86b086ff23d40a6431d8c1610720d1c89f11f2229445081a306390cce477860f083d018e0b3808f00ea018a0b4c16906fd0c7e000831e85c30b9417042e982ce0ba20e6c1cd11dd069e479832d0666069a257c1850d3909ae0b4826a895b23ac291898304e1036e4788631130a18ba06bc0d701b50c0618088f886af) (ReplayFast.packedGroup 6 0x5e459944f98c5a13e2117c62d19e108b61168577045e30a2208c22d1849079e1168c2282d711840b54135812a14044764115822a23c434381e711d50456477868311e1037e47888f911de162c43485330892104406f81150269122603e8488811b007404645e38bfe23e228fc51f11e113ee25184fa863f1fbc368831e89fb0e5c2f141e18b7a13f20edc1db03c2169422445af8de616ba298c14d11f914be0ed81e10b4a111a22cc7e30a5d0bfe1c7853084a7094c47c4011801a0042113c2ff044d109e3a383f70ea2109a221c459088518ee1b3863a8c33186447b46218c4223f20eac1d511f90ff60e283fc85d3128426182e880d701ac475468d881e23f20d8c1b111e51a2e0c281ef03e51a1604e84628cfb15fc20c467991e212ac33f842a8cef22ec44b4245995a0912244c48911f10fae1f5814a8ce7118422a80c48cdb22fc3bd466b88be118412b44898a3a16242444669907a1b4441745c18c1e18120d8c1ef03610bd647c81770b810bce0ca857885270bcc17a814a8143128c11b409f813a027c0a54095812a0284475420f841e13da148c2910526241a0e0c1c104160e2c0c38b10859b0b341a388f681b323b406c892106ed18be64b82018c5e32a410043bf91d60a944ba83be8ba3183c2e84665822e0562166cc8d059a323a075c01d00362a8454f80fb01d623ac2a988ec852730fc1498c40852331041488c3e899730fc4b08c4083ff132c0ff439d8df60e72331c7d308ee1cba206c40d11b223d22b4c0e90ad223aa247c48f132e125a1e5c3cb11e11986278849f046d13be4758a7509dd17a645085e88caf06ec0d98906811b099c04642cb91e6130c165423789860d32113c29b042608dc113465591f2227c2ff419f81ca039c0cf826683f32e1c0fc8b6116d5194e47888a109520fe2328c7e10c9f1474419435186a223b2325c8eb0cfe192a326c4750b7a115406544438b7a110a325c8eb0f82117c241458d96ee186c5bc43b984b6255412c4119871e0ee2048c1190b1a23ba047c08f0122052a31dc36502aa213c31d42e38c5a33ba16dc2db05c5192625381588a07141428181508c8f04ec19b464580ee1dd2321c7cb0ee918fe43a83ab117620d231ec835133220ba01fc03f01ad10f647c889d0fc210f20c7c6770956121a036c06d031d10f6244899308790ee611c83b88c77000c0ac43c391f208741e146398dae122a1c1c7cb07051736475802f05a603120ebc87303ad0f063e583c08963054415786d70df2122a08cc119096223e204ac0950a0223b229fcc2b1892312c0fa8c17096513ee27d853e83171a2c2e6418996462c940c4818b02a90f1e2a583c68c6f086412f463381ca039c483404f809e05522f1c8ef071e23e42c58869088d13be06982030bde2a2226ac25512ba0972213c16f02b1078e47b88a103c5107e47b85e308f90ce646a88f4846b107c19c420f841e13ba0ffc1ff041e08d21b5c41f084d0806107836a838b071426a417d8aee0802003c1c50aee05f40038c34844315dc11043a1838a05f41d08b98845b15dc11641ed838a07b20cbc1c5032d05e60e2817883e307142bb817d03e112e60be81c50aee12e214ac1c502fa0a52106c17d038a15dc1068c5882a705f40e281528c6305f40e283a11725082e0e2817d041507060e2817d0381080e0e2817d0405034e0e2817d01a508ae0e2817d04562db226bc00b09ad143e20f850e82e7107c0b94431883e10c227cc1ff09f113de0ff84f6848b083c1224247841e32cc123462f83fe337a316c1ff19c118ae0a788ef029a23f2313c8f702a21adc1db462582b605740a54621928e113a30ec1f916962d5230ac8ef0666116c30786148c3719bc33581588b5f1b542d7461988fa267c23945d3917a22742e9461791de123430ac9930799184e61f828f188117a63de85e88c0311dc439872a80db01b4478449d91e622f42cf849c8aa72a842a98a9e8bff1f8428e844c8bfb22742d983870bf71b0c0ac45f991ea07bc04981ce8a4f05f40e281c1088a0e2a143c5110f610a161428287120d119623284530195106e477844b0c1e106c0ac42318de61bdc0a8400b838a08c42fc8b110bee149c00545f983da002a2fbc18715f907fe47e8cd905e2336a0e2cac303fe2b0c56285f7038a23c22fbc11911dd07fe47c84b1158905f62fb817d08c207fa2fbc8ef03fe00dc0be4527832e05e227ec4fd08e2149a2fac44515fd17ce0f085a5083117c627e8471019517be55080e9153d04ce099883281eb03d404481508bdb13ec27e81508837154420d83af06a5154609b812d0efd04ee09d812f0efd153e2a785511211078e47b81e30bd312ac1db45e393060e1a290c8f10cb214822f0c8f10cb2162420845df8db220da2eec8ef10ce162c18545db872623e2088c419022212522aac8f10cfe1552113c22708f50b5616a87c711ed176606880c9090904ce099882a87b70f6c1ec45d791ea05322eac8fd0299074e305859303a5174e3f088968af30fd41ec407180e215e22e8c60b02b103fe3ba856d0efe03fc0ac45cd8c1a180a2e5c8bf098a1dd22e4c8f10cb612a40c041ab91e219ec32b80da830323c424989910929034e0c080d3035516960ed85a511e1171660f8c328b872c8c30d8b2483bb161433f81dc830f2c8c0c38b248b830d0c22b45bf84e6))) (q (q (ReplayFast.packedGroup 6 0x23d447888a10792033404880a1001e03142ea853301461ec437f815106ad028e02188fd11f20e3c2af803d0792033414d86950f9623dc28887bb0f66095c0b0867b0c16183c30883090a8d028647884a30831014614d88f7001e0314021803d07ae0f4444e8051036e028c05088f0814723d414d88f707a20f5c29b87cb00020124021869500a2113c43a855f0146024c09088f10b4a045444e826f02c623d414d88f707a20f5c29b87cb00020124021869511fa014422788750abe028c049812111e205341ab85a5022a22743e58151112216cc2048533021a151a0b1c38502a2224423a86ff0a6618142b685d0821723d40498120814323d405084a309f6192447940c58f721a3a051c3d10092010c22788750a6e157c14d88f7001e000434a88ed018a218443280f901ea028a062c53711da11dc47e83d10092010c2278875029a157c007800105361a543e580c50216161c305844b0c0a00d42c8815108861bfc14385fe821723dc05180f4818b14dc476847711fa0f440248043089e21d40a6855f053623dc00780010d2a1f2c1e783d7018a161c3058605021e22541fd40c581ea0f9447980c50b0223b444e88910d2216dc20d8547080202f41a840f988ee062c3e5860b021618140c286930d32168c1cf81a100ee22443bd40a38b0209aa028c8f5001e000414d85370d2a23f41eb83d111ee0e641c783970146024c028853711ea000414d83d107ae23f434a800f07320e3c1cb80a3012623b43e584c1056501462ae88ed0f9603e447688f5079e0f5c02d82b3098a23cc0288401070a23c207cc0f500fa020421e40f58f96054444886ff0b6e11942a340a391ee227447a80f5018a073c31588f1022a16940ed852f0aca073405184a30be5028e47b8273113a028c3e586ff0f62234c29984f88147054428980a30a521d7427b40f58f9623cc07a81850b3e23cc45f82cb01f211d42de85a702c6182207cc1510a2616ec0b440f5917e227447a81cf0c5623c408a85a50aca14cc0e68546818b1f2c0c281ef11da11dc10380f90982157402886ff08ca224444a85470b4e161c08783fa80a307bc4768477030a054415d400f80020a6c29b869511fa23dc00787cb117621cc36c82b311aa1dfc03b80f711ea1e243c285d1087a11bc07a88bb0b46166c2cf839f02a216f40bf400f8f9614dc47e83c907ae0f4414d803d00860124000844f0abe21d406288d5001e0f440248043089e21d429b855f026a000414d86950f960f5c47b8051039e04840c288ed08ee17b415d40c5856603dc06286d910ea1f2c23a86ff05ba09bc39540c5818a05420b1c60f0acd03d62ae8604818b166c17c405191fa0f441bf88f5059e05c402480430abe113c01e829b0d2a23dc08a81bd11e2228402888f711e2228408a87cb07921834305860f0c2209cc06288f704e604543e585a50aee13dc2a387bb06110316066845701220ca429985d10a8e1b3445f80f50ef901460b085a50be619e430b81a500da00d402880c482c3010c01e869511fa0f2447c80cd01221234224816b12f217fa07ac077073d003e1e880490086113c47e857510ea14dc2af8135000200f414d86950f960f5c47b800f113a235447a837f01ea1a442cd40f58bda23b409081150b4a17cc2bb88f1094603d40a885dd091a11d437f81b70ba21d1c2d64121839e17e40c288f3117e074c2b380c788de183c301400f87a20124021844f11fa0e8c1d488750a6e157c000803d07920f5c09083c9007a012422b88f9068a0f44021844f11fa0e8c1d488750a6e157c09a83d700020b641a180c707a20124021844f079200f422b88fd0b3a03341d485370abe04d4000829b0d2a23dc28184ff11da067c4788165114219d42bf800e818f23d429a85a911e6073c0f580c711d9048646a845711f20d1409a88f50b52073c17a81eb03d223b447980c788ee0f942f6400f802a003c20c811d018e04840e1816302c11a5647e88ef029a235447a43a7874e23da21ec399071e0e5c21e88ee8c9317cc2fc88ec8b6723bc30784530c2d167647c80cd071e00e601c845682ff0c740c2817f04d223cc30781ef0b7e23b21d3c64904ed0b7647b81b70f721bec3d883a7026a026c445837f11de0c74478837505ba162c04880cc85bb01fc47785b305ba110408a859c883f23dc3c2841e8b3323f40a641ad80b6017c2dd85810b321682014c8ed11e601cc0f780dd005206b2348c7eb02d114de29b88d511e91a3e3e5837c8cf7024433d860d02d5197603980d88b3b06140e744698b0a1964305846888a3167422844978cba125a280cba5022a2e8a0bcc50102f21a1c58c417982f22cc2343cb23164a252c588463b9a1218ec685468391e2227c20c45a18a26168233ec8f90b161b141a983b3935e0eca2afc62b0b8e23d22acc5590abe0562316c875075620ca111c22308f517fe1c7821504ad17f6438874d0e5915d617b85748bf723c4450867f0cf9061e57f83fd11de2cb45978187162208ca26dc8f70f7e11ca190c78f0641107e361841e887b23e444e851d0bc610f42c385fa89b3136c26c8b7716f22dbc5b1895116c1173e47c889f076515de478889f0a6514b60ca85f8857721cc15d44f991f2184430685cf0c160a340ac88570a5913de2fe88f6848f091c27c4221848e13da0fbc1f7044107b60f68b308a03) (ReplayFast.packedGroup 6 0x167c2c045438b2a20b21b4c3691316150a2d3c0d30465169662684268b3b31e4263459780ea118a048c5ed0121160646286d900a110f66438c9a845b261423f420d9a12210468541ad80f206b2104c20d0459071e0e3822c82eb05d410443fb87f610f22bac3fb18e5109e1fd8c7083db07b4213417982f2109a102cb9d0409106e597841a89ff094427f452d8c4a23f2081c10311ed12b625688ea891315d447e43618a5a23d2040c0810911023600d808c823b005408e417d8b0205f21afc35f06c2099a189c31311f100fe47680e3007d155e2618556886f10dc0be4443888634222c8c8471a15098e5c083d081f3098c07c43a198f2320215ac077056907de1d081f6831f063c475451d8a3a20d22c4c0010b0f13c42798150890312ec24044f98e7e11bc39b43d596ee2de41ea84f887170e2c21145038102140a2c0cb4b086d07ce47988c5098a1a4c2cf81f2830f061c20d4435989610d2131c56d170103c655080f1153d03ee5508a9f04c603ea2b6c43916c510866848d0b06f60d9c1b2842088072ddc2018b7889df2ddc5bc81b5836a13ba0dccb7716f216340dc81b50591153e5bb8b79037206d412544b9845e340218cc037090d0c4e18c89670625042e61f8c41021612e229fc8450a9d02f605e8486899710d4265853e8acf2e6c1024563965a106a12ac25504ad155614186368aa7312421a426382de156212ac26304a909d61378275036d151e119838a8887110c685454587162d5a21fc38b08650d6621f83588a6f3084619452f989210d46364529972e07da293c38b16ae2daa221c36506ce055206dc58501b507ae0f5843b0885147e2598442830302a4302410391e212a408181808a0701ec13984bb06e510a647888a9085114065bb83b716f112164cb8602819f033c24244ff91e219fc2aa851f02b104ce09985d0895b116c2a684ac888307440ac846b0881044e22b83190796044a27cc667121110662c58418879b23bc307845b0799104e427841282a72c440a944f78fa61ec205ec0bd054913963de848682a7054c27244ef876e0552272c38b0bea025220fc8f900fa02042c485e2874f107c1d344dd8f8a189a1edc3ef07b5135e0f5844289a302bc24244bf909e056225cc74702b1122e3e587b088e7196c32c857d0e8a05620e0c4d106b1011623c8044812b2cec04a81c088c32cec04a85268887315425f40079676025428080068743025459d83a0887b3154272436d98aa0db20f5c095167607aa14ac09516760a520a9c09502a510de04a8b3b0c61082e04a8b3b0415034e04a80d287172cec1c5422b9676025411543c99676135a005cb3b00162d1c5af4175879205d21acc3c906b110d662a8c5c884f2cec5a2441b96762d0a1fdcc5518bd0f962ec872c87c31b6441a43d7822209da011c595107e008a0f8c46f0bf9046e32c85628227005420c410d8b2a0434418811307f10436086811b106107a659d8c55012a07c425f83cf03d10f4621a81f6879f132c61543c99aa6231c6aa41f996e207e21dec11b0b2d0ede32f81b911e50e7e47b87bd08e50e164798b6316de1872099c5e50bd604ca1bfc2e31a010d4e37e86ff02a10b76041807f0a3a213c47c838f05b90d1601b8256851b0a341c3426185a609821a1c8f9043a0332194c43702f904660aa802f02310c2647c821d061100de230803711dd0c261f1845685eb087412f4261805e0982178c4f30dfe1932097c12f027a18f216ec3e3043a0bac22b413f96ee06d45bc4131826204fc31e42cf8da218f409f83888407122c0a841fb812a080c277409594ba297c0fd809511d903e65ab8b6b01f10b2e09681390c790afe23b87d50e6d0aee3e9873681af18cc06b42038406034c2a98a8a83c31bec0f0429b91fa0e3c1758620804720c44d488328043008c010825a852f30fc1fb8c40851f07dc5c08b9684d730fc2138c40844b17a447b41f78a0207da0bec50102f908162808204841b140426e41c78a02071a0f8c50103e107ae28084b883d3140410641c391f20f8c1738456837b23dc45083b6834b23c425585fa833f0f840bb418b9142225a0bfcb8503f210e42d8417180060ef20b5c2f111f905a623785c082cb186c478416387320e3c1fd416191fa0532090cb230c3e2c92085cc3f0ea2310207ccb83169610ca07ac399071e0d4a051c5650cca1122048c5450d2623b202ac6ff08ea1caa028c82b135e20b2024c7cf009101366848d0b10a218ea024c5ed02a21bec3d84043891a25e4224403d91ea024c2fc81cf11e606142cf8606802b0244478400f8536000434a801511aa003a00ac8f111ee23ac3de88a1095619fc239801509e213cc0a8857f0c5100563c488eb0cfe12ac45087bd0f9614e4448845b0a8e1614314400f8a6e00040248043007a0a6c34a83d100a223e408588f111ee003c06288fd071e113c0db826f11da157c43984fb002a1a0402688f106ad01360a880f901e9005600a88f1021623b414d88f709f6010c1e888f50092014447c85d5007a0f2447e859d019a024408e8123044a228400780c5071e06dc22b804d089e09bc02a855f00021a543e580db0a66028c3d88891112a1bfc0a882bf021a0a3c2a380030c1e0a5c167816081f31bfc07c874f0cc5042e14d88f707a20f5c29b87cb000200f434a88fd00a2157c439810b022a)) (q (ReplayFast.packedGroup 6 0x159c0bf85d715fa065c1e8815687530ea40e344a191aa23bc47e85d684b7034c0e241f791e62d8421c825a8243140400c812103ed126e10d81b6886f1b641664295852a10da108c8f111de23e429182108087010c477449985ca1264170416990e605a224cc10f03f912562cd81d6891702a426842698c2e02a413443078b2a03fe05a80fe818f21cc06381d102b107260e487d7060d10de2b6843689070d2c22b444791da024c0f785c0806700d40198446816b02d439544238dea108a133c4cb0aa50376476809304ce037221ac553086a0f3c259437d8fa60df20a1c17903da065c588814315f9063e47584f5031d1206063899702d111ee08a8675039d11a6207817481d72a8454f80eb0ad209aa0b2c08502c9118e0c98596834320e40d0412991e60fd4094441d88d611b21e8cb11088a0cd21d4c17f0acd029e08b810f0c09022e04580a708950e561d183a9120d054e0a9843284071b5c101417b872a05ea02ac6d910e601521cbc6d90c850d7e26f84e1079e30da1a7c7d30daa0d4c395423383f608ca19acb190ac50c8647587bd09e21282179c23d08f50b9e43a8222855b0564156875105e90b5617382f28593139447542818f7a122a13fc60f08d9096e5b78b8484b3164c23442498f821a3a05ac0b50e6900ee253803a83ef04fc164858c830f02b42ca85cf08ad011612f82d504b600dc0db84828077152c3c48480800b02545a5843303f6061c02288f107a207dc280858d000a00ea118c3530f961caa111c6270b050866194813d8a0204f20eac6fd043105de67b833482bf23f41c785b681eb176c07a414791de117c2ee413d887216344798003027e055206ac60f08ce1812065c7d50db216ac3ba82ad098208c430040ad90a2150a055c38f11f902960c183d881130d7c319406f83be05da033c8f1114212ac24a405b80ce01bc23140418f961bfc02087b1008209fc37f86d90f96144447e805b0fc223e41c7847510e61cac11c855f0111016e46a805b11ea16f447785308037006c309405b91fa1444020827f0dfe1b643e5847510e6032c3958737006e08e414580890a4a13541cc8397043e23bc02d88f0813709243a940898e561cdc065828b0445016e20e88f880831f2c47e805b00ba17b447684f311d60224052809b0a0a09fc37f86d91176234c46888d7027a23cc27b8147008208e4439872a8083016c02e85ed11da141447a81ef09e623ac04d81350dfe057c43980550e6e0a2c06c80d511ea06dc31080410326073c05680ab04b1051e47888f5071e13f447c8115093217e206ac28101a904f628280a501361bfc36c87cb117621cc39b872b093614ac2cf86890c0a175c0a388ef06420c742e88417027a0d3c41b81d50bf5126e28288f502ad0c8625e83210f0109fe46a88f511fa1bfc36c87cb0bae23bc439814f02ae11d439b831d0c3e0ab206ac27f01a90806100859d1931126624c88f088c3127c0a8434d893612d41a6415383f6054a04ac461012a23ba26dc4db043e095a1a2c239068914ce23c84770ac2035227bc0770a65126644f87e10c0507b60f68b2302f2065c57f8afd12922c921c9c8f9072621aa146c28d11ed08b627b88f0841708b447b41f783ee03e610580f888a3016c228444d889a23e2247c7e30c210a7624788f280c70a74031417b82f632320c3c5e3030d006600c80170075006e00f801b007502fe01a80be831312640c4462791fa250c2274565871e18822a8c8f10b1619fc34145498aa205621cac16f0729151e40e877482a7054c2a342cd91761dfa0bdcc8f059a05ea051c52301450bee36682fb0e5a1d1c12f4223806e0962108c8ef11e2162c08a84150aca046a035c0e100d5081e108822281d3081c07485488a4723e42c5889f0a45018e03480628c3f1f2c45d86d90b5511362c5889f08990bd61c782f48c3b236447a43e18e020f822fac5f511e1176e43485da8b8f05342e388f48a8f2c444778afd088a151a02cc3a3075218ca024c05d00b2016c02446118d7218e2306c8750535182e0f0860986ae0542301c195112d180643982be8bfb22f444b45fb8fc223e22e7c87300a1033647c8215019914ce3e58322860f19141bb42198f960c1a047c8eb04260864047815504ce1732186c0bd061910762c585ce877b0abc20e8150851b068414643b78a660ef40ac408d876e02320bfcb55070a2dc40bf45818b46167c216441990e61602160c8f10cfe1062115c21d058103e60fd81c51632158c5ab822b01f223c227bc29509ed10de5b18436831312dc1a6403b83121114477402d807600b40d4449391e2227c249437586ea23e201cc039062911461578450877f0f1c1df44e786da139a250c4a1077d17d625184288bd703f43bc45e98c1e112a1d9c399089d0dd645488f910ce19f207ac3b301e908b61ba8273045910c668c843088cb11940a845e589821dd22f1c3fd088a158a2e0c8ed01c219722ddc869089d16462c88d088b6f0bac227404596962d5402288f08b5f1fbc2d745b1970208122d6c47906ed16a662683fa8adb0ca421c88f083eb07d460b44738e8611ca0e1c34b038515ae36c87d50c0113de1e8856d03ed06662088c3680c70664031436991e6164c32c836888470ab42b5846f0b590f8627684f6808b108c07c4021804201120fec8bb07c105d60ba81fc8b03) (ReplayFast.packedGroup 6 0x115429c402d91e604940168031035100de01b830a810b042c042431f91fa055a183c8eb0cfe117c3e0831085f3010417c42cb8db213e2119c7e10ced07ee1a082af060d025653981fb16aa2dac47585b1040a0fb404a400595162d8c5398233169610fc47988eb000a03e213fc54d051609fa0f0c8eb0f8219fc22f831111a2078415788bb11d6192c1d4831f0dae0d8c31e42c9855e0b2a078c4ab0591006654588ed003203c21d4c8eb0f8219fc22f83110c150e2644f83a8825b04dc0968388853b23cc25e865b0539109636c85951176173a20ec3ad11f1104e1d0824486d70f741b54147828e23ba188c8eb093e0c42100c4c904010e861d08406804721d40114363878e212c29f83c686bb1f5422840ef8d1a1872076cd091a160d74221836301da03ba141c60f0839002e0bc800a84370e3c11c821b0506097a1c8caa1153e10942b883908597104c0a84289851201342a58044825f04c4165812e89bf13cc26f41418282242226fc4f1055d104e36b831a825f1b44097841289b30ca401e40ef81de241a26acb1109a9029e053815889ab23bc57e844509a9099e1338c6c861f21cc2cf830e81e303c414a40af8fc202ba217cced085d0346068827082cb30ac0b281e889af22fc43986d90b3e0abc41b43918ae60e42267c4c305390f3e0e283ce897f22fc0c5438583da0e12130c28904c112d60e08468806300c418043e9917e0fa21efc10b0a3d01be1ef806e8963206c2a3446584521282163c5ed08c9036e32c80da85870b0c1638906892f13d43a2861a84570f8c11543c391f20f8c1e14483871e068a1bcc7d50b720de2239c1c102e91036675840c83cf30ac27181f503cd114636985ca8867133c687422f845e1422217c22f1a050b8e1718508881b0b8c6814407990e32721fbcc8509d5002e00584d8845b350428741739a8205ca0e0cd410381080e101815081eb0e3c07a409d8dfa0fda006c09d00190186030822c85af101c16b43ff897e23f202fc05f08a10db61b684e887ef1f2c369873687e323cc45b849687d3130c3ba401b8b86006a0c7c8eb0f7a063a051c0a305fd00161e58004871b1cb44d6873085af0e341f482d700dd0fbe60b85c4804b00940da43ed81e20f660dc83cb954215bc54f4297985606641e54267984230cc133416583ea135a042cc170a3d007e5bc816516ed007600f801d052d020e041808502150f2e2d281f502510ee611e85ba87171b6425a436b87de0f621acc8c509860e5a183c8bb03150b3621a8c6c856f2c6426f42b3836a06ba131c5530821038647b82d300d203820e1c28f02421412094cc1f025106762a2838a815f16ac28e40a9815e02a209cc4fd04ad04a624c83b8815302a4138411f86b234641b540e191ee08741f182b681a723545c740059516034c5a58b5516d623c4476800504c603c40dc407391da01cc0708376803702541948c170a3e006c0f441178a3e04fc280829681d71adc25840ab87e20fb4483403f8fae00fa04fc6db066d026e60f843280f30674312405d846610fc1948c2b0a3e03ac0f4403d984210ba014c02911aa23d40ab40298052235447a402980c221cc01488ed08ee08b2014c8bb007a23cc0f78195060e0fd402e811f10e61fbc36a84f70b0220dc03c803d060e23cc1fa81ef032a017427b80010252027c08f85810f961b5443983370fde20dc09c870b00c200a203cc8f700f223e441f84e4805315ac439872b066e02d407f82b3059a16ac23c816f0b2a07943c1802907ee20dc2668145013500f602e811f043e0c1c17b88730fde1b5420688bd0b3e20dc09c81c3007a1fbc45e859f10e61b5441b811f107e139201ec8f9090602ac1a5807907960c4c47b801511e2167c43988bd106e235446988d10f960cdc05a8473076e0ffc08a84ab095223ac0ac83d1022e00f2241c8f90156120a0e1c001033a189203cc21f015620240e1405d80ba018403c83bc8a87018c31243078daa1fbc37e88731176075c3e58306863722f418d42fd8b2a0bf2298c3e3014914ae28887b0884f23d44a381ce87a3053c2e388ee879f07ec1e88afe87932c441e443b98b4a109c1e78c3286330e3c17a83b90a220c6224dc283093514a643a862088db23ac0ac85d108b617642b7846c897f0b941d582390ac90d0e00a858b11f20f8c1a1441b905a02b425f41fb83f6158c20d8687046514165a588f1051e0ff421c8b63087d13d630d86670ce21d0c48444e58f9603fa270c3ef07e60a1226fc5630bee034a26ec8ef0c1e060430b41478cfe051a26ac233087d11ce239811a89a31f2c3c044238f96108a265c8f1095622a416044b58e0208e43e580b4896721cc36c8736809f0c2401c804e894f137447b40d381a6158c20d86870b4d0f2612d8b1908360f4457f85a6838f0f240e34427989e109a208cc4f0ae90fee62783fa86bf10441af4499882230e20f3c1e706bd10ce0f38c38840b2e0c10243fd970614a20f6c1ed16b505e60bc8b58801705e40054095812a10ca0fdc1fb07f907160fd81c481a7034c1fe4463873221d422740f581ea23e21a7c16b093100360068462845b01e41a740f981f208b224ac7f1092901ae03588ea89431f3c2f2416580fa0592247c6f9091d0ea63f085fc82870ce40a141c789b20ea20a1cb4b0792128447e88d5171e050c5ac84d9038e)))) (q (q (q (ReplayFast.packedGroup 6 0x2a647e823911d605b4252824b063101ee009800d0a8223c447e88ef06861f2c43986d911d619fc0ca82eb07c622ec10e838f0abe0ccc0ae815b049a15e430f81870efe056444a8130801b003447e80a905ee106447c400d802601ec47988fd01520c0c18280b511de23e40ae8625049a003403688f111d619fc215407b816a23b403d88f911e223ac0a38036817b104410640b591fa0532057c83f04b102a605a87cb0db202a445d88f911e221cc05788eb0cfe0c3205ac59911dd02a645d88fd00f608e447c814d075623bc2dd88f90fc223c447e814d11de11344128013068623ac33f889f0616116c32a84a507f204242f5407b815201ec47c40a991de23f40a6407d8f961b6447580b50152127c1a9407b91fa00a411740758d1a004c47888eb0f7a06344778219034a01d438087cb07020ef43ac843680eb23c40a588a1117601d40b5889680eb23ac47884ab0f7a03040a58161031a23bc33f81a5043203c447988fd01a201d41ff838f114222ec294807b09be161c36b87ad0c7a04341d7407b91e2052c47e8161071e113c060818d11de086407888f301a223ac33f8013043a1ef425584870a7a0c643358265053e0aac28a800d0a5901d60f788eb00fa01ec03f8121017a086c09a858701b2000403a852c81e322ec475818b0cc20aba068c8f111d605840c688ef0cfe12ac3de87cb11fa21cc36c80d1117603c40b582e5069e0ebc31e40f1829623f4478816100761f2c475818d11de069410c8013043a0e3c07884f1077a1d6421b40f18f9623ac0d288f10cfe22843de84ab090e03c433583150a5600540508352831b23f40a6416191f223c401d814b91d623f40a6801311e223bc33f814b05d60e3c26582430319052e47c88eb11fa053447788f1095619fc21440c191e223b40b088eb11fa1ef447683e109da1f3c47880c102ae0f440a5860d025a09da0a5c289018323f4477814c8063083c116401391ee004c47888a1117623ac25580c10f7a0e7c12880310315030647e88ef029900ee4508232802723f40ab88fd11d623dc0fd88ef04e208e4009827111e207ec01d88f7029622840c7401391e6132c47c860d0abe23dc47588f10cfe12ac3de859f0182004c46288f704e60f020c7c8f711d61ef447881fb11de12ac27f414b83de23ac3de88ef0cfe23f4255807d00f601fc22d8121017a086c0c78135054e0364315815d00ea0ccc0a5857f0b1109c647888f7114223ac47888f7095607ec477867f0f7a21cc36c87cb01a213fa0fdc8fd029900ee47e803b02ad0586475804103f500ee47588f111ee12ac01d88bb11421ef41cf825102c200c40c5416191de150201dc8fd057623e40b0823911e223b447588f7095618343de84ed0b32157c477812d0cfe09c401d42bb91e223ac2a082bb11dd05860b088ef11ee23b447588f10ad60d040d28352857723dc2558550855305ac310417386fe0b8c0b9428991d623c4255855111f108b6283822c806f23ac47788f108ee21cc3e984ed11fa08e433f858b045e1bf436a84590a560aec145825f04ba176c01b41c1881a0702116c22d048a0aa423440c991e2032400c421991d61ef41444173882205cc25a41c182ea070467b833b0839006e60b801a806323ac3de88f109be00c447888a111d612ac33f82af0222086215bc57d0d12127200cca8b169623c4539801911d508be47888eb06ae0bc42308550838308bc1df41758972143411681750382104421882b70b690aa615481c0877f08b420884728753343415b843283eb167c0fa42cd91d60bc41664321894a1242186c8eb02c2157c30a42a986fe1042078c8eb0cfe03c4154866a84e323ac22d8270859b23f40148608856f0eb4673425b84b607b2138c54d04e106760ce8504856b15ec1d08347056d0a961d788368183122c0608604824301f4245846c81a3122c1f240c982420ca2054c0a90e5a032406842938b56152211dc293047609341f540558f960152144c4f3006107d632d811b0d9e106a0d4cc2b0a6e07d2092c3ef04c503b602680ed0f120ad406c40458a9a04940224019852a00640d4427791760ea42df426788021df208bc8eb0512110a00dc1170242006a065c8bb092a032a111c03d0599086e47584ed077d086647587bd09e20c3419041d19856099a096c31d12f6074201dc8eb11ee12ac139827708fe00ec45d812c807723ac25583c702b20a94311803a841b08d42da84691a1a047a051c8ef11f2113c11185bb0145020e5c7817d11ea045c10d83a1048a0dfc28682010b6a08342188d0d0869007600e8083043110d611a811f08d10ea6475867f095907d613181f506c50ade632852e81e303c447540f998f20ea2003c0f9052a3084003412588b6049212dc3c904b60ada218cd13086105ce68881728823344421843fb99da33f21fbcceb09a50fb66108498845b346411642359a3208d21ecc5a907ed0ea61fd83f683f315140fc4363886a104210dc43518dd02fe05f88ea83d707ac0b241198c320d8a06dc21b0231008e1d580228027036c478400d802600320e3c20903cd033e2b381c703cd00c601888ea8183030406741cd8cfe1ef40e6401b9856006a0eec65903b9045e615817d022e059200dc01b02c9073647b84ab039a0f3413b436389b611f213fc48104b205620d4c3d906510496235827e8063) (ReplayFast.packedGroup 6 0x169c36c8041092a1f2c43988f711420a5453a822509560e7c09b8783019a2d8c21f83290b1a07c41ea40dd8026339c10788f91856074421e8245006205d46848d0b0c5e21441b383650992184c06e851f08f20e0c60b410d91de0532066c2e90591005627b81ef0db2010445d849510e622842058029032a18ac0a8847b02ce128c2fa80a10c4a044447c8015042a03341c78313078a16040b48273083612dc26840878db2010445d831f092a21cc47e88f30592130c268808704e6175c477855f090103b647e814c807f110c01f80ec805f110c2548789005e0462085c1590ba209a2037c2d907361014037404596c623cc58888ef15fa01142d381c28213161c14040f38986163a078c239032a0b4c205809300c607bc2fc853508f6077c270862b0c4a084c12f825d006a13f2075c8730db21f2c0ca840b084a173c2cd84e50eea0d4c07984c111da17e444f85f281b708e41c7849b11ee153c09f8501027a06dc06d8785043e1444450838681b3073447b40d59076202441c828c81a7059c13640d191e61f2415b82a08193032447740cb8c1e03542338484819311742f4400b8f7216bc00540c18f961bd436c88730b5e0d5c45d804109f2054413980f709a10076131801d06c501261ab87b9009213ec075860a817b22842e440b58d120cfa056c8f3117a1bd400b87cb0db221cc26184d109f2021c13940a991da1f3c22084bb06e60ae43c781070f2e0cf41a886070b3617b204ac15b0c4a0904000821708ca182a03fc8bb10e61b6406584a10b2a0be203ec3e3049a0b5203ac59f117e1f2c02088730db20d640b482af0549017e1bf80bc80bb167c1ac801703ad01161e48b1111de2bf422285a70a4d00e62bd8037848a00c647e820f02e500661ac801780820aba009c89f0465003647c821d0c260a441f38038801717b41be400591fa103c00288eb11e219840058041055d002e002859f00620034478838911f20ffc0eb400591fa055c475803709be0924009803111fa005c006803719461f84673805d11d6137c53981c5169605e41e7817f00162d8c2ad854109aa08141048afd162223bc222800506be23cc478867f07fe33dc21d807518ca305c094809b0032011402f803d01a60322022cd091a160dec1b380a8806f23c42a088ef06ae23ac33f803100ba0ffc45d8037060e117c1ce807d11e215044778037060e0d5c1ce88eb0cfe011427982030e260f340a7407d808a13cc2c387ad04061b5c389863d05a20eba022c8eb049200de018805d07fe22ec00c86d90f9621cc0fe81d7021e0eba00cc01300ea3194018843b16962d8c53983cf0ab607140bc817f0a8213541028afd162223bc2228017000a23cc00688d5171e00641f685a5182e088c1d0800b04120d7c01e80f911a2234c54588f106ae23ac33f805d07fe33dc47e823900fe0f2c22d8ca3048a091c0ba820103d21f2c237854f08060bd4259851106220d4a00bca73038a2d2c0bc83cf02fe002c5b1855b0a8213541028209001a23c447788d5171e0ff41af88eb09da0d041ab867f006201741ff8cf70026087447e838f047210ec03a8c6511a623440f08c17008a04a404d8ca3002e23ac27688ef11e2234c0f08036802f339c00b805f007a0ca45bb8b790db20d4c4398497057d005e47e838f0472108400b811680bf03e406c405d91e2003447c889f046500c601888fd016a0e3c00688f111d6167c43982e10cc2010417c82af09ae17f41a581a2806323f40ab88fd194601740b580310299017665188f300ba017c6738a73038a2d2c0bc83cf02fe003424a887316220304545804101a233dc5b18013016a087447e838f0db230ac45d807518ca002c47888eb0baa23bc57e867f088a025400281c7052e066401884df055e01f4124849f182e062408985c506f602b407c810b01b3083c297841302e500c66158b6301822a2c4788b4b11e6034453981c502f20f3c0bf8afd012a2c444778445000a066403a8c65052e002c0e384d500ba017c6738cf7016a1b6400688bb11fa23ac0eb863d11aa234c4688595171e0e4400c81d10a6e00c41d080f91a120914110812f06ca05d409e81eb0401030602e88f111d60d0406040d180ba23c447588ed0682030624a83530ad5017600980b5043a23f41c788f111d60b9402a80d111de19fc02e87e1055e059c24f8113065603c4154405d98562d8c478800d016a23f4172831f071e03045458b4b11e623b453981c502f20f3c0bf81ef09ee034457e8095162223bc2228005033201d463282970016071c1ab88eb0cfe13543e5805510e61b6445d88d511a623445c780c903a214dc1d080f900ba23cc45d832b034e068c301405d889e0f440ae815b0e0208f41c5826d066e1cac651819302ce09140d88203048e125c3858b79182e017410081c119ce20242c5880b01b220da078c23d0c4903662f3844881a323f40a640c180aa23ac1a0856b0baa157c157835306aa23ba05ac05f11f100c661581d10a6e0e8407c803080f723cc0f784f70859017e00688f1113e08ca006c01311e223f4475800d071e0bac45d807b016a08e429485990912157c33088eb11e223f447783430cfe0ccc2cf805f0592115424680c10da2046c19085d0818323f4415882d111a0b741db40b580f623ac4788661016a0b3447740b591fa053203dc8f300f5)) (q (ReplayFast.packedGroup 6 0x1e42a1824d04561a1447980e10f1601dc3e5866c804f23f40a6400391fa000c477814c800703bc0014023832a23f411c831f02de0204096821f0a5206dc181830507a6092c312809900e100560ad831f0472183409682eb0fc20d5c22085d102b20614024800b0c4a02640b381cf08f6076c2d988051016054431f812b0405002e1c78239042a006c13281b68007000c011803b11ed000e47e80150472000c47b88f9071e0d5c005802706a6059c25187a7037a087c13a802b05da113a013c8f70006005447c8357001623f40118027071e1f4c11c87ef0abe0aa42f6826f04ea0a1c10a85250c4a00d40b385f1055d009e45d818a804723dc0018015004623e41ab851b008213ec0a8402391fa08e41c782eb053609f413783570016006c0db852d043e059c02083bc802b000c47b84fb11ee228400a8023000615aa011c7a7020500563158003063e005200dc00f042a0bca00ac7d308ee0d5c439831d06a6018439582c706b5000e47e800311de0532001c003002a00ec47b4003804633940a18b8f063e2c44545825b079223b447e801b169605fc2b384450126102c0768afd0b4e06741af81ef032a11ec3158361002a162c47b8347000608e421d85ef1142318c65187e1075a22ec1ba8253182e04a41b6820f004e228418f80bd0202105431a810a804f2d8c63c857b048a009c1718a7500be33dc1d5848905ee028c0b187890ca6209407e8778804f23dc45087bd03c6036405c80bb0732095a011c143171e0c7c5888a8b04b60f2447688fd00362d2c0bf8567088a024c20580ed15fa169c0ce835f03de065423d862b002a162c47b8347000608e421d85ef1142318c65183ff053633dc43987e11176008c63c80c909ce305c094857b048a091c01387e1017a167c26e864e804f2d8c0178a75004e320431780dd03fe131c06d81e8805f23dc3de8333074d006e00a88f711e6174c18f8015000603b447988bf11ee228447e82390fc2167c46888d300360a6c306855f0c5a02d406a401b91e6167c05788f711421f8445f829d0d1a162c12985d102b2106447e82390756122417b83b30c56058c225881f0301005618f844511ee0d1c47e8003047210ec5888a8b04b60f2447685ef1142318c5c7814311f2339c1ff838f002a33dc57e85a703f2159c00d8447169606741af803f005e00c400188f907fe0172018cb6318f2139c651820f1622169c22283c9033a096c0fc856706ae23dc1a38c630062141c122805f0af629d40948225182e1adc37a8108805f23dc017804c807f050c5c7831f088a2a2c1e48b1104b623dc476800311f2005457e85a703f2159c47e801b169606741af81ef088e0ffc67b838f19ce0d1c11c843b012617bc4508c631946102c037829b06c2157c1d8803f11f2000c1ff805c807f2d8c63c84e7041e019401f88ec80cb141c02f8a75044a1ef40f180d9017202ec389825480bf2c442d384450792067412d81f90ace23dc1a38c6311fa328c14a802707da32042d284070c5e091402f40279622111414a85a70792067447b8c630a5e088c00380c5182d006e47b800311f20ffc043401591fa0532001c8fd000623bc0a6400391ee028401d80ef01422e3c18f8b111516096c1e488ed11fa02b45a5817f0ace033c22288f7068e00542f78c631946053457e85a7033a0a5c1b6800319ce083c5a5844511ee0d1c61588a118c6172425f810d14ea0a540e8843d048a070400b88190c5e155c12c84c901820212001cb63003629d447b88a109560e7c3c587bd03c619fc112814d11f20e3c172806704860f5c089819b000602341a48155036a02cc05b802700ca06c40c8862b0c4a09b406c87130bfd006e6738ca3041e111447b834718c60a540e8843d048a070431784c902ca006c062c01f01820312050c8ed11fa02b400a840b06c20a9c06688fd11ee228420588ed03de024c0ca847b0b16028406940cd91fa102c47681ef032a23e406688f7063e23f431588a10b92040445f87cb0b3e0d5c014804102d203cc0a840d386ae00a40208150811b23dc25588f91142019c04684fe819b23f41ab802909ee01040d3815101a6057a046c113011a05c2064c58b11ee219c3dc86c50192082a056c143171e0c7c5888a8b04b607dc2b381e711e623dc21c8b61068e00541e488ed0bde318c6518b4b0ab60a3c14b836d015a23dc1a38143171e0c7c5888a8b04b607dc2b381e718c623cc21c83c916c22d2c2ad828f052e0db447e8445002a23b42f78ca301da2bf42d3843f0652074421e8245048e0334479843916962d842228b110b4e10fc19488bf053a30ac47b88a102ca29d40d282f109560ba40ee84a701090336066858b035a06ac45f88730b3e234c01487e100821b640a888d10bbe130c0d084d0819b23e4673833b05c60332056c4bf021a29d40a98329015a004a086c8f7044a069417882e9024d02b6673820f11ee23cc25f88bf0d1a0a741a38c2b18c6074421e8245038202b440c862f182e09641ef84c881bb23f421783fb0a1a10c411a84690752047a066c33b11fa23dc1a38c63099218bc2068411046a11a408f8d0d07ee07fc63c84c6802b23f40868b8f063e2c44545825b079223b447e88f70126021c5a5817f0ace033c27b834719ee17bc6318ca3088a005407788d111a6053457e85a7033a0a5c1b680dd1622) (ReplayFast.packedGroup 6 0xbac31280950015004e476809300c607bc2a18633047608a413d81c8800f0034003838911f20ffc02e4007801a004c47c83ff19ee000c47e8239071e08741308ce7171e0c7c588802715fa065c4778445066a0e142b38b6311e610ec0a18ca31696007c54584470b4e0114221843f06be008400b8003001a23cc00988f9171e009c673801d003e328c18f8b1115fa065c4778445066a0e142b38a8b008a23f411c838f043a0984223844316962d8c2d3843f02860d7c01085ef07fe0b5c01282a9074a0ec4014800714ea137c124402591761f2c37a887303ae10dc1cb86d903fa13e417e4017802e00941f6402985a606ec0d9854f09de195c31982c305b5009619481b90f961bd443982ca80430ffc67b88f311fa08e421d82d3171e305c17a809b0a9e136400b401f8006009c006801311f20ffc477835700fe23f411c82d305ea0a2c23b8873008202741bc401d87fe23b403f83ff11fa08e41c7821d04c210ec1698c1705ea0d142aa828b003a09d4154401d863e2c4457e819711de111419a83850ace2a24022809b02860d7c47688bb19ee328c16788d111a603ec00e80171a12342c2c88421109a072c141401d951201144768b6311de0d5c2228afd162200f40be8a7506821f3c23b88730db20d4c39b4019891e182a00bcc7904c60ad407c8036801b009c006809311da025c477852d00020092006c02b004e23bc00182d311fa0c7c3e5801d11f208741c789470c5605740ad8873001a0a6c175824d0612014c00b83e3071e0c7c43982d7043a0b4c0ca82d5076a007c46383f30c3e0e5c476803100ee02240f785ac802f23cc45f8481053a005c23a801905d60c9c192801b0a61006624a81f5099e0b22006c00d00ba23f400e88f9071e00ac00682e50c42006419584830bf9005e24082fb014e09fa006c8fd003a23e41c7802b063e21cc0ae862b00060b5c10e8ce718562c440138afd032e23bc222833505a62e3c0a18ca311e62d8c1c2856703ce003418f802711e623f400e88f9071e00ac0ad815d00060b5c10e82d305ca188401481ef002e21cc01388ef08ee0754012401791761b6427b8397065a0cc4195802d034e0c042418457037e064c08e889707ce1454091801700b20a8c02380f70392030c1248020801b33dc24a88bb0db2007c4768a8b03de13dc2d38045169610fc0cc802f0c4231e430f803108f211bc299807306ee0dec02b826b01c600341ec817b007100c636c87cb05f60c74156838c805f1f2c1a782ef02ce0d4c07f401f8db212543e58477025a01842f682fb04620e341a682ac801b30ac0d4832916ee2de400f81b30cde00342118124805321cc01388ef11da11dc0ea802580aa010a00ec02b004e23bc00188fd003a00c401488bf035a0094205836111da0d7402f4025853a23f418f862b02ba056c20c82f7005e23bc0d6803b004a1744126840b0b16227c3e5852108560b0424981590d02120443b887108c615f42258417006a093c3128515007e027a014c03111fa102c00e802711e60d8447688ef11fa00a2012c8ef063e174417b824d0816162c169806d004a185c225867f0732219c23185bb00d6030c0cf84810746039c02c80e502b202ac1ee816f014a023c025402f91de06b4476805f00021bf4017402980aa0d5c0148378807f0d4c3d78236807722fc3e586cd007e0fa41a94031913e08ca012c06d0a2e02fa00ec02711de227c18f8115003a17843158074803b23f4479803b00ca30ac5c7831f1622009c57e819711de111419a81ed169605fc2b3801d11fa00ec00188f3009a05740f782a700c618941dd80010f9600ac013856b0dea1bfc01888fd02ba093410982f30db623cc0ca840b06d60004315889f0be60454477858b0aee10240ec81df05a60fd403e8207004a01b4477858b113e23f425184c109420af43be8893058a0e5405140258b42144c2d180a3035e0dbc0124031892a0de200eca8b008a06645b185a7087e23f401d800311e6102c026815d03de0a9c12680630c4a084c1dd82f30db606541b580010c5617bc44f85f3022a162c20480cf03be1f2c01582d319460fd403e820719ca00c437a86ff182e171400e80f9041e019c2fa875b04ce1682033cc6500ce05dc03d4067810629d405c8517027100c636d806d11e623f4018833701be113c02c832f0b9a0aca032c8bb01d5017e04888ec809b23b4013856b0dfe1bf4477804386ae0de201dc89f046500c628c850b0f6100ae01d804311f200c447688d311a2000c47e802b063e009c47787cb007618ac0268641064500ae015831f004e23bc45f829d0f961c0401f80650d12265c36c88730032177c21b82b100be0cda032c36902b211bc187405f828a0502026c1d300e9010e01388ef007623f4021816701a60e22021c8fd047a189201dc7010f96013436c8003004e1c0447e803111da23bc077823f047a23cc315819303de11ec2a1862502ce00ec02f87cb11a6234445d88ef0b561dd42e881e5099a0b7c14c869f095e0524021858501fe21ca021c0430726112202fc89f046500ee3e58701009a1b64013831f11de18ac3e588bb007501363668337027622ea01fc6cd0c8d00ee2d580c680631c042b5402f91de18ac47e862500d2059c16981ad0d261f4c23b835d098a05442f685f101d219ca015c23d0c4a01a40ad823f05a6))) (q (q (ReplayFast.packedGroup 4 0x2c47c889f0fc2004c049815d00c60d840f78535077618ac0ad8625022a077c1268213044e1454114836b0c7a0b7441f800911de1f3c3ba85ab0a76042a004c019089e028c1dc80f509fa16ac01987150fae097407880090509004e00588f9113e001c45d802711de0d5c00188fd0686003411c88ed0f9e004c1cc80f5083e005c005802711de23e43f088fd0006003400388ed00260e64291889f05fe1f3c0ca88bb063e0d5c0b38097002201dc15c83730eea12c42f6855d02a220944118351002a11c430281070265005e00b862480330e941d8827b04f2035a00bc21f11de0004181800f04521284149855d02a2183c04582c6802b234c45d88ef11a202a2009c8ed11f222ec47e823911de004c47c87e1117623b447e82390816122416787cf113e0654477835705a6059c04b80690022006403b82b906e617b40a8855d06a2008c08383c70ab2056406181150b65004e00983030426003c28a82290c4209942508019036d004e47e86248017001c0ca88bb11fa102c00682390006087416b82eb05360e941d8815d02b609341ed8013000e000c47e800d04720bac0ae815b049a0a6c1c781951176009c47782d30016025c070807100920f0c00683ff11761f84167802711de23f4003840b0472157c14d85030029002e0ae815b049a) (ReplayFast.packedGroup 3 0x89c1148669063620bc0ac85d110de0b9c231883b01a2112c1f484530b41004600488f3063e000c01388ef001a001c1ab81f311da22ec14e800b11f2234405787e1113e23f40ae80930b3e0d0c20581830c4a059c0088077062e0fc43458689084e11ec31585f3042221841508105057216cc2d0400b91fa0574049859f117608e410e82d7071e0ffc175829b0c1a09842af83a50762056c126800b003608a413d827900a20c24044841b06e202c2005c8fd05d6056c126838f0abe0f8c10e809305a6060c296816700d2016c164822b0196194402740099176009c477800311fa001c1a1840b001a08e4169831f032a)) (q (ReplayFast.packedGroup 1 0xce2000c8d5004e23bc00188fd000e0d0c205800d04720c7c1ab88bb001223cc0f9859f11da0a7400588f90fc202bc46888d3002200041818213001e) (ReplayFast.packedGroup 0 0x60004478400391aa23d2000c001000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808048008848000000480000000000000000000044020000010080000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808048008848000000480000000000000000000044020000010080000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808048008848000000480000000000000000000044020000010080000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [43, 52, 77, 86, 90, 175, 178, 207, 210, 215, 219, 231, 234, 243, 251] 0x808048008848000000480000000000000000000044020000010080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
