import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee39c6b877)) (.fork (leaf 0x19a2b44688b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xeddd43a6)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xb7d68236)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x139842)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17627c4e89b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1328b4)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd5da4346)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b66f280)) (leaf 0x1ee3bc73867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x79072)) (.fork (leaf 0x16a2644a893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xfc5f13e0)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc7d8830e)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12fe5827a)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2844f897) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1358ba)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x12789e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x104a07) (leaf 0x145e84286)) (leaf 0x1f63cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 17 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 2 2 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 42 6 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16224447889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf55e3258)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xc0d7a2f2)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x13b8c6)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023e440879)) (.fork (leaf 0x17a2744d895) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x10d613424)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdcdb224a)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x1428d4)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ae27c4b893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1025fd3f8)) (leaf 0x10f1cb))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x122814)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13666527e)) (leaf 0x1be36c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f63cc6d8d3)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11862926c)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xe75c7250)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x110a1f) (leaf 0x14be9028a)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 19 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 23 4 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 38 3 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 29 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(conC h 7 (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15e2444788b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf15db256)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xbcd722e2)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13a8c4)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xde1ac2784b)) (.fork (leaf 0x17627c4d893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10ae0e264)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xd9dac248)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13de744e6)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2744a815) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xff5f73ec)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xcbd9031e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13365f4bc)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba354668c5)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11562326a)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xe45c124e)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x20220438841) (leaf 0x148689510)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 37 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 64 [56, 32, 128] (by decide)),(prev h 43 4 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x7)) (.fork (leaf 0x12e25449883) (leaf 0x14b866))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf95eb25a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xc4581300)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x12be50278)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ba3544e895)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x110619268)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xdf5b736c)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x142e7e284)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xea1941a825)) (.fork (leaf 0x1422644a889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1318b2)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x123816)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x1386694d0)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x11a804)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11c63126e)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xea5cd252)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x13623445883) (leaf 0x14685c)) (leaf 0x1fe3dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 20 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 35 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 7 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 16 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023e4748d9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148860))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12b826)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xb9d6c236)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x12263d272)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x20230440841)) (.fork (leaf 0x1b62744d893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x109e0c264)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xd7da8248)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x141852)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2744c895) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xfe5f525e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc9d8c240)) (leaf 0x15e2ac4582b)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13e84c)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1722dc5a8b3)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11462126a)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x10a13f) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x144858)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 25 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [87, 69, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 4 (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x16228448889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xf75e725a)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xc2d7e23c)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x129e4c276)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1422744681d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x10e615428)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x12681c)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x141e7c284)) (leaf 0x1fe3bc738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13225c4a889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1035ff3fc)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd1d9c244)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1376674cc)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb1d5c2b6)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11a62d26e)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x18a19422843) (leaf 0x129822)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x15226444809) (leaf 0x14ce9228a)) (leaf 0x3e83f07c0f51c83505a074))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 20 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 34 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 41 5 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 23 6 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 38 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 30 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 50, 98] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 44 6 (by decide))⟩,(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd613425843) (leaf 0x12c8a8)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x11d88a)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x125e44274)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xda1ac32863)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x10c611266)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xdbdb024a)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x13ee764ea)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1322240c809)) (.fork (leaf 0x16e27c4c897) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x130830)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xcdd94242)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1346614c0)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba36c6a8d3)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x116e2626c)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xe65c5250)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x14968b514)) (leaf 0x1f23d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 40 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 8 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 37 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x5b036)) (.fork (leaf 0x16625c49883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xfb5ef3dc)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xc658523e)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12de54278)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x2b7))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11161b268)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xe05b9370)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x144e82286)) (leaf 0x1ea3cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1b22844c889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x106605262)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xd4da2342)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13a66d280)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb5d64234)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11e635270)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x12a8a4)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15069928c)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 35 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(inc h 42 4 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(inc h 24 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 10 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 1 5 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee35c5b877)) (.fork (leaf 0x19a2744888d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xee5d53a8)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xb8d6a236)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd219431825) (leaf 0x12163b272)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0xee1cc1b833)) (.fork (leaf 0x13e2744d81b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x10960b264)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x124818)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13be70280)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2744a893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xfcdf23e2)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x120810)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x130e5a27a)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1622bc568ab)) (leaf 0x17e27c4d897)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x113e2026a)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe2dbe24e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x146685286)) (leaf 0x1f63cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 25 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 39 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 36 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 79 [77, 75, 95] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(inc h 42 7 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14224446889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12d82a)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x11e80c)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x128e4a276)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2844e895) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x10de14426)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xdd5b324a)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x14167b284)) (leaf 0x1da3345686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xea1541a815)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x102dfe3fa)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd0d9a244)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x136e664ca)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb0d5a2b2)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13783e)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xe7dc8250)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x15224444809) (leaf 0x14c69128a)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 34 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 38 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15e27c4788b) (leaf 0x149862))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf25dd256)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xbdd742e6)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x125643274)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xea1cc2a853)) (.fork (leaf 0x17627c4d88b) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x133836)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x12589a)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13e6754e8)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x18620c21803)) (.fork (leaf 0x16e2644b893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xffdf83ee)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x121892)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x133e604be)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba36c668cb)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x13683c)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x1288a0)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x148e8a512)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 40 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 43 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x4e01c)) (.fork (leaf 0x16625449883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xfadee25c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x11f80e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12ce52278)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be35c4f897)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x110e1a268)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xdfdb836e)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x143856)) (leaf 0x1f63d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xda1ac1682b)) (.fork (leaf 0x1b22644a889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x105e04262)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xd45a1246)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x1408d0)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xb4d62234)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1388c0)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xeb5cf252)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x14f69728c)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 35 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 24 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 45 4 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2b44680d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf05d9256)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xbbd702de)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x12363f272)) (leaf 0x3b03e0700d91a83204c058)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xda19426845)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10a60d264)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xd8daa248)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13d673282)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44c895) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfedf63ea)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xcad8e240)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x132e5e27c)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee3cc5b8b3)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x114e2226a)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xe3dc024e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x2022043f861) (leaf 0x147e88288)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 32 7 (by decide))⟩,(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 40 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 7 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 64 [63, 48, 128] (by decide)),(inc h 43 3 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x5)) (.fork (leaf 0x1a22c448889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xda14426845) (leaf 0xf85e925a)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xc357f2fc)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13c848)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1348b8)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xdedb624c)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x14267d284)) (leaf 0x3c4770ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xda19416825)) (.fork (leaf 0x1722644b889) (leaf 0x150870))) (.fork (.fork (leaf 0xe214426811) (leaf 0x103e003fe)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd259d338)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x137e684ce)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0xb2d5e2ba)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11b62f26e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xe95cb252)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14d69328a)) (leaf 0x1f23dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 20 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 41 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 23 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 9 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 38 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 44 7 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x110a1f)) (.fork (leaf 0x12223c46889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xf45e1258)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xbfd782ee)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x126e46274)) (leaf 0x1f637c6d89b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xde1ac33863)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10ce12422)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xdc5b124a)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13f6774ec)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19222424809)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x101dfc260)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xced96242)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x134e624c2)) (leaf 0x1be36c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be36c6b8d3)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11762744c)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe6dc6250)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x149e8c516)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 37 7 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 29 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x6704e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xfbdf03de)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xc758723e)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13d8ca)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f636c5d89b)) (.fork (leaf 0x14227c4d897) (leaf 0x2bb))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x111e1c268)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xe0dba372)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x145683286)) (leaf 0x1f63dc79873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1622bc1882f)) (.fork (leaf 0x13e2744d893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x107607262)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xd55a3344)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13ae6e280)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xb6d66234)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11f637270)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xed5d3254)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14785e)) (leaf 0x1fe3dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 42 5 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 10 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 1 7 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15a2744888d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x107147) (leaf 0xee5d5254)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xb8569236)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xd219431845) (leaf 0x1398c2)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1b627c4e89b) (leaf 0x152874))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x108e0a264)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xd65a5348)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b66f4dc)) (leaf 0x1de39c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2744a893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xfcdf225c)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc8589310)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13065927a)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de39c578a7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x63e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11361f26a)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe25bd24e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145e84506)) (leaf 0x1f63cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 39 6 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 36 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 6 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023f4768bd)) (.fork (leaf 0x1a224447889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf5de4258)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xc157b2f4)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x128649276)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2023f44087d)) (.fork (leaf 0x1ba2744d895) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x10de14266)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdcdb2362)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x140e7a284)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x13a2540e815)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x102dfe260)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x122894)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x136e6627e)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3cc738e3)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x118e2a26c)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xe75c738c)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x13224444809) (leaf 0x14be9051e)) (leaf 0x1ea3cc5a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 19 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 34 3 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 38 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 29 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 44 4 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15e27c4888f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf1ddc256)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xbd5732e4)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x124e42274)) (leaf 0x1f63746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xba16c2a853)) (.fork (leaf 0x1b627c4d893) (leaf 0x154878))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10ae0e41a)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x12581a)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x13e675282)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x14620c11803)) (.fork (leaf 0x13e2644b893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xffdf825e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x121812)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x133e6027c)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee39c6b8c7)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x115623444)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x128820)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x20220430841) (leaf 0x148e8a288)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 37 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(inc h 43 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x87)) (.fork (leaf 0x13625449883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12e82c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xc4d82302)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12c651278)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ea3545a895)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x110619430)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdfdb824c)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x142e7e4fa)) (leaf 0x1f63d4798b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xee19c1b827)) (.fork (leaf 0x1722644a889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x105603262)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x123896)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x108a0f) (leaf 0x140850)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xb4561234)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xe619431823) (leaf 0x138840)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xeadce252)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x19623445883) (leaf 0x1468dc)) (leaf 0x1fe3dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 35 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 41 7 (by decide))⟩,(up h 121 [122, 125, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 24 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023e46c8b9)) (.fork (leaf 0x15a2744680d) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12b8a6)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xba56d236)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x122e3e272)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xba15426845)) (.fork (leaf 0x1b62744d88b) (leaf 0x153876))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x109e0c416)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xd85a9248)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x1418d2)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2744c895) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xfedf625e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xca58d240)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13e8cc)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc5a8b3)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x114621440)) (leaf 0x1ea35462895))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xe35bf37c)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1448d8)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a228448889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf7de825a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xc357f23c)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12a64d276)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2844e81d) (leaf 0x15787e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x134838)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12689c)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x141e7c4f6)) (leaf 0x1de39c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1422741081d)) (.fork (leaf 0x1422644b889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x103e00260)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd1d9c336)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x137e6827e)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xb255d2b8)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11ae2e26e)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1298a2)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x19226444809) (leaf 0x14ce92522)) (leaf 0x10f1f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 20 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 34 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 41 5 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 44 6 (by decide))⟩,(bitC h 57 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x11018f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf3de0258)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xbf57723a)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x126645274)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xea1cc32863)) (.fork (leaf 0x17627c4d81b) (leaf 0x15587a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10ce12266)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xdbdb035e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13f677282)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x15222414809)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1308b0)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xce595242)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x134e6227c)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3cc6a8d3)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11762726c)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xe65c5388)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x149e8c288)) (leaf 0x1fa3d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x6604c)) (.fork (leaf 0x16626c49883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xde14427847) (leaf 0xfbdf025c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xc6d8623e)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x13d84a)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11161b434)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xe0dba24c)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x144e82502)) (leaf 0x1ea3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1622b41882d)) (.fork (leaf 0x1b22e44c889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x106e06262)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd55a3246)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13a66d4d8)) (leaf 0x1de39c71867)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb6565234)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11ee36270)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xecdd2254)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x150e9a28c)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 42 4 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 24 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19a2b44888d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xeedd63aa)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xb956b236)) (leaf 0x15a29451825)) (.fork (.fork (leaf 0xea19431845) (leaf 0x121e3c272)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762744d893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x10960b414)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x124898)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13be704de)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12f82e)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x120890)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13165b27a)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x17a2ec568ab)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x113e2043e)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xe2dbe37a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x146685508)) (leaf 0x1e638c69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 25 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 36 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(prev h 42 7 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1a224446889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12d8aa)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x11e88c)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12964b276)) (leaf 0x1f636c6589b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ba2844e895) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x10e615266)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xdd5b3364)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x14167b4f4)) (leaf 0x1e23bc738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ae27c4b817) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1035ff260)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd159b244)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13766727e)) (leaf 0x2023846c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb155b2b4)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xce19431823) (leaf 0x1378be)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xe7dc838e)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x19224444809) (leaf 0x14c691520)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 34 5 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 12 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 41 4 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 23 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 38 5 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15e27c4780f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12c828)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x11d80a)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x125643484)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x20238440861)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1338b6)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xdb5af24a)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x13ee76282)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x12222408809)) (.fork (leaf 0x1ae2644b893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1005f93f0)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xcd593242)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13466127c)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b235c6a8d3)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x10aa13) (leaf 0x1368bc)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0xe5dc4250)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x14968b288)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 37 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x4f01e)) (.fork (leaf 0x1a625449883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xfb5ef25c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11f88e)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12d653278)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x14227c4e89b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x2b5))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x110e1a432)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xe05b924c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x106a0b) (leaf 0x144681286)) (leaf 0x1ea3cc718b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722844c889) (leaf 0x151872))) (.fork (.fork (leaf 0xe615429813) (leaf 0x105e04406)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xd4da2246)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x139e6c280)) (leaf 0x1d239c63867)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb5563234)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11de34270)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x12a824)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x14fe9828c)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 35 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 13 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 42 3 (by decide))⟩,(up h 121 [122, 113, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 24 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 1 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa3ec798db)) (.fork (leaf 0x13e2444788b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf0dda256)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xbc5712e0)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xda19422825) (leaf 0x13a844)) (leaf 0x1101d9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xde19c27847)) (.fork (leaf 0x1b62744d81b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10a60d418)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xd95ab248)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x13de74282)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xff5f725e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xcb58f240)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x13365f27c)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f63cc5d8b3)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x114e22442)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xe3dc037e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x20220438861) (leaf 0x148689288)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 33 0 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 40 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 37 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(inc h 43 4 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x85)) (.fork (leaf 0x340580a012223846010) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf8dea25a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xc3d802fe)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13c8c8)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x17a2d44e895)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10fe18268)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xdf5b724c)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x14267d4f8)) (leaf 0x1ee3d4798b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x15a29416825)) (.fork (leaf 0x1b22644b889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x131832)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xd2d9e33a)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x13866927e)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb355f2bc)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11be3026e)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xe9dcc252)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x14d693524)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 20 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 41 6 (by decide))⟩,(up h 121 [122, 123, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 9 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 44 7 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023f47d8ed)) (.fork (leaf 0x14224447889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xf4de2258)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xc05792f0)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x13b846)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023c440871)) (.fork (leaf 0x1422744d895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x10d613266)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdc5b1360)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x142854)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0xba1340e80d)) (.fork (leaf 0x16e27c4b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1025fd260)) (leaf 0x3943a8670cc1963084504a))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xcf597242)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x13f8ce)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x117e2826c)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xe6dc638a)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x14585a)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 19 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 4 5 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 23 4 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 29 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x6a054)) (.fork (leaf 0x13a2644a893) (leaf 0x14c868))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xfc5f125c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc758730c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12f65727a)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17a2d4568a5)) (.fork (leaf 0x14227c4b88f) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x111e1c436)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12781e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x145683504)) (leaf 0x1f63cc718b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x720dc1a833)) (.fork (leaf 0x13e2744d88b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x10760740c)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xd5da4246)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13ae6e4da)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x11b806)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11fe38270)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0xeddd4254)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x1478de)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 21 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 36 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 42 5 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 24 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0xc9e19a884a85f3186c17c4325867e22641a141d586d607520aacc6d02aa31ba191c88303390c8661f8c410f3a1e7c098431f8eb60a8a18ec7cf119e1f52187c467106d0c365cd8bb0861730240a88c0a8603323c1804309912a0e02183c2e906f905660ac8c988603056464b42ab8a6e146415542fb85a6212a17cc81510550bde26788ad09a103b62a980ed0aa10bce41e8365048d0b6e16d883885e311f421e42e7891a206c39a42e5987e0cbc62042e399060e9c64241599926056464a42df8a3a1e1216ec2970f950b6e3fb851d0b7902062cf859d0241006600c808085b320e42e388cd0b7d0b5e2b288c50acd038e0718130859f210409182ce82f32aac0bc8aac85030a0441f42cf87260e02131c6c50b3e122421e4249849220f210ec21d04c50b0e36e81050dc50ac641c87f90b790aae0a585930a0a1402154c1af02520682153c6410db90a8e37288d30dc50a7e3ef87e305190a6e42087d311c21f3a14cc83500ea06bc05c42978ed61db4090428f896a20d213cc6ed04f10a163a0873d10990a0e13d827d023d0a0612e86d304f31bc4098426f897220d2131c219023d098628c876d0a01097e2b788c30ad1097641f86cf02161b4a12cc27304de047a12bc27704ea047a125c6a10e69091612682530259090e6598cc28327064c586424183262c2a116c193161108960c98b06843f064c582415d82ba288a108c15d1441083e0ae8a1e841b057450e420b82ba286a0b3c167142908260b38a12840f059c508420582ce283a101c167141906160c289f4840306144f941ff830a27c20fec18513dd07ee0c289ec83f3002c4f241f78392263a0fac1c9131907a60e4898a83cf07244c441e1817a25a20cbc19712b1077e0cb8956837306e44a541cd837225220b4c93b039a05a449641db839a24a20ecc833083101fe418807e80a320c40284049905a01220ebc215069107561b681d38a2615b20e8c5710a12155a0e5c4e509ce21320e3cb1f0c862c820c9cb0100022c0a089c1130ab100a641d822f005208da0c8c96112c601e62288079107d06164f4814b13d5059e504851f141505864fb886f13f1057e512853d144d057650b814f143102fe4ea89d3135221ac4d5400b801626fc4e8400b83a202fc0e489910316260c0e3896f032e257c0b0815f02ce06140c8815d0016330465f88ee8017002c47e415d82ba242a0c8c191122906160c2892282cf059c499415f82be250a0b0c19312a102fe0e4818b017a065c0dc89a5134e26544c7897f130225cc4b589591296072c0b48161125624b4493891b017e24620e5c93b039624da0e8c1c9031602f44dd89bd135226ac0e789a1131e26044b4896110c6258a0e7c9ab1352264c4348994839b073448b8137123107360b0891a8397130c41b41c9930a05344c3418b817a071c4b640bd8392072c0c5816902c224f449f8937125624b4493891b017a24620e5c1b9129907260cb895a838f071c0dc8193129d071e0cb895c837325140018946832f254c09c89548327057c0c5894082bf059c0af893082cf06140b38920830b06440c28912832306440c98cbf197a23b20c9c00b11f506460ae89088317057c0b4892e82bf059c0af891e82cf06140b38910830b06140c58cbd197623aa0c5c00b11f106160ae890682d3057c0b0891c82bf059c0af890e82cf059c0b48cbb197223a20b4c00b11ed059e0ae890482c3057c486816102ce32dc65a88e482cf002c479416182ba24020afc15f02c232e465b88e682c3002c47a415f9206057641888fe801720b4478400980122294005415b8012228c00541598012228400541558012227c00541518012225c0054007801222240054005800a2174003414f800a216c003414d800a21640034003800a215c003400180022154001414b8002214c00141398002214400141378002213c0014131906620bc424412d906220b44234121905e20cc422411f905a20c442141198cae001a08ac655000d044632880068217193c00341078c96001a082c649000d0406323800681fb191400340f98c5a000a07ac629000503ce312800281e314cc00340ef8a62001a076c529000d03ae293800681d3149400340e78a46001a072c47b000d038e23c800681af11dc00340d588ea001a069c473000d03462388006819f11bc00340cd88da001a065c46b000d03262108006818f107c00340c587ee000a061c3f5000503061f98002817f0fc400140bd87de000a057c00707da0012051c00707d6001204fc00707d2001204dc00707ce001204ac00707ca0012049c00707c60012048c00307b60002047c00307ae0002046c00907a6002a045c00907a2002a044c009079e002a043c009079a002a042c3c50011020e1dd800880fb0834002406384160012030c2070009017e0ed800080bb0764000405b83ae000202cc1d30001015e07a800480ab03c4002404f81de0012026c0cf000100f604a80048077024c00240398122001201bc08d000900d6045800480630224002402f80c60002016c061000100ae02f800080530174002402780b20012012c02b0001008e0028027000d00860028025000d007e0028023000d0076002801f000d006e002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x83658d820c840f2c6410343df962a08120e3c00707be0f8458981c716450f861f08b3087bf0f7c59f419395c6064a0fecae103f9079e56f81e6843f2b6c0ef400788a2087c0038ad907d62ba2003c00715ed1146561843f955e10f654c843b950610e6539840b94ba082e524820382be28d20fdc9d90399057e1ed815f0416080c4fd89d703f5057e0af8a2887b7270c1cac997135906464938190848724940c841f7848607dc1ed8ca883ef07dc658424384860e541ed8ca6872b07dc657415582aa31ac1ca8c6082ab055463a43e387c631a41ca8c5e87c7055463943d787ae319c1ca8c5c87af0554638424184820f7460342418616304a116c22d07ba3012116c30b1821089611283dd180108961858c0c841f083c11281c7165508961f08b38841f0f7c5a3420d841a083c0e38b28841f0f8459b420d87be2d12103c207041a071c593420d87c22cd2103c3df168508161028207038e2c92103c3e1166508161ef8b408327064c10283eb15e108160038afe83fb09040fe83eb15dd07f60038afc83cf08b40f383eb15d9079e0038afa83bf08940ef83eb15d5077e0038af883b7076c10781b913fe081a0edc15f145907360e6820d040a07f44fe41cd82be28aa0c8c1e707ae06440ef81cd03b60f8a023c40b008e20d221bcc6306da319221acbf317e210d45f882cb17e510d63a2883e87a71d9441b43d18206073a1e6c57107a10f262ba83d2877704e41e443b9827211f41e440db82e2036c1dd83b885f304dc1e6400980120be2219c13905e1098610a883c8297052c1304431906a12cc458826e87871cc445d873886b3067443b81a082b70aec0ad835907850aae3b682aa812f053404b4381870221021bdc37b10810e0e1c18840885f171441c442d8b8620e2215c5bf10710a36146883e885300043184005800a1962213c15b078502e605c8834884b12c441a4423896620d203fc30f00fd077600081dc88431b4c41f441f800610ba0a8c1510ed10a2e145883e85230a4441f4293852620fa20ec14f0a69019609c8064816f02dc41a422f845e20ea019c137006510660a5850082d705ac41c4237846e20ea11ac235107508c6118883a881b1f3c42044098f962102203c7d510810df61be8840880b133c41b4401827210f20ffc4d3106d07a62648836808f011c41d41b983fe07a44ee89df017e20dc4df89c5135e06e41b7c993093a26520f4c9bf03d1089e5e4836f179508861108227023d0ffe52c857914b50fe6176811e879700241e541d38ae2074a073c25f01ce15d409843e387c624e20f4c1e913910b8e1718c8887ef0b8c6434191832225921ebc3d712e90ede0b98171107604b40f683b7046d0fd60a2887102910fce5b9825516e90fc655585d315590fbe5e486f317950fb63ad883687d72b9c0e28ae487d32ae455d8aab155a2a7c4438a9687cf16f441c4233846620ea1b6c36d10790f9641d823710be08ca158c1f105190a76141838484cb07c41d28312848f1bbc375884c817720d405d885f017107e60f88391062507d608181ad0345078641c8465056107160e288390c3220da0e7c1b30339072623284c8831714742b24185820606720b3c29d0de620fa0b0c247107905761748353062502f609b83f8815b2dcc1328b74801705841f2815d02ce065c503818503ea078400580bd031607244f289e7039e07e44ca899313aa274c4b08963015a127c41a41f992d226040fc899513aa25cc25e883683f3263c4bd898d134626dc4df89cc83c307844ce81f9017e26ca0fac1f9017e07d44db89cf0016279a1f2c15f146105865228a4307ca058451943e5832e280c10482110403057c517419784020f940f489cf032e07d44dc43e593c607a44df89c883d3065c4da89b3039e06e60b48998832f05a40f0899e82d307a41f283e7032e06e41f1816887cf06444b343e587ae25da1f1c837126e105c49a400795e6001c57a43e1965a001459743df967608a459e43dd97fe1d745fe439598b20d5c62d42e385c632141ca8c8285c70b8c42043db9946056c65241f79956002465641f583c2268c0fb83d7031625fa0f0c1f507b606440f043db87ae25ea0c8c961032220d403b896287b305cc0a2807300e220fc3a1883482cb059441c43d792e20c3c4b943d5829a04b21e9c4030ab10f46289856a842f000410b81e503b90f3e22485b6866730fc1998c40879b11fc1fe83f887931ad4222843c878f11f423f812081cf15940738568878b21043e588db0fa505b60b6883883af0d940eb437f86fe2102065c837099a032c1dfc4d702610ede41d816f02e205d40968267076e212a03ec83b046e00a418d831300fa015409643bd896e20d21ddc865028d0ee60b880db02910e761ce817502890ede41d834f04d208da17fc099013a047a17ec2ff05fa047a114c2291079032e41b84cd019613221dac24504610ece367883e875b05cc09643a78e0e1c2c098438f828621840a34347868e22441a0438b85de0d021c4c83906f20ddc0b2417f955605fc556437390720b6c28e87f7052e1e12171cc83190a0b8c3f0883e86e315b4456856a86df1c0437d813086cf0e9414642f98ebe0be21a2ca5f14e90cc6555817715590cbe320832d8dce22d4370432b8dae20fa194c7ab06490b3e17482ce85b720e430b845f0b3e0b6a131c43f04c5) (ReplayFast.packedGroup 6 0x8c641d8233111608c22abc2970aad0ed641d835307690ede1db835310750ac607c874310760ac441f455f866e04b43ce855e8ae70b14425456f81f21cd22b3c54f1851159622581308ac7085441e43b7876e20ea03cc78f11861e2203bc07700f10ede11a8041076d0ed641d82150769158606c81408abf000c098455d907607c403e44298c8210a22adc83b00820b2429945578fea1f5a260c4930981141e3058506877f13541df429f83e20a7a299c83b03e20d4c117404f8282013c0a241eb907607ac11b44b78c2212da183c84107220c1a296c35304c90b7642087f705b9134e1c9815c891f26fc05f4463872e0a3221bc83f0fbe14b221ac43709a50f8e21b83e287af10d424742258a6610d41124395886e0f5a185c4350615090e1218462843f13e410f420789f2081a0c8c24303220e54565420d89f2083223ac4f908e9076e12181da8373090c0dc415f8322090c0af41978486065a1f0c24303220f82178c24303220bc2003c191048613e40038b8e83bf064412181de8aab064412183951589080e1218191040502fe1218191017d082e121819104162a82235c00b08d5129e21b84a682ab10dc0aa445d886e11721eec43707b9127e299849e892b14cc24a422d886a08b2120c43517de09022a8c5331835153e2998c1c8a8f124c362872e8a8b0434087811e8a870cc455c40cb906e026c20980ca8a8317742ed813080c30184096452b8e8614aa145c83f00ea0e941454359835e0d6226ec9d509ba274a207c109038307040d141fb8322090c0fd83ff06890fee1278251109502f620783fb017906960e081a48a7f2d7c41e8b81170614de1f98b6716922d4a29acb7d16fe0fcc5a4841a8a6310ac46483e688d302840d783588017090c2348535148e046c298800a8a6b076c005411b823628ca299cc1505de305a121c9f701c227e20c8c191008e090a21ac435107514c60dc81968a5f124c22f84008a53125c20a80bc89b714a43c641e98926125c090410b821603f437340c7880a031c0f444d989b2136c426452d907e07cc295c44f076510ce22f8432859714ac165883a8a571d4c41f4529820e1e121c3c3870709149e081852586aa0d02291c5710a2215ba290c7f50545143e23285c884b7096c096406780f6019a286c34d109513960e084e48a1715c409845078ae615a20e6cc4718920b946188c3482d30d7c1cf8426817f05a405f81cc81732df405bcb5316cd009e05c8027016d046e52c811b14b50a8e13c832d054618fc22d813081df144c3c680ef0ad91416378845b0dc5140e6128c348a03080410840c98316147406444ff95022a22216c39307090e9e5e483a7179503a621680e907cd035619580d50765049e0928127023d13f65d08ba889f729642bd8a5a89f32c3c0f98b1089ef1b9c06786dc835706d40d5884a819303242b644ed97822f5a210c6db0841019e033806489d72f5c5f444e7844612f2272c109033513861b2834889bf30dc623416782ce04b2269c4a707ba056422b820106020842268c5cf0261133e29b853b024103c65448a9e81c720dc23286e30586038c20240eb81e203ac21744cd8206132e1aa8346899320dc26a845b08091316420812909870e5c1be44c188c2100225fc835089e180421244bd82120dac19f44bb835606fc0d044b99072147423287ff07cd12d62fc84b4896f17d425ac5390be112ce1b68342896315142a18120895f07040d342358462223411a4467906a112c26a828e80f301e441a43f985d60fe222ac1e303b90e2e1a9838a81f320ec3a282cb107d03d607a80f90f0907ce0f9883a83af0d4c17081d688a3095441d4443984630ca112cc1917ea089221fcbcf17c110f65d28bbe88772e945dc443996f22e3a20dcb4f16c50f7e5a78b68843f087c1ef440b95622b121f5cab115950f861058a9a87b72a1454d43c1950a2a82101c20314e9057e0af8a50840b28dc52841df82be292a0e3ca371495001e00383eb16f5001e00383e116c9001e0e381df040a001c58b41c7838e2d420efc3c103be114456e43c1872a10fc563439585e210f455942f1841610ec54e420b841610e4543420b8406102c53b420383f6082c53041fb82be080c526415f83f6057c51c41398d82110c09c859508c20bc2131c13908aa098a171c81d0835014e1e0805282d305a423341cd82d227140e683db13b507ee0b481fb072a271a0aac15505c50f8e1f182e288bb055422e44a787c61172252cc3b1899128e61e8c4a894330ec625449f983e30ba24acc1f1859123e5f68240890f2f1c5ee4485978a2f7223fcbc717b511f65e28bda88f72e6c5d9447996de2e1223bcb71170d11d61078b5a83272b440c9447395a6064a238caa9157911be5538abc88db2aa455f446b94fa2a42005c00b14d911a60058a6a88cf27140fd416988ce05a44cd4467932e26c20fbcc9d03ed084664d81f6841332746504201993632820cbc19714a9076e0cb8a528017065c0058a568373076c51d419788ce080410882090372065c502446783b62902231c1db147907de64f81f682b332440ac42e399020b8a22ecc7f05c50fde63e83f688af31ec1fb415598ae05521f1cc5502a90f7662983e287af31441eb424197f60902116cbf904590c2e5fb830b07ba300a185c30b181d0fae5b083e1838e2d32107cb1d041d))) (q (q (ReplayFast.packedGroup 6 0xd6c1a14249821212ba10fc78b11a61e3210ec8390c2e12e20c9c1f303e2064a0fec2b30575079e0ba8ab5159107662c18c24832714ac41f4039851a00e4149417589f2079a0b5c4f9043d059627c81fc82c313e4239414b89f2064a003c4f9000d051e41f87df076505060508834818321043ef86a5081902ee1b58324815b210440d86b9081102ae55c83e907e213fa054c3a50281017e207886709c901761988ab480b7185c28e85c880b33114610844280a730fc620879f058d01465b98b75015a096a00ac015107500660b5883e802b016c41a80150f6a163c41b401580be01740ba883d06a600d402c84d30032105c1a4836d079a0dd400a801704ea0044141805b106a0de435e80511036163c41b40518156000c1dd849d00a2014c05440ab8fea20fc3a183b90eb620da029c053015501fe40d8591096d00de01b80ba80b7006441e805900ba017c1a98349047e0f9200cc01906ea016402f835300920572025c171028d012602a831a806b14f41a34019802e017c00a821d107a00d4122805b00ba058402c833b07ca05d402f805d00b620f401a824502c20cec29e82f30492030400c83d306da0dd400b801105061af413a883f00b2000441a80490096104c41b404b907e1d0c3fa83b90a26074c456831b03b21e7c171878d0cc21f0432f873880931d0c3da87bb02ba1cd407084890296048200cc36d00b2017402f82f5067614f41f285c704ea20fc35e817507a61fd412583cd06ee0de402c805d046610840238011002a000c2ba80490ad6012c28f851d003201fc0b24421854620da17ac01700be005410e424b879a071412f8575054620da060c83d002e017c00a821d0fea0f4c1b6817506ee0de400b801105061af413a883f00b2017402f80150a920cec1f288350e86122c12587370f6a1f0406180c10b8e08cc1e683b90126026c00182f501ce012428f851d038a012c0b2801900fd0eee04d809301ce07140ae80e1079206f40d043b9907e0a0422585bc82d715941404035907a0dd413a883f00b2017c0ae8353063600d43ef87b502ea017c02e8353002a005c10e853d06920db41ba83790d7a00040b5858f106d00d60eb817500be01741a98015002e087429e837500220a0c35e8275107e000401a849f0b420ee41dd8489024203840a543bb907e1d0c1dd87f506920db429e814d0f820bd43c684db0f3e04c420988368777092c2ab83bb088a108201ac05f00ba0d241b681750a7a0dd41bc86bd04ea20fc000816b055617141a4836d0a7a00d441b45c58b4204842608836893f09d441f801700be01741a9834906da05d400a821d0a7a20dc01ac7f5029a0ddc1bc86bd0eb610540c583cd0b7a026c2ba80e70ad6071401a416b906a127c0d78839006e02ec24e816b106e02041c4c415031505ae24f8839106e1d6c30b85c4806b147c0b58035071116861ba80010f8a02042c985a08b8f0d6c08183468773146428e8121107220dc23084c10772127c41a42f586920bd41b684db09d615aa2d0c839093e20d42c7883682eb017402f84bd107905be0ba816f1095163e00b80110906163a2c9c5930b2a04822b9c1c50c1a0aa228dc2d10ae513ce28d8418893f05cc03885a088cf20d424f88a708cd13be27784f3064113e656b81bd15a9065e27c819709d2293a0cbc19714cd13a652c8a5b10fa291a163cc3f058e3102269c0df09a5138e27184e9026104fe43f813e8b8b20dc41c87f908ca15ea2e1c465018d138615782bf056a212a261c84104ae130a17ac2f509c10b3e16788408b831b7446b86de8b7f04b41d68073012f00dc01e8031012d0c8e41d82b703e200a20cfc323033d12be08e84ae882f105c41b45bd84f204c431f86e685770aec425454f835e02840ce449f893e20d20c5c6170315127e22584d5077905260a38865029111c635c875b0e5d11b6238846d15562ab45518a97110e2a52068c42301a2109224ac1af0252069a0d2c10903490f5e1eb849e8483090424f4207848212520f3c1e7040d076e0ed8a6689f3065c534449f8a9e127a185c54f1855083e1858bcf17cd083610684f9041e2d722dbc20d16b115461068b5686170c2c2a8422d97d608b22d5c0a50b55044e0238112893b127441b41bd837a181c41a449b893620da2c7c2830b1d16d60d780a1021212ba260c6a1088e1302065c09501950a6641a82b905310be620a82f88abf1aec26042c78672157a0b4c2c702d108d611a883a840b090c10245b38e86120c39a45318a6220e2203c7f5080d12d61fc8346891b1234306859b0969087610e85b186a60d022d7cbe9045916b635287f90dc516ae053811e8b53011c11745a78d4a21022d1c4db02610fee1fd82368b4304a40d781448b330294032424b8e86092a2cbc3d709290a8615083ef107d163e35e8257107e1d6c2c6c7430e6900c60188035028902ee41a80710175161e5e985838aa22f94185403d807200f40a24037806e00ec0a2450b906a0a3c45383bc89d715d428542a197920a845e5443f89d608b2112c43f0449160641c8a9507e215fe54f8ab48a571f7c29543ad82e20eb22bec5710a2215b22bdc839018e03a40714579807e08ba286c3510a190fa655d83e9152a2a7a2bbc1a310ce066a17bc2f7106d00ce08f82ff00650be629d82f8864f30fc6208333064d150655585411559) (ReplayFast.packedGroup 6 0xf4c26441f78c3e025a0ddc351037607da1e2c841052e0f1218bc5f308750c4e35083168093012418943cb852e13ca1d7c2d5075e0f2a314c2c309a10e8e3ad80c682b70e8c0ad4627877e142a1a7c30d08f909461a780e384a20f92063c0c701c515e613c8579026106de0db82151075025e1d6809702590f163fa83c4836f0dac0848324828b212c0b781b70289189662783dc8c47119413c863f0ffe1ba204bc071012d02f605e812088c3118436e424b88ca1ffc153812081f703ec125457f951215fc2e84621840a0ffc2f2461f82e2187a2ffc5ff187d187e06e838e8c270ba41a445ed956a0592217c5510c250f9e01e812c84d72e0423d40eb87660fc413540cd87ce10bc06680ea857f0afc5eb45c1872604a41be44db88ca1b8a1d0c83d16be0fcc2f640eb8f1a136c0758130845708ac175834083ef0e842e0415982b207da2eacba9186e2ef42ea461d854208920c5c0c3018a062a0c8c095032108b65e9822c8c3316dc5b542118a3a136a100c20104210afe3068bc081630afc05885de89c7275427189d28c2b02fc0e3461396d618365c0854283832ed421d40f781ee07022fec39700ea05122f5cb490bf90f065408a89078217aa304cbc317ad17f61ef854916be106a135ca8105e20ecc27c855484cf05bc13582668033027c04980188ad3104c2b444ff85fe20dc0fd8834841b04a42a7416182c208320a5c14b041911d60b084748413052c23a415982b20822100c159040111ee27f847a8b6b13fc5d7454389fe2eb20edc1db0a85065e0cb854282cb2b3c0b2452b94ca14aa269c5fd108110c621888348087010c41d43bb877620ea03fc49900fd111e08e85b487c31abc223411381c2044a02ec05d09a505ae1f0816a896f12dc620460787260df2301cbd7176a2f022aac55502d5172e2e58c3e8bff1e5462045f1956a0faa21fcbc3087d01762f8805c84cf099c1d641ff976a2ef20c8c837013607fa0bac19102e917f61c88257070517d6244848b0241102e1a283c0863f027c18f43e187c20cc420544b187ba0e54258453190721ffc23286170a3a14c22a4cb7f0a9117c62fa8ab48bab2f4c2f840b9817217522fac3f1152d0f562fa816a866f30fc620832106720cdc1ea431b866e0c6a2fdc30b186d109602384248beb0fdc20545f3969620ec41e8b5f07e610e22f8c22d0acd13663c984d8839f0bfc0e745ed96ce178a2f5c4d306622ad22f3cacd02c91796531852a83d709340f545df82de0512223c4470bbd178e5be854884cf099c0b745e1838e0d122efc5890a5d177638580528b97172c62045db868a2a2a1fbc34507b50c061fb83008bb32d545b345d796fa17562a48ba8886710cc2a44581819203ba269ca8b152a160454f84d28ba72ef42c345d1959205d22e7c34515162a7a2d1c3a1109507f641d821303f9137e05c854881df03bc2d144358942159c26f84348b970cdc19c812c8b8b0fcc5a445c1857e109a21cc41b08710c7e049827908b60c7a179c84104e20bca0becaab02fa2ab22c7c63f0b1d16ce45683cc8863100c26b843081a30ff406845a18b3a106628b841881cf074c098841301cd163e3ce87868af318fc19645598ae214242ac421f8a261e7c10f45538aea100c2a940058f3a0012280ca470a011596095859b035a067205ccb5f107a20ec5a583f30171155e3a184248a03077c280453588c21702258c15507ee12c2280c3ff068910ce5af883d16aa2d9c29a43ab888a10ca0c0caab03022ab20ffc3bf0196104c45a81fe862f1d6c39d428f862e0a3a1c3c3ab070d12de3ca879b109912c60ac83010a0101666188c3500b1115e22b8300895f1d0c35084830eb61cda0fdc6a10eb616ca088c4af022207ea21ac4b7086910e6258843883230444257819088f712c423d430d89620c320afc11102bd0f8608884af07c10bc608884af05e1077e08881de8aab04442578554840704442578202817f044405f4345895e0d12105c4af0222082a235c4af08d5002e257800b14fa2a4a0acc4b702b10c0625b83008a9312c45c94543895e29ea295c4af14f113fe2588b96870721041c1888506f90fee11d823683fb07f41fd44d18b9a134218bc2cb045d020e1898083062d001e25784b102222d7c00344f986622a52272c1f307c9134e55b8a8107b50fae1f581748153036405444b981be02a225bcc8b10023232258cb890d7a2e2a1f4caa507d1060e25886110be105f62e9817d107106060c18181025912be537812b14e1127e41c8a971546150a01ac2ef00690c1e4208271060d0b8e42082e306f5123e18d8871062d11ce1d683f483b330d45e981d88087010c12982308843159c61b4417808e08ba195c28506550eee164857882f70b240bd415d83e205721dac7430db10ece205816a86ff20ec096804107690de60f8839106350dde0f8823682f7010411c411587f215141a041018202045403c4119955605ec5564105820a046403c43758c7e01e408c832c86df08a425e883c8687123c088c36f106d01765458a9f00b903f607e811100f10bd62a88b6a85e70e441748307110a0e0a171c89b06fd041e083863f00f10b1e06e814285670fe41a4410785661ae40838119065a20da15dc2e909990ace083811905660cb441b42b390820ba435e839302560df2149c35305d20d2212dc1030497)) (q (ReplayFast.packedGroup 6 0x127c0a5415f81ee057a2a1cb830a8516d65c185b488f72e0c23d44778b6e11da2f0c5b716d915462a884768ba315445b64165956e05922cccab70ba1076e0ed8a8c8b27076c547400b83b6002a0cbc197151915560cb8a8e8687065c005411182222a2a102c3430409090e1a18242817f02fc102450186ae0db41a440b1816a02c2249c6071081123640d848c87b7007c1ed4401892610020f5c1eb107513f615e84fc87031fd41c04427884e2102101c59d04050eae35a83aa86f71d6c1bd425184a220ea167c46d059d11be0558b4a87e306cc309414b8bce052a167c501029503de05f8242815720f407b80ab0372065c4df80bf0c4211bc547847504160fa45408a8b059e0fc40d789bf017e009412482bb0bc10fc60dc8197137e02fc310846f08ea2a3c1058a81106e01fc42042cf90722a541f8850e841311943ff805a81f707b41f240f7815606e40cb8ac1041211bc31089bf017d02ae2aa8243032e002c07b80ab107a03ec51940ab8b7e2a3c2368475093e02ac1058a9515020b3c03f8836859f00944208a33020612540b182ce88df002c547846c81572a3c55180aa81ef15541218197001628cc560820908de11b454785bf023a06cc07b4555937e02fa237ca951072002c237846d07e22a04546431d87520e4c18e42f1863e15e2075c2f101d509ce44c827307f104be009812e877705342e5438f8246187a075c0eb0aa909ce41d81f1077501ee1b6854080af015c1c7406980d201ec13981330b311526010801b035e0eb4038811d07e913062c984c08a2f210412b84c4865f1a8c197441b8a922d7c20d4199833220fa21bc83f0d4a10da0f0c8390c2e145c0f0459f906e1d6c0e443ab8b3e0eaa165c21502120b2a265c3f90995191e14b8840818b01d41ce40c3818a030c12f463396be20f423b84790b8a15420ccc2c90331107e209841e84231fdc10846138206067a2dfca4707fe0c0a280c20b0bcd1006362840087b7006c01085be844f14041ed4167844e059a23bc47716be2daa0e3c343038d0c0e52785e483bb0c0c61f406d84320772032c06d00c916362b8825e8aaf155c41a4583837e070c425425b86da096a2a5c11d035e068229fc647107514ce2ba841e8a1f2a8c55c41c9906e185c0e444fd859220fc07c86ad0e6903ee1b5821501f5126e10a825a890f1ab42c64461903611c2211c6a1084620fa14fc29f108100b65af85b716d611dc29f830d0a862f04243859709422f5c2d78567186e311c1ee815504020c041ca8c43186a30942c18bd3005a2ef2211c6b90d7a13121d1c8370c1e11941d142c388ca1d6c16140e99072183c23280e8882f0fbc27e437b8d7611821b3c60f0a1d0d2e15b81eb0085066641f8075072e152a016cb5307422ea2012c199004a0ba4420402b849a094c2df40258936009404c802d014a00ac41a883710361ae43ad81fb0e6a20ec07c8366804b066401280a707f1009641b86b91036066424d875b08e21cd411480f905d60bb41fc837b004a14cc41f404b81ba012a0ccc83b0332085441e42cb86a60dac1a54233846e0b2c119428f882e0a3a119c233008e0f942114607852e0a7a18dc6a50d5203920ccc19906a620ea0ccc199068107be0f7831a8adf085441e40bb842a02ea096c17d025915ae10d854085c720043fa82e28a830d4c309412d87e2150441c8003023204b2208c575082215aa297c4130aea097a1d7c1c306d20eba1c0c84110021ffc1c08135107109a623287ff04d111a60948468884f1ae414f41b5836a109a27fc0750c650a6641c80810ff215ea0a0c141053113ce15b856e853f1fd420388cb081100be036802f05920a7a0e0c58303822f52229c2ef0999110627784b6885720043ff82cf10710fae41d821b07d5105e023826e88031104229840080e70e9403940e58c0e2102067c0e5019e10aa1e5c83709061d6c17b40db9076085420b404381b6010a0edc1db14b2065c0dc8a3310f6296a195c32b107d02c615a80b0851f0a3c41a4203811e0f2a02ec20300b904be09784f284a308541284019814600621bdc5ab09fd0c26420830906f50c7618e88408a3f1b14297416782ce2f22203c4071081045e28f81170ad5051e0f981468c97037c1b082648c930db41a4464786a600a2322c3530691056e0d8815a8a97152c41f410b821604c2113c14f044d0cfe2a2833e8c770ab431d883d014a029c1528229042d0fee3fa86e6842f20ec1a98349022a07941fd82168c77029c05283f886cf20fc0f883668c7306f42fc81a0827f037c1d2813f0971059e5e582a102cd010e0d680430b7d152e0f1828c8833145c20c854b0ad9050e41f82b900da0a32039c07302850dde41d835306ed18de10a883c81b704740d680da8c6b14f41a045e1948e28cc1ff85e08c6704a41cb804e8ab318042ac463186da0a4a297c59f0a5d18be0958135053518b6420858b0fee0a6a315c3ef1741017602e85d085cf2f542c1426d81f20b9a134c75b054d099e0b8817304ce09a4136812c8657091c195420b9512127c55280aa80bb0d0c1218a4f0bca2a2c105805d02e9155654b8554896f12dc61f44f985de0ba420644f3801a095c037806489b71d6c26d43eb90760adc29943c190821fd405643458fee11642e441758686090c52785e5038e0d141e08a8105e205d427c83ea87a7) (ReplayFast.packedGroup 6 0x11fc1b687430eb6119c02c83d5158213d4308816503a616f202ccc4f18420e845d48609040e2ed45de822d039a0c5c1074007906a20dc41f83ef173e20f45408007075601645ef84af0e8612342418229189e2b04233883b0456090c0cb866b059e082c2f38633061a2d7c30b851d0fea30c41ff8c211512291c41d8b4b07e60d4c17a834b0c1a14bc2c0832104b619945198ba9038e0a4426f4059907a088c41b8835107e001c1d5861708ca147441d83530696016411586310de2112c26a82df05ae15b41c48641010204842d084190a9a09bc26385ac80b320dc0038617107a088c41a883f075620ec1a9834b0a5e2e7c1218a81032e19ac1058343169611d45af83f308f20c341f78c3107fe30845448a47189e1d0c246848308ce2b0406683210bce28cc0e38355052211fc26f8ba90c12081c322822d176a2ef2003c83f07de0ffc5cf8a810cd62a24121819704160d0c41c8a970c0e0cc454f8161000e13d40f38477061a016441e800705420294053822305d2061202ccbdf054a2d542808c4f18622e7c41f8c2107422ed45d484ed177a16bc21085f300b10a865cf8a810cd62a2412181970416181c1a1816110720cc454b8a9f000e13d40f38477061a20fc61883ff0542001c05380a507f220f4111818485432f7c62782a516aa14042198ba9176a0a82156cb4b0a862d4c1d08ba90c120c142f9843c854b2a04523813f07a9061615682a5042d001e00382e9107a20ec10a83530c6a20d441b8631107204743fa883f0d4a0dd4241831f02ca039c2d9857882cb20d421883dd0a5d001e5cf82431502065c335820b06862a24303816116961544186883d10760fcc54b8a9f106a20dc41c811d066220fc1f78c3107fe308452387430eb6120c233813f02ca17c42a18b5308fe313c003883f106a17e42af84310641001e560818507aa28cc1ef80070bc62eac21e8609045a081c322832101960f74218455f98622e7c6108bb509da137c10385668913122414b43559582132c09f829085cb2ef4172434b899e12cc32082de8457085417486170a3a1fdc1a986310c6a04061c482970b01033630b851d0fee088c1aa800f020606b4229832904560b5c2d584130aca067c06640058c7e040400241e18b3a0782113ca470abd05964d481651069001e4d48835106e26fc00341df823a20ec1d2834a827f26a40ef8834808704741d281ad027e010c14481ea82cb20dc4df84dd044d01862f6806102c9157e51983ff0c251116222855e854312146108bbd0bca0c1432a8bc917960a842ee43058b5e308423f8587040e073202ccc3118422ed41f7848500b101ce61f8053060a05cc03944b184ea09dc2a243dd838a18e2003c4dd000d0c2e613830a85cb08b432240598876165c2c38225094a309402c84b0830b06b40c241cd9842309418581cd07ba115c17282008cdb2ed42428bbd0bca1952335c2430b7d19a62c9849e82f7094c0bd462388ae08020dac38d036908163ad86a10c45046e08d820484d31adc13440898112138616984e0817b07a405e46678876083a2eac1b710790e461c8855c8acf17542b3466588fe182432a411b82360c0a331cbbd0ca2175a0afc0bf0236057a21ac47d09da165c21a4567894a159a172c155094a128c1728c308cab165c2d78645894210842b3c4a7188e08041ee8456841f2f4c107444388863112185c30b1871128e2b384a28bcb2f0c5ec448597821212236cbc117b10d0e1a1846c8017002c236446b88d611b2253cc77094d117663b845c88af31dc22b453798f2129a278cc7908ad13be40d884087830ba41e040ff81fe20fa200c5950801080e0488202896714f425944cb8a6e20f2088c2050221057e0af85e488830c3423f436186c2132a1cfc44109e213ba1a8c84104e21952166c351073e0b340da434589a20d120a1c14307f116d65a580b688c319141d9405188c216d2011c02300420142330c01b003a014221ac5af18f210d232fc9bf02d5030642087f50181197620d8ba88c9b293c32640419076084c12980408cb7176c3034659974218322d1c5e30b6914de30c85368a872d4c28045258bb6102a280c5e10b4510be1f9842e872b0ba429243018602313c1ca428d907e07c41c8828c89eb009456043d590722a5c19883d481db140407644ef89de0c8427a84b68a6f183429b85428caf0cc42bf45eb8662079a265c1f104710e861d085ea87830bbc1e044638a5e15e207fc07508c5003e009800f01fe132a2e8cb530ba119561c8838289630734258465396aa0f7a16fc7f705bd170e41b875b0932183c2e1465190760fcc41e405180a220f2327c46108f5010615e8040858f0ffc30a83f682e305c4163464587fe0fda2d1c54308c32d7c5b3442589321182118c83b06a60ddc11880f9084914ae03f883681f720ec12680fa8a0b0db41a444e98c2214e4073419b838a18440cd42e185c20d9410a8644876f03841c8815c84cf0edc133883a87370e6c2d14205840a179429584e9038d08d628280e68083010411a42918816079c2cc806186620c62013c291004e01820efc837137e13740ef464d8bca046c05f41a7804a069a310c5e70c65184e0e383f686332a541fb43158632223418a460790722a5c1988a9f0bd902fe05f85e50a5613a430a45b781ee16fa167c46b059d052e1a1855508da)))) (q (q (ReplayFast.packedGroup 6 0xa5c060410589ae114429940fd889e155a077c107053502ee2c3862b0175032e051858b019503ae2c285cd0a2a0d9a069c5130f0903462c885f7090204e40c140cf85f20482065c51d0c2e0d12064c0a70b5d030e1b1834d069102ee21e81c0814f07fc2f240919072166c10e4079906e1d6c2644073877e1e6426c83be80d3096415b82ae80c30ba41c140518d721fe426d404b83c220e2001c003107620f408480ba8093042405d404385d20b2a018c6a5080d00b62ba841e805720ec1a9821503da093411b40078122167416e4003907a000c0eb883a8007000c41e800710820ba4262827704ea151441d82150b61001e00388390a3a1fdc41a88370c2e00ac17786b9043a0dd413484db00d20202015c007107220dc30b883509060b6c001883b06a607c441e82150a3a1fdc1d2852d0c6a141402480e1071203240e9820306e60a5c07781210c7a053422c80d10aba0b6445380f900f1001e540866b1512291c41a8331027e001c1ff840b052217c456083f7091a2a5a003c835107a000c00388370056313c3ad86b904862a040cb866b04160d0c5a5847507fe2a24523813f081601842a8883b042a22641748483023a2f7c61883a518422d4c2f0864f005a06f42fc860507b6012c560824509be0ddc02884f3102a01cc4df883509ba0ffc41e8a81148e26a45d48bab1742010c51980eb0be500b641a883d0006047441b8007090600ac44c883b042a00b41218a81032e19ac1058343169611d41ff8a89148e04fc20580610aa22d4c2f0864f189e0ba45ef8c311842137c0288bb5006101ce3368073073e116c1e5402d907607c461f8c4100e60ce43ce879f01260342015c835000e20dc241883d00060ffc08e8bdf18620e946108a810cd62a24121819704160d0c523883b16960854325835308ea28cc28281c70816018401581bd0bf2229c30283db02d22b042ae829101f20b043fa8009189e0d241b4836302de0fd403b8289050e0ef45d08bc9073e2ed4016402b800620ec29680e103e20d4c24783a5009220f410a8505106a18d43258837090604741e480a70fea034c1c58349030e0da41b183db005605a42ae8231058201dc2ef40a7906a000c41d864b0a5a038441e8215000e0d4c31a83c904862a040cb866b04160d0c5a5847507fe2a245238a33038e102c0308551074a07c402483f3106e120c08e833101fa1dac1a4836906c61ae43ad80cb152e089c2f88b530bc2193c08286b910760e2c0878c4f01b20e9454081a9036204ec0c48ac107aa029c12b87c105621cd2053cb4b07be178c5da883b03e22f7c6188c21019e029c061853e820b0f6c0158169020a157411881bf058201dc1ce884a820b20ec1a983a507b60684136855c81fb20d4001883b0c9614b4070883d042a0d4c31a83c903e2123c1d280490a0a20dc24187f501a7087c0688005820a03f400240d1907604c41df814d048a08ca067cc2117be2ed419b8b4b18620f7c2f18c4f014d032e28e87f5074a20d441d83530a5a123c28280e10b1e080c1e480cb09d604c42b6879f0b721072065c835029a098c2ae812101f2122c06840c385820c9a037c48b0911001e00180c3106a001c41c87f70a3a20dc16d861704d21ae403740c3908204a41834079906a0efc09880d3077901be0f082c309b60484034c0cf05f213ac06140079352090c54081970cd6082c1a18331107a000c03c82ef11320ffc5448a4704460bac17685ab03be28cc0e3840b0bda0584174811d1862308441a883b16960fac19181f1056e154400381eb046e2ed41d687f50d7220dc26e84830eb60dd44df817516a6178432780690a7217e430884c909d6039c0898117065101a656080eb0742014424280690a8a066c06581670be613b45d58207189e0b92034c11d074a01a403781710489045e0c4814880f320f40018078819b116c17b40a780a200c203cc11d04460e9441d83eb03e20d4c15b852d091e18d42ae80d9029a01a41ed81bd02261fd4275863f0f3a01e41c5810f04b2085a052c389052d00c624286550cda105c2764007877601ca001c83d00060b8441d400390762e7c1218a81032e19ac105883d107e001c420883707260ba4094837d06360e040538ac10bce0b3c54483ff148e133451981c7052211dc1868c4f07de2ed46188c21106a08541a986310b6218d4086810f014a0a0c0e28617115a2f7c41c82a5079a120c3ad831f16aa16f428080030aea10c421a85cb022e06f40b9803102d9029e29c86111076029629782150c62074c18f857880b3088c13e827b067d001e41e800703ae20ea003c3ff173e20fc41e8a810cd62a24121819704160d0c523883507de20dc00382ef0ed6114c6278a33038e102c0308161014a001c41b883d0446016409487c90f721f0441a876b0eda0f1c3fa883f0d4a1d0c3ad8313088a18ec14b84cf1076059420a8631079a0ee2052cbdf03f612bc40d87c10f7e08a4560844505220a5c267847710760c341a982ad06920f541b6838880b320d441b80070ed61fd441f86a500b2185c1d58297099e0e2420a852f0ef2148c13c832c80b32e7c5408243032e19ac10583ff148e20d441b883d000e114c51981c71512102c030834302c220e41988a97044e17c423b830d023a088c3b5876d078e0bbc3fa883f0d4a0fbc41d8b4b06a6150c5a980350692) (q (ReplayFast.packedGroup 6 0x20ec170821505260d4c1748347021a024c2ea86310c6a074c09a81b3146606e42df8c3118420fcc047846f16be11e41ff8b9f107e2b045ef8a4701ce071430b8a970cd205e42f38bb507de0d3c5a581ed0232165c17f81e7034202dc11380b30bae16bc4d58bbd084212940aa81d9062d024e047883f0d5a0c7a004c5d5016a20f40d98a33037216fc047883b05c230c41a98c2107e611bc5af8479042a20dc41f82ef006a098c11a81d3001220dc2ea883b06a620f41778235006a074c04788e3107e1ab418f8579013620dc2ea883b06a620f41778235006a039c05a883d038a20ec1a982ef042a023c1c5810d04c607b417f854a80130294004809b01460e9c1908b4b023205fa004cac10baa28cc0dc85bf148e023c41f8837107620f4170835305de08d405286690bce05e4471800918620fcc2378479042a1ab45ef81c1012611342008297025a105461f8c410bfe0cdc283879b04a60a140a383e4838320dc2ea883b06a620f417082ef046a28cc0dc85bf18620fcc2378479042a2b045ef8a4701ce13ac30b83710cd205e43b885e7188204b2052c3e1014905fe5cf8ac117be1754523866902f2179c0f38543038104661b4836302fe0462096cb9f107e2d2c07d82f5025a18340f380b702de175c0de83ef087d07b61a9821503ca01b411d83e483831104065820682930954272410189820482036c01503ca01b2065c83f015e026c1d38651173e18242eb85b4816b20dc2ea88390c2e20fc1f0808f0b161ab43ef883b06a620f410a82e10fee147406584f90c6a08d408040b3907e1f7c3a18437029202cc05a8357045d06a60f68238830b089418581a9094a07040c28201046e0c02047c83b011e20dc41e82150a62057e42082e902bd058e51982c6811f20ec04781d71079023e0b1808f0c2220da047c83f07de058c41e8bb5173e20ec1f9846f0baa21043508b5f08f20d3c0478a47057628cc0dc85bf0b26127c618853907fe30845ef8837137e14bc18f86150642196c5a58232811f17540b18539108220fc174883b06a608d40478836836b0b441af81b4846b158c282422d8d420c7a0bec5750ad1059654b8839045a17aa0b1c84105d220ec0be8163107220f410a815f82be05920b1c84102fa08d409a830902c615dc087810d0a2d08d6298883683b32b0441b84e30cbd05f62ea8235107a20ec2e38a33037216fc0bc8b4b01562b045238593093e179c2a883f3042a20fc1f78b9f17be0d4c0eb80fb18622d7c17a8bb50c1a0d3c2768c210b5e09040e68421187e3104252879d03b1052641f86a1029105e654b8280823305e408c817d0a3600aa0d5c24f035508d62ea8841107a20ec10a883f06a60a4c31a836d106e023e3ff86a10c2e1d6c0478234850326fc11641d9825a06240f38201016e0762113cb9f0a8602dc5cf846d0cc5077e30a8226812b02bc04f80950c2e077a064c653041e05d406441b18bae16bc5de84210b0e06c2064c0c9037907fe1f086170eb61a843ff82a304d2133c297415598420b9c28181c102aa080418081ff188506b615d81ad099907662eb84f1177a07640e041b38366040c266800f033e0bac17f40c18a3a162c30b82090eb60b5c20980c084bb162c30b82090eb614bc060422d8b6e291c51983ff0c2a173a103c5af037b165c0de4203977a07ae2368206835b0bbc31640c18ff216ec3144019835a20fc41a87430d4221043ef8019089e0974039c8410d4220d43a1844f106e120c09c811709d6080c28580c10926144c28485a5101e2054039841c835b20fc3508835107620dc3ad84830c6e03340f5835305d2059c318863503a616f20d3c1ad0206069c0fa41fb987e3104190833903f5081e116820684df05d42cb85d7019206f2118c8410b2a1b0420641fb9076085441a814d0892091411841b1836207ea136c2e90b610816102812084d7133c1b8426385de0d22126c545033d081e10381bd8842128c0de41818302118208bc8350e86045a0dec1b1037a188a0acc5fb094a061c0ac84570382308428142379842110a119c2f5057e0732115c5af084206c2005c00b0237046c2c942278a4a17ac18c85988303008c330818083c313b405383ef03c1042e27b810a822f122c08b413b827620da082c4d7020a08ca109c83b056e084a10bc21f000a04c2109c2130b51033641b84d50199083e329865c840b0c3c1534203906a120c313416f87de05ba0e9c3cd115a074a0ffc0530c3a110a0fdc1850a060804621830083d720d4300843083c32e842eb41df89a204c428885c8839b16bc12084a10312073410041d18a06070207ec0fd106905d65da8174839b10840d884f08197024c065410588060412047c09b015e0812003c841011e001a08dc243023619aa0e4c5b701ee19320aacc4902a907066248624837b311c22e41b1988e18920d4cc271869066e5aa85e08313313c29b4187989e129a0c2cc4f07c5060e135848482eb11ec2424173861a12120b8c26b08f905be23d847e822304441f4416d8bb60fa20b4c41b175500ae015837e81d71ffc075406180c22102018c0311081059e3fa842a82cb16c408784d2822f045c41a41498c021d0c0a4415f821a16c20a4c83f089e07442a98280827710540e440cf8272033a082c4130209045e1fe84be8227057c335410796be132a060c8410272) (ReplayFast.packedGroup 6 0x1f141558449079e035c019828e806b002c41d821505de1f0425e8019098a09dc13a85450b6100ce41a85f50e4e1c74320810b0851002e41d83531082085441a86b90092064c00c83a5106e26fc26e813909061d6c0058049106e14c408e801910760b840478841106a20dc24186b90eb6033409c883b03260b841a987f5042a18040828033006a12cc26783750c82034c0984033906a20dc241809510821ae4024875b019a20ec0c982150c020d4c17081050642291c09f83ff135219ac26e89bf023628cc08885310126196c560805d003230c43fa8033012a210402482ab106e14c4523883b06a620d4177876b046a033c0e9872900c900ce1ba813100e615645d082130089002e14f849309e60bbc09b826501b201f408b853b0072096404a88410d72012400c883b06a60a7c177826501c220d43258601079226a45238a3307fe2b0402e809510821ae40248a470236006441d829f05de192c51981c70cd60ffc0b6800b1582179c0b0847717be20d43008c2100de0b8461883f316be2d2c0fd8032812b20dc42085910fea20d440d80ad0ed60342024c049107501164d4883509ba044c1218841008a052c23b8107152e13ec5ef8a3302d6066c5a58c2101910196420883510761ae40c9835305c20474032808f186220d441b84830eb6033442086b9107608541f98a330c020aac1ff8b4b020a0c84610809517421f7c2278279095e045c1da80f3020102564d48835106e13744df8ac100ba090c08985550222179c2e8834302c211dc5ef810704de2d7c05b408f874a210441a883b0d72064c1a980df106a20dc241875b019a21043fa883b042a114c12d81a7038a064410b831080cb0064024883a80b3291c0b1404d83f2013412b40418bb2083c2e285d6805f20ec1ae80e2805b20dc032802d0ae21734017883d0142185c29880eb008a082442081290b120ba425d804100b2075413484ce80ff17044204065805e019442085d5106e14c401682e906a207fc41f4065805a175441b8531005e20f435c822300ca00b42ea85310d7214f412e406586520302022c7f90b16119404a402d9076019441f802f107a088c2ea802d0a7220e402281350c620ba42d886a1021e0434141883705c6019e308852f03a60bc2032c02f00ca0bcc41c40658a5600b2030c5390c22118a022c841005a01fc41b402d805e00b4420820d005e20e401680a1108204d425d883d021e0434141804190820ebc1118135014201841748387071a030c270884a805b20ec41c802f0142026c41e8839005e023c56085d5148e20e401780a107e228cc0dc83ff060619a42f389bf02ca2d2c2e8883d07e60aac41b80670fbe01945cf860d176a052c23b83ef02e214f41708c3106a630843ad87f50d7200b4177876b046a04040e982a316be104405b87710bae3104101402d958217545238839005e02841f88a3303720ffc18186690bce26fc0b28b4b0ba220f41f982ab106e019c3ef8065173e18345da814b08ee0fbc0b880410a7a0b846188c210fea1ae4118829f0e52203c40a80450bae2ef40f585ff066e14bc05e860b0059026e0d7819e811f043408782bd0446028409a82e9075e06d4149828309760d8c157838705f5019601780a1057a0434087853d06a61d6c11187f50d7207c41bb825900d2036c11e82630ad60d24118829f0c5e09cc39480650a520812033c10d021e0d4c15e8223014220fc033837700d212ec11e813304e60d22033c353021a043c15e8223014220fc16681f106ee09640348251049e08f416a884b06920e640a1402f811e002403f8836805b091c1974009801214c441b4009805a002441d883d042a0ba42d8810f021a095c1498353026a0b24017809900ce0e42017c2e9011e20ec2a281ec805b00b404782ab005d00ce17a80b70065024e35c825d018214f4194402f811e1ae43fb858b106e185c3ad8465012a09a40f480c6805b002441e8ac1005e308441d808f08de17545238a3303720ffc18186690bce26fc0b28477106e1fd41708c31042a0d4c0f8817b07e60b245ef8b4b06ee036c2e88255005a0bbc3b5823516be02dc0198c41066e1dc43b7857506f609aa016c5d5148e28cc0dc83ff060619a42f389bf02ca174441d808f08de11dc41b8c3117be109c4078815008a00cc61f8c410bfe0cdc3cd81cb005901164df816516be02da019cbb50b4607840ba8206805f040c41d835b008a0024164808f107a08541a3849b0126003c1b082eb039e08fc0178032812706b40d98838801320ec41e808f107e1f7c17080090126026c3fa80ee81372b042ea80b5107a06cc51981b90b7e291c047883f0fbe20ec1708009012618b433485e702f230c41a98c2107e611bc5af8479042a20dc3568bdf025a30fc6208339013602940a6802b048a028a052cc3f18821e6c2ff8353042a20fc35683210a5e186c30582850eb600c440784b70396091c195814902a1028e07c83e503e6035204dcc41187e0cd41998353042a14f431a832505da0bac0ee836905fe0f940d5819e812700242ea80b5107a06cc51981b90b7e023c41d82e118620d4c6108b5f042a0fcc41b883f05d20a4c318863503a6024c051809b074e0c845a58119176a08445ef8b9f107611bc23c834f0b2e128456085d5148e19a40bc85e703ce150c05b80cb0361028e41b80b5107a))) (q (q (ReplayFast.packedGroup 6 0x1284115806c81030234043808880db02040368186800300040e64033800a00ca047c12900020df2020c0411079022e00285488107082c1678620808b28cc022408181020802016c5450a9d001601680048103115c00084f0802b0054420407d8a42210203cc7f9108101b6000818880cb02444204061884a210202fc4fd1081012e28f8840808f0004261403b8a8e210201bc0811081009e2ce8840804b1ab442040198bae003200ac6a5106e20f40db831f0a72184400a87f5082a163403040158122000400a84910bde17a41e240158d4a184429c81b70a5e025c3ad81b70a72074c0a78003005a152435287f5023a01f418e8015014900365da83ef0ba5002602783e6800300040848129106e003441c87f908ca1ae43ad80090f8a000c025803b0af500260058001025220dc00182e906de00ec2384001804a000c0068839001620ec01387c500020aa409481af0ae60024174839300321ae441b84650eb6011c2418037107a000c01283930016002409482e9107600641a9821500560b243248094808f20ec202873509fa20f4256809a80030d4c24e809d013220dc2cf8261082a02040008114804f20dc006821c804b003441c87f90b361ae441b84990105008641c88370c2e1d6c232826903d204ec14c40158d72206c3ad81af10761cd427e83d90055004618f8052801b20dc00182e9107606bc0108249001a20fc00887f50d4a0c7c2b7853900c218c40e940118022085441e40118d4a01940d78129033a14f429780970c62074a006c83b0d721d6c0068011002900360d78129015217f4010800d00260434012400d804e00340878024804f0e5c094811f04ae04bc0ab8384804b023c0454021907606bc054809d013200841cb80750d721d6c00a804680430094560800b01522a044df80f7032e04a402f85b70416179c1678a47107612745ef83ff013e30c441f8b9f00f2024c00082190aee07d45da853d14661d6c1f780450c2a11dc1a7883d16be132c27685af048202ac036812102762d2c54b83d5016e009c2f9802080f306bc09480a2802b0b2403a8397002e005403c821908aa078c32182950de60fea036c7f506f6190c03640ab8fea1a9418f85190eda0dd4275863106e100865de843b00420612047c025092a023c41d40a9805a0012052c83b057a00aa051c0930109027e41d81d71079026e01b802a812f1d6c2904095906e024c09481af00ba07140be81d30eb620fc356852080a305f42be8050812720f41a9809d01320bf40c68346811f20f410a818f04d902160d08577021a0bfa041c839106e03a41d1406f8016021404188391082167403788368107020c15e883a810702140958837093200b424e81af034212ec2a7810f0a9206ec41e82230386023c035808b07f220ec015835303ca0374128808303f9023e01681c3035e04ac1fa8266811706bc1264085810a002c3fa8840810b1cb4392800b081221043b6876b03d220da03fcbb507de080a010c83f173e0fbc333401f8036007c010809680f320fc12b819880a309e402840738d722102037c26903d1017629e85390339009e540802680af0bac293404b838a183c2bb403b893a12641ac40278bae0604020400b800600b409481af014201bc025883f04e20e5c15c85fd00ea13fc0a0800b0076009a025c2e900ba012c094831b106e059c3ad82a2809720dc3ad82e9000604a418d81bb072620f41118073014220dc02580af013e20f41118837036e13a4318883a8097083423482a9021a043c29e8283053a01e40728085082a030c025800302520e1c02b404b9072012c16d824a80fb0a5c3bc853480f315c412f405d8006017422388390b8611a202ec00300ba20dc297807380060284032883680df01bc00180a1106e01940c88481041a11a429e852e80df000c050883700de019402e807304e209ec13f827d107e15141068481107a088c0b3832903a601e42bc4073907a000c09482e90376088c0398839075e0e1c04782e9000600b4094807310720e1c1d7842d076201fc05086b90446200441b806f00ca06ec1c98481012620dc24080731072000c016812905d210b41d88393071e0e1c2a483af00fe028435c8223100201bc03281bb05a60f4c03e808b016200aa049c2af056a02c403c808b00f9023e061805680fb212c28683630a0a098c1ba84e880e7088c0398103072901ce001806f044620dc232807305d201fc05086b9025210b4400805d00ca120c3ad83cb018e12a4076857c80e712ac1e5406f85d2139c41e4065838a1844154405d8a7a14e410640198032037418a40578252028415484bb09c2160a026c33115022b042f389bf009a132a02ac49d09320682026c1c90afd012641d8b4b07e602ac23c4047824e158408f4045817e291c1ff81de8073065c10583ff060500d608e81a480670494054401980aa015a005c83f057203fa001c003000b20f441a8005090620da002c00b107600640058835006a180407e8047000a20ec10a803307d60fb424340198086006201ac00b107e0e5c002883b042a20dc3ad853102be0574174835304da1ae409e810f09e601341464005800a0aec005403390760ba413684b100fd001601a800b106a180441d821500860ba41a9826d03ae059c00c842306f218d411a810f021a0edc0f88005043e0f2428b81310f6a) (ReplayFast.packedGroup 6 0x240028a81035e00040528a4703b626fc0e48ac101062e7c41e883b07e62d7c10585e7042a002c02286190c1a026c1708c310116308441b8043000d003e41d883d042a0052006c021000620f4004811d035e067400c81a280170084001883d001204740818057001e073a003c01100f100060018021000e20fc01280010012001408e81af0016028403781a10976070c006873b01f220ec10d83530376099c1fa806b005a0794017883c801b1d6c41b400b906e1d6c003883f106e0004012872f092e00ec02480030042001c41f88370002001441e8025078603e408e80310752022c30f802a800f20f441d8215002900060238001001620f41b2836b106e0db403980230a3a001c0c5801c800320ec0018353002e20f400c802100060024009883f000a2a044df80f7032e2b04005883d06d616dc0418b9f04162d7c5238a97009a026c0468017038a0d9441b836d066204740d783d100ba01641d98041001a1c6c0004019813a0062006cbdf1862029c2d78241001a019a00cc0030132063425a4017801620f41b5883706da005c0c58018802f002c41e8365106e0db400b807300461474003801c802f0084004800b000a2a044df80f7032e2b0441e836b0b6e020c10583651862291c5af8013173e20fc54b808d009a026c00b401d80ee03d40258120803300840048005150226fc07b8197001620f41b585b704162d7c5238013173e2a5c0268ac1011a20fc041809b06ca30c400bc021000604740d781a101422f7c5af883d173e20ec5a580b907e602dc05385af048200640334013804e2a5c01080030012001454089bf01ee065c23581af023a031403a800b04520cc4560850f0bce058441e8b5f0c660dac1b2836306d200745a4801f002e2f7c050854f0026043c12c83a5059a02040a24027800620dc03a800b107a008e001802100e60db4002811d035e0dac1b2851d000e062c07a8121006e117c02d817707e9007e0018021035e001408e80750046198423940178042000c0048ac1000a0cc454089bf0b6e03c40f380b701ee065c28785e70c3206bc08e80750b4600cc25c8059076610e40b480a70b5e090400b8bb5003d0076004800b06a60084114883d16be001454089bf01ee065c23583310a1e2b042f381610c660074001883d00ea08a403d82ff03c605ec013401d8042000c1b1801d17be0fcc560800506622a044df80f7032e143c2f3836b0b6e03c40f3861906ca30c408e81af033e0fc419e833b00b20ecc2ec8c21074a027c0f78028803b000c01081af000a047406280a10a9e056c0d0810f0b060b4c0098068802b000c03a80150039006e1a982b2801720ec0018021176a2d7c41e8009000a2a0408e81af158220dc4df875b01ee065c00d82bd05a20b14164805f17be20fc5cf849d00aa0fbc01a81bf038616dc041820b069e179c01c84ed001500e6170803c8037000c010883d0452001408e81af003600e4038806b06a60d2413183f900a600fc1d4861f03ee09140d4403d8b5e30c41938c2100d900e600d8229004f20f400ec003004204740d78005015611ca00dc003107a006c00e802a804320e401c8027008e008201cc21d106d005e61880668027000c0098017024a00b2014cc41176a024c04a8086802b156c0014009802a20dc0018039035e1264002803d107e0e9403a80610eb620ec114805f06a607c401483770516018c004812b078206541a0403d800620fc15c803d107e07c441d403d8516019400181af000a0ae41d28075009e00f441e802a80cb0474032407b81b20bb429640338b4600ca000c00100f90056000801480430004010884080a30004028884080f3000403f4073800201e2036c0010379019e000815880cb00040324031800200c2003c001000d0186000806080bf000402f40538002101a025c001009500ee000803a806f000401b40498002191a023c00100e5009e0008026804b00040124043800223844204039800213ba00cc019107d00ce0b78090803f05a404b400b90762d2c2174001907a20ec1748353042a0d2441e83651862002c0548a81107620f401c8043148e076c1a982e9042a18d4318816715822d7c019883f0d420fbc5da8b9f18422f7c15d8a33037216fc10580830bce0d3c00f80010a3a00cc41f8c3f0b1e011c41b4001800213b4265804513820b0c023401f973e20fc056800b01520e4c0018c2117be20e454b801f009a20dc051822d00a60002023c617011100e641e883b042a150441e836d009220e41988033107e06dc54b8167008e00e2024c033107e20f40db883b042a1ffc41b807b008d00e600580a9150200cc41f883d036e27042db80f1148e20ec00180f700720fbc5da8b9f16be01241a78b4b00ce30c41f98bdf0bda0bd430680a30b5e01b42f882bb00b1019e41e82e11075011e350853900cd00ce41e800300ea0e4c09482e90066011c087808f04ee08842d8883a815b06bc00140ab90760d4c07d40a5823a103a00fc123003d028e1f7860281272ed4049409f80ea07c40bd8472805f03ec01483e5005e07dc127839a80fb169c29781d300f9026e1f7844080332e7c00c406d816e175c5de858707ae17ec2528c2103a201b204bcbbd017502562d181e0812705c40c183ef0cb102465d08bb502e5023641c8a970cad00ce0d78032811308b407340878b2e)) (q (ReplayFast.packedGroup 2 0x28cc00686150a7a003c41f800107aa185c0288003004200240028a81158226fc0d780a5148e20f441d8215001628cc30a83ff00020f541a9800d021e04741b6823500360bac035808502a60fd2000c003004220f441d8b5f00122b040028a81035e02944df8215001601140078b9f0082000c010800f107e) (ReplayFast.packedGroup 1 0x600840048ac107fe00140d78a81014a291c41b89bf107a20ec10a800b06a6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x490088050000000a0000000000004000820004000000820000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x490088050000000a0000000000004000820004000000820000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x490088050000000a0000000000004000820004000000820000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 59, 86, 101, 107, 122, 173, 175, 204, 206, 215, 219, 228, 231, 234] 0x490088050000000a0000000000004000820004000000820000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
    exact (j12.mp hpred)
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
