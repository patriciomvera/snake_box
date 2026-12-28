import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da3346584d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4778e9)) (.fork (leaf 0x1622a452889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xda1ac1682b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d432855) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622bc48831) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1be2844f897) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de37c678cb)) (.fork (leaf 0x1021c437851) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762cc5583b) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ea35462855)) (.fork (leaf 0x14624c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x72064)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c728a9)) (.fork (leaf 0x15629c51883) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xbf57723a)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b43282d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1622b45588d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13625c49883) (leaf 0x133836))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e635c698c3)) (.fork (leaf 0x102a03) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023fc78881)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x124e42274))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb6565234)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3545a875)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b22644a889) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1962ac45883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x19222424809)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x10f1a5) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc6d8623e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3446684d)) (.fork (leaf 0xe21b43582d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1762bc568ab) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1f63746d85b)) (.fork (leaf 0x1a224446889) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722dc4c839) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e22c456831) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e25c4781f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb255d2b8)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61dc39853) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2ac5388f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x17e2dc578a7)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be3646b897)) (.fork (leaf 0x1922a444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1d239c64869)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc357f23c)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de37c688cf)) (.fork (leaf 0xde1ac2782f) (leaf 0x12581a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17a2b45282d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023c440871)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021fc3785f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb212422809) (leaf 0x85)) (.fork (leaf 0x1e62dc59893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c48821) (leaf 0x128649276))) (.fork (.fork (leaf 0xe619431843) (leaf 0xba56d236)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1d439835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622bc56891) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1de39c678c7)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15e2444788b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xca58d240)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da374688cd)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x122894))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1d22c454889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23646a899)) (.fork (leaf 0x16224447889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822e45b839) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ea1d432855) (leaf 0x12a824))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822c456891) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1be27c4d897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1ee3cc738e3)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de33c6584f)) (.fork (leaf 0x1e61d439863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622bc5382f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1f62ec5589b) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15224444809) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x610a212422843084)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e23a473869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13d84a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xc157b2f4)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1de344678cb)) (.fork (leaf 0xe21bc3584f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63cc69873)) (.fork (leaf 0x17a2c45688d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a626c49883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f62f45d89b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e636c69893)) (.fork (leaf 0x1021f43683d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x104147) (leaf 0x2023e460881)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1c22844f899) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb8569236)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21d439855) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ce394718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ba354668c5)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2b44688b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e29c4b837) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e2bc548a7) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc8589310)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3344684d)) (.fork (leaf 0x1da1b435865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762b45588b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f637c6d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x101153) (leaf 0xba15426845)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021e43b869) (leaf 0x12b826))) (.fork (.fork (leaf 0x102145) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239c718c7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xb4561234)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61cc29833) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e29c4782f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1722644b889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x17a2ec568ab)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15623c45883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x18620c21803)) (.fork (leaf 0x1722dc59897) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc4d82302)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a233c4784f)) (.fork (leaf 0x10616f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3646a895)) (.fork (leaf 0x20220430841) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x4f01e)) (.fork (leaf 0x10f1b3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1101a1) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xbd5732e4)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e234467891)) (.fork (leaf 0xea1cc2a835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ce38c51863)) (.fork (leaf 0x14227c4d897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c64859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xda19416825)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de39c6786f)) (.fork (leaf 0x15229c52889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x121812)) (leaf 0x1da344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a23346288d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023c4748d1)) (.fork (leaf 0x1d22a452889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x12223c46889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb615429843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xeadce252))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e22c4568a9) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea39462865)) (.fork (leaf 0x1be2844f81f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be33c6584f)) (.fork (leaf 0xee1d439863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1622bc5588f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762cc4d83b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x18628c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x79072)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c629c51883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xc05792f0)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x124898))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1a625c49883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e635c69853)) (.fork (leaf 0x1021f43a86d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x2023f478881)) (.fork (leaf 0x1762dc598a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de39c718a7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x125643484))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x11b806)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b22844c889) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee3cc5b8b3)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2444688b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2dc53897) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3946686d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc758730c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3346284d)) (.fork (leaf 0xda1ac3284d) (leaf 0x123816))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15e2b45582b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1a228448889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822e45a8a9) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0x104177) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x110a1f)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1be27c4b81f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xb355f2bc)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61cc31853) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17e2bc5388f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1be35c6785f)) (.fork (leaf 0x13225c4a889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1ee39c5b8a7)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3646b897)) (.fork (leaf 0x13623445883) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12620c09803)) (.fork (leaf 0x16a2944a835) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xc3d802fe)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 0 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be3446784f)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1da2f45682d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235462895)) (.fork (leaf 0x2022043f861) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x87)) (.fork (leaf 0x1e62ec59893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844f821) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xbc5712e0)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a233c64851)) (.fork (leaf 0xea1cc32835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc56831) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1a233c668cb)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23646b859)) (.fork (leaf 0x15e27c4888f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x14227c1081f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xcb58f240)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21b435865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee3d479873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be3746d85b)) (.fork (leaf 0x14224446889) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1722dc54839) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae35469853)) (.fork (leaf 0xf21dc39837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1e22c456891) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb155b2b4)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be33c6384f)) (.fork (leaf 0xee1cc31853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1de2c45788f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13583a))) (.fork (.fork (leaf 0x104159) (leaf 0x1da394568a5)) (.fork (leaf 0x1f62ec5583b) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15226444809) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2d452835) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11e88c)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e638c59873)) (.fork (leaf 0x17a2c45682d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16a2644a893) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xda1ac32863)) (.fork (leaf 0x1f62f45d83b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x20238460881)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1822844f891) (leaf 0x13b846))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb956b236)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1d439865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622bc568a9) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ce39471863)) (.fork (leaf 0x1b627c4d893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3946a8c5)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2b44680d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xba1540e815)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x120890)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43582d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1762bc5588b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1b634c6585b)) (.fork (leaf 0x13625449883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xea1942a845)) (.fork (leaf 0x17e2f45d89b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43b839) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x105145) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762d459893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13a844))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xb5563234)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2023846f8d9)) (.fork (leaf 0x1422644a889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1722dc5a8b3)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15626c45883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1322240c809)) (.fork (leaf 0x17e2dc59837) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2b452825) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f88e)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x19e32c6388f)) (.fork (leaf 0x1021c43786d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x10213d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762cc5589b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b23544a855)) (.fork (leaf 0x14622c41803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5d03a)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16629451883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd219431825) (leaf 0x11d80a)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c234466891)) (.fork (leaf 0xf21d432835) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822c457891) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da39471865)) (.fork (leaf 0x1be2844f89b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b859)) (.fork (leaf 0x19e27c4788b) (leaf 0x131832))) (.fork (.fork (leaf 0xc214427811) (leaf 0xea1941a825)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1722a453889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xcd593242)) (leaf 0x1ba3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da344668c5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722a452889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23646a899)) (.fork (leaf 0x19e2bc4780f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722dc5a839) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e234466851)) (.fork (leaf 0xfa1d432835) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1822c4568a9) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1be2844f88f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be33c6588f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12689c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62ec5989b) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x18624c41803) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7506a)) (.fork (leaf 0x16a2cc52835) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c72869)) (.fork (leaf 0x16629c51883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xbfd782ee)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1942682d) (leaf 0x124818))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f636c6585b)) (.fork (leaf 0x16625c49883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2ec5989b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e635c69893)) (.fork (leaf 0x104a07) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2cc51833) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de39c718c7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xb6d66234)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x2023846c8a1)) (.fork (leaf 0x1722844c889) (leaf 0x13683c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2cc53837) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da394668ad)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13466127c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xc758723e)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 93 [94, 89, 77] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1b435865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63d479873)) (.fork (leaf 0x15e2b45588b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x16228448889) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f22e45b839) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b635469893)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb2d5e2ba)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de37c6788f)) (.fork (leaf 0xe618c29833) (leaf 0x12781e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be35c6789f)) (.fork (leaf 0x110197) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1de39c578a7)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c63897)) (.fork (leaf 0x11e23445883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2d452895) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239c54869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda19422825) (leaf 0xc357f2fc)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 5 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be3446788f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17a2b44682d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844f821) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe619431823) (leaf 0xbbd702de)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e2344678c9)) (.fork (leaf 0xea1cc32855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e639471863)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2444788b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xcad8e240)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3446688d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1d22e454889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b23544c859)) (.fork (leaf 0x1a224447889) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x720dc1a833)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae35469893)) (.fork (leaf 0x1ea1d432835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822c456831) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e26c4b81f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb0d5a2b2)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61d439853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17e2c45788f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19224444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2d452895) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x11e80c)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21bc3582f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1da2f4588ad) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x20238440861)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021f42e83d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c460881)) (.fork (leaf 0x1762dc59833) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de39c638a7)) (.fork (leaf 0x14227c4c821) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb8d6a236)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d439835) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ce394718a3)) (.fork (leaf 0x17627c4d893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1da394668c5)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2b44888d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ee2dc53837) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3345686d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x120810)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1b43584d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1762bc558a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12e25449883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb215429845) (leaf 0xda19426845)) (.fork (leaf 0x1f22e45a899) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021e43b859) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x103145) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1762d4598a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1d239c718a7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb4d62234)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x17e2ec578ab)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19623c45883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x12222408809)) (.fork (leaf 0x1722dc4b837) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11f80e)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de33c658c7)) (.fork (leaf 0x10a16f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3546685d)) (.fork (leaf 0x16e2644b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3646a855)) (.fork (leaf 0x12622c41803) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x5b036)) (.fork (leaf 0x1722d4598a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14e29451883) (leaf 0x13c848))) (.fork (.fork (leaf 0xd219431845) (leaf 0xbdd742e6)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c48851)) (.fork (leaf 0x1ea1d439835) (leaf 0x129822))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622bc54831) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x14227c4d88f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646b899)) (.fork (leaf 0x15e27c4788b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc214427849) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45b8b5) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c5786f)) (.fork (leaf 0x1622a453889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x121892)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a23346284d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x122814))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722c454889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235464859)) (.fork (leaf 0x14224447889) (leaf 0x106605262))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45b899) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1942a835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622b454831) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc31853) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622bc5388f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62ec5983b) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x13224444809) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2102202402803004)) (.fork (leaf 0x1722d452835) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1c62cc51883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xc0d7a2f2)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x10616d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1da2b45582d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16626c49883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021f43685d) (leaf 0x12c828))) (.fork (.fork (leaf 0x101147) (leaf 0x2023e478881)) (.fork (leaf 0x1762dc59893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1822844f899) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xb7d68236)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21d439865) (leaf 0x128820))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63cc5d8b3)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2444688b) (leaf 0x130830))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2dc4b837) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3945686d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc7d8830e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a3144684d)) (.fork (leaf 0xda1ac3282d) (leaf 0x123896))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1762b4558a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a22c448889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x20230440841)) (.fork (leaf 0x1822e45a899) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635469893)) (.fork (leaf 0x106a0b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2d459893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1be27c4781f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11a804)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61cc31833) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1422644b889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1622bc568ab)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be35c69897)) (.fork (leaf 0x13623c45883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x14620c11803)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xc4581300)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de3446784f)) (.fork (leaf 0x10416f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x10f195) (leaf 0x134838))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235462855)) (.fork (leaf 0x20220438861) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd214424809) (leaf 0x4e01c)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xbcd722e2)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d439865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822c4578a9) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ba36c668cb)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7a0d416825)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2bc53827) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xcbd9031e)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3446688d)) (.fork (leaf 0xe21b43584d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63d4798e3)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ba36c6985b)) (.fork (leaf 0x16224446889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe615429813) (leaf 0xea1cc1a833)) (.fork (leaf 0x1f22e45b899) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1dc39837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622b448831) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1be27c4d81f) (leaf 0x139842))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb1d5c2b6)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e61dc39863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622bc4782f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1358ba))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19226444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2d44a835) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f23a473869)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xc2d7e23c)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233c6384f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e634c59873)) (.fork (leaf 0x17a2b45288d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2ec5989b) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021fc3b83f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5)) (.fork (leaf 0x16e2cc51833) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c22844f891) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xb9d6c236)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1d439855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822c4578ad) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e6394718c3)) (.fork (leaf 0x17627c4d88b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1be35c678c7)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0x13e2444788b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xea1541a815)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e2bc538a3) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xc9d8c240)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762bc5582b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f636c6985b)) (.fork (leaf 0x16625449883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xda1ac2684b)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e43a869) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x10c145) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10915f) (leaf 0xb5d64234)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023846f8a1)) (.fork (leaf 0x1722644a889) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x17a2ec5a8b3)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19626c45883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x15222414809)) (.fork (leaf 0x16e2cc53897) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc658523e)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1021c437869) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16e27c4c897) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62ec598ab) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3746a855)) (.fork (leaf 0x18622c41803) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x6a054)) (.fork (leaf 0x16a2cc52895) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c728c9)) (.fork (leaf 0x1c629451883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xea19431845) (leaf 0x11d88a)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c234466851)) (.fork (leaf 0xf21d42a835) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e22c457891) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea39471865)) (.fork (leaf 0x14227c4b88f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1be36c6b8d3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c4c859)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722dc5a899) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de33c5786f)) (.fork (leaf 0x1d22a453889) (leaf 0x140850))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xcdd94242)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4640f644c18d061a2423d44bf957a088c0cc8214897b17c432f44bb8316086225cc7cd11b112de4708b7311bd12d6537888911b112c63078476895f1c5425244ab90ba2dc443044a9956e01ec11180b6894f25d44bb8290894b21b4433829c893f0c2c46c8a6e893b13ac43688208937124455d447b91d211ea24cc37f06ca125618883130509124e22f88c908f723b414e42c185820a1223bc5f112ee1722238c66916a6198a237c0d901b60a4a234c88711160a42231c3af12e62b02230c39911d2238a22fcabf118a097c464445d86120c14142445b956e0e14186c07101650bde187830d05090bd617a82f70525114e79f8f4e86370c6c6cd444f86363662226c31b1b2d111e18d8d94888b0c6c6c942b5856a32ca220c2b5196110fe15a8cae887b0ad46564433856a32aa16ac2d51949109e16a8ca2884b0b5465043fd85aa327a1fcc2d519390b6616c8c8687b30b6464243cd85b2320a1e4c2d919010ee616c8c7e85ff0bfc61643a785fe30aa1d2c2ff18510e8e17f8c2685af0b5c60742e185c22ffa1cdc2e117f90bae1758bf0858f0bac5f742b997c20ae41638bd2872b0ae45e74295955e0a5208ecab302390e2e53787cf13590d5e1bb836486a319a459f8666869f17ac333432d8cda175431f432b8b5a16bc568432595821ed44df898c86431ed44df87e6863b033c55c431b9b1e00046c842fb80e201a216fc15b0c810b6663d82a718f90b5664c85f719350afe6448afb19150ade65a8615196d0ad665382ab1951002e618800b05fa0bfc63182b5183e30b461e800b18ca310c62642b598aa314c60a8af3182d002e18d831d05fe30bc17e8c2105f6304c1708c0505be0adc15f82d505b20ad40058f4d1e962e52005c00b17450ad615a8bb085b30b645dd42d585aa2f2215fc2bf17b10ade15b8be885bf0b7c5fb431d9862310218dcc4318a10ae615c8bbd053e2efa15cc2b917810bfe61182a918490bf616b82fb18210b5e17e82ff05ae0b1c15c8be317ca2f745e88bd3179a2f040988bbe85ff0bac5f942fd85c2300217dc2fb05d60b7c5fa42fb85c2300a175cbeb00062fb2170cbf9054a2fea16fc2b705ae2f9a15bc2bf056e2f5a15fc2d5057e2f1a16ac2d905aa2ee216cc2d905be3d2c7a48b9285bf002c5d042d9856a2eba16bc2b7058e2f5215bc2bf056e2f1215fc2d5057e2eda16ac2d505ae3d247a38b9085af002c5cf42d5856a2eb2163c2b705722f0a15bc2bf056e2ed215fc2bf058e3d1c7a28b8e858f002c5ce42bf856a2eaa15cc2b717660ae415f8f431e822e2a15fc00b17310ae615a8ba6856f0adc15c8f451e862e3215cc00b17350ade5d482b595662e92005caaf172d00260048b3700150ace0048b3500150ac60048b3300150abe0048b3100150ab60048b2b0015001e0048b17001500160028ae1000d0aae0028adf000d0aa60028add000d000e0028adb000d00060008ad900050a9e0008ad700050a960008ad500050a7e0008ad300050a7655a8ab115990a4e5598aaf15950a465588ab515910a165578ab3158d09ee0058aad001109de0058aab001109d60058aa9001109ce0058aa3001109c6501800a84df2804005426d92be002a135c95d0015099e3f2800684cb1f8c00342638fc2001a130c7df000d097e3ee800684b71f6c00342578fb2001a12ac7d7000d09263ea800684871e7c001423f8f32000a11ec797000508ee30580068453182400342098c0a001a103c603000d080e3008006840317fc00341ff8bfa001a0fec5fb000d07e62fc800683d7170c00141e38ace001a0f0c565000d077e2b0800683bb157c00341db8aba001a0ecc55b000d075e2ac800683ab155c00341d38aaa001a0e8c5290005073629380028397148c00141b58a42000a0d9c51d000506c628d8002835f145c00341ad8a2a001a0cdc513000d06262888006830f143c00341858a1a001a0c0c50b000d05d6284800682db141c00341678a0a001a0b1c4e10005057626f800282a71374001414789b6000a0a1c4d7000504f626a80028263134c001412f800e1344002412d800e133c002412b800e13340024129800e132c0024127800e13240024125800e131c00241238006131400041218006130c0004117800613040004115800612fc0004113800612f40004111800612ec0004101801212e400540fb801212dc00540f9801212d400540f78962002207ac49b0011039e220800881cb10fc00440cb874a0022064c3a30011031e15c8004818b0ad400240c18566001205fc2b1000902ee1578004815f0aac00240ad84ee0002055c2730001026e1388000813309bc000409784d6000204ac2670011024e1328008812304bc002408f825a0012046c1290009022e0928004811303ec000407f81f20002036c0f70001019e07a800080cb026c002406381320012030c0970009017e04a800480bb0244002405b811a001202cc08b0009015e044800480ab019c000404580ca0002020c061000100fe02f8004807b0174002403b80b60012019c059000900a602a8004804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2ae2392c2a50a55168e2d18ab88b33166455c45a18b422ae22cdc59b15711c663ad8abc8b3b167455c47178eaa2af2389c75115791c4600484b28e1f19cc4ee863c879b2ddc41043a59582278c527860085d70f341d28c7118e631a46338c43156e03846298c59188e30c417543a5874a310c6238c3105d51c360c5870b849a086a384ce510b8e394a383cabd0ea62d6c3ab42c985920b3c1424705854612d2381c383125e0d9a380c7cf09691bfe54983628dfb339c33a8ce889a3134456046fb875a0a12068c0d11571138e14f87ed09fe138a37ccab701be02d21a7c66d069d1bde238865d0ce20a7237ac90312122b42379c40715851af635e8bde8a27144c78946f18a263c421d2c3a518bd1ab63568c0a8d531aa460c46ef957e1ee449d88c48d4b065c35246ed837e2bf40e146eb957e0e0c3dc88cc85f337fc17c8e008d4b0a9418486a48dd339444778e528dcf11741bd836a8dcb35d41288d728dc7351c6958d228dc337fc4378e008dbf1dfc3a846dd8ae61d4236dc7630ea51b6614683308da7125423246cd851a2afa34bc4a50d2e0a72364ca4914862b421ffc407163e0ffa362cac1051a121c1ef46c391d6239c56846c1886204e420546bf89d22072128c783157a094455d42fd957a089c10842d9827e084216bc10f0bd906160c281ad10350b561a188ef157d0afe14f84e2856b224c447829080170afc35f82b505aa0b8464b82d9001630c416b8c391886312a005cc4305fa3134630800b18f11afe15b8cc0857f334c66886bf057e330a35fc2e11926109c22083d9856e32fa170c3d90d7e0e9463082e105fa313a35fcc77074a31746298c5518ea31a457a8c66874b0b846218c4a85d70ae461a42e185720b5c61d42b9874a1afc36082e105d61af415c46c18d5a303235fc6a918351af65ed850317b91aee6c080071b051ae66dd80051b791ade6e487ef1b951ac63588ab91d020e6474146b19d02256474146af8d5e2b0477189e71dc91abe77184191dc9144e2898f0f149e3c32289cac10a250e9e79782b31e610bfe79b80091e710bf616b8c3f05fe1aa417e8c1e85af0e9c35786ad05ad1abe3548c1c8d5b301c55b807d18111aae6d687d11b5d1aa660a8087182d1a9e6fc8e0d1c1e37fc7008df3164a37aa352c07300d11a8e15482928d431edc46646998bd6199234bc7b310491a5649c893715a10fb676383ed1d9107962fb808703c91a4e331865d035e0a72348cabf0cd22df4465468f958226345b6898e8d172ae40ec81e10b351a1e181871709bd19a64618abe8cbb197c0fe866286071c6438d84a486030c0c18082928caf28c45be8a3883db07b455d4655949e2b02329cab90ae6080e3bf859883f307e410186608ca30e4c1b3464d831a063c142464b9496259c51d46498f9e238a323caef038119160f881090385190e23f81f5037d18ce11b80b68c5f063c034462783e2063407f81c28c4b2b0420b83ab07bd188e1db83b505091886208841d159d182e4ac8ab88c132afc3dc892f1122292c3024607957216740ea85988c0b231455f460388e60ea4232460193122b022ffc8e30ab22362045c1e503d2022c2fec1f3052517ee03d80b28bf33b1c4e18ec88beb241c485829c8be711ec46545ef8cfa2b422f6c1bd15d6070220cc419158517a6561840716461002231c4630801179655d845908a207922f0c68d0d122b42265c8a90995177e3f882908bbb271c56845cd8be20a42289cf0d1e1e144c5298abe8b8f23fc47c829c8b8b175c4c945c3938a272c56845c189e628c2016c02d156d14ee4a7853a8b7f33b468145bd9a6e07dc69c45bb83620a422dcc60f097916de4a689288b5f29bc45085ad8f9a16964718b4311b9034e0698ab88b2f2af4308875a8b23233455f458193f6158a2bdc7cf13ee134a108c2111579159e23e81c087e70fcc56745658c2e17442e4453b8f1e14ea2b1cac307fe2cb4201456187fe2b0a2afc1d303b6167a2aecef7055e3be22adcb11042115660ec84d48aaf3b1c76489d113a60a72290c7cf14de148206acab904b203522aac0d51571154e14e87b3119915464a484b6819f2ae457880ce8a9f28d45b38a3a8a9b0d9c5938362810f021c2a68ab88a97388c71c45499d1a0ab474745459e321512284c5091e4515162848f20866f0cdc55f4543937a26ec568453f8c1e17c4262453b951a2a7a29ac5350b3d14de1308265103514d659d85a08a5311e43dc8abe851f0a3c294452d951e29ac3c28a9e8a531ef456045278c76080c31c4525935e2e244d9450f94de143a291c5d70539148627988d88a3f1f0c470451d8d36172219bc335163a0cda28dc6110ee2145e33786668a2b19bc3398ad08a273c342448f0e8a23218c59f88608a1f1f3c46c450d903a2dd440d450b91f62b42284cf1d05623c7a283c6b50d660a42279c8a309e514163aa8b670eb507460e8829089e7228414844e18cbe2d5c33044df90d221ac56844dd8c722d5c31b44db94ca29b456844d98f92216226bc3e3163a0f9226ac2670539134e42d8b7510b113463dc8a4b1311084e1098abc8927124c55f44cf894e0e2a107c20f157913363bf87548997229c148410f821e17745604087810e2aea10cc219157913261d7838a85830b1416044c789d619c432044c5854e1a842e785c88987294451941199576) (ReplayFast.packedGroup 6 0x6a4142411b82361da20bcc17902fa0a4a423c07b066121061d9883f88e6119241ec06f096512265278489158120ee4b38463082a2b0241cc031029600aa41bc56b0e490e261c4893b157d20ce16882d3050920c603d8abe905f25bc4b88290905b25bc413c7c90f111e9655f892f0c091e8e55e86110ec61cfa3d0cea91d71113674e8e7908991e7e72a8e668f3b38b4723479b9c5a39023ccce051c351e5e1d18dee8f2b376c6f746bb9bb637d235bc6bb0d6d1e4e69e8d528ea334f46ac4497892e349a372cd111a4d1b6e6888d2c886710cc68142b7856e337a35cccc719bd1abe15b8cd88d57331c66c45658aba1e9472b455d8a3a1e8c721451d8a3a1e84717451d888a1e7c70e4445884a1b94703442587461ae46f843a38a3a0e8c21284451b4914763558ddc874714741d1879d1ad51476251879b1aa9128e25087991a7d128624b87971a51125e24b87951a25125e21987931a0910ce1fc843319dd0fe615b83f919b50bee152801305ee0bea15bc3b9056e33220a6c149157a053436d439d92aa0e72034c2a500e2068c0344453957a18743bf856f0ea110de30d896b054e17c42e9851c87430a9c4b886b30ac90e7e1d0839e823f125c08f4395894610da1a6c4a306990a66250829885730ae462c83950d5e31ba1dcc2b90772114c62d45138aba144a35ec6bd0a251ea62ae87a890271af43d448119d8a3b52407cec31da920367628ed290133b0c76948079d463ad2401cea31d65200673886a88ffb393c73147f99c9a398a3f3ce4f1cc11f967268e608fc7388c71d47e19c4a38e23efcdfb1c211f766fe8e108fb737f470947d9888e379a18dcd5f06351f5e6b0831a8fab34cc6a447d39a6a352a3e8cd0b1a39002e0058cfa8f83002c67c42b98f820ae461b47c19866312217fcf2705fd110679282fe884f3c9c79543d99e4a3caa170c2e119c50e6e1708ce080170b840058ce485d70e6c66542e18f820f64220842705d60b8464a47c18736333a3dec39b19990bfe79482fe8a133c6c28445139e16144a3d4cf090a251bc678386f08f4f3c14378455d9dc2157235ecedf0ab91ac676d86bc8d5b3b6435646a99cfe1aa2227ce7d089d152673d85490d623a1a2a4c5491d251e9671f87a39c561e8670c879f9c061b966f686b98d563762223cdab088d10fe6d4843e887b369c21e46b79b461092355c4450d6e1ae46d086ab1b611ae635c8dbe8d6f1adc6e6431b9ae20c6a1fecd6f07f90f266b683c88d7735a41d144458f3a111435d8d670dca35da35dc6bb1b091e766a8879b9a761e6669287979a1e1e56680879399d610ce66b83f9856e33121dccc6d07290ade35782b708660fe46468c6b07710ade15b8cb88d5f315c229cc3318890b1e5e682c6874f2f2c16342ff88a60bfc1d38f3485ff0bfc79e445388a61abc1d38f328d5f0bfc79d455d8aba3bd43578eea8abb157477f46bd8d7a3bcc3578ee88d7b157477e46ad8d5a3bc43578ee68d5b157477d46a98d521ac474546a98a923a5a227c44f0d623a22227c5491d29113622686b11d0911362a48e90888f111c22686ab1b71113635c8dc6888f1adc6ea443f887e111c3558db6888f1ae46e2443f8d6e374a21ec43d087e1aac6da443f8d72370a21ec6b71ba11096212843d0d5636ca21ec6b91b81109635b8dce86370c6c21286e51afd109635d8d8c87fb113c1fe86e51af90ff635d8d8a879311341e486e51af50f2635d8d888747111c1d186e51af10e8e35d8d8687370e6c21f82eb192210921cdc2b719790e561ca843d07fa0f246474395856e32ea163c3a30d521ab41cd82c7072a1af21d7c3af12da2b023c8ceed13f23bba2f7c8eb11ce17bc23d449189221922045c08b157518be15280850c5d03f61538145023603f23c6c0010fea1f2c3d2471b957a04fc17e46eb86f61baa36ec37b157e292c375452b854a14bc29546998cda1a62323c2a500de01a2305cabd0efe1b721ccc6470732182a323c90d06d114ee152808500d114de55e8a930db914b60f881090c8e191225dc1a1049a053c10d44b3854a18ba004c0090a7512c6004852c895b2af411184ba864300141904477854e11da20dc2a709610f361308265079a14da1ffc3ff15850df62168009072212ca10acabd04222c0c10a42b386fa0acc20d84ac8ad314cc154871b121215a2067c0cf01a5157e2af8ab889af135c560453f92ee14fa282c50515790276154809c8f17001c3ca433186622afa3c4c0010f491e1e1578a068f07262c56042b185622a123bec0050fcd1dee15984ac8ef302dc55b47578eae2af23a9c75315791dd615485688edf232c55f476d918e2afa08ec5f7023909e600082788ed7232455f451980061462156c2ad12c90f7e1ef8ac08ed30a9c07e432f865e2afa199c333157d0cd619a8abe86730ce455f460d855618323adc2a500d102c60588ab6816702cc55b40b5816a2ada05cc0b9156d00ae14f802a87cf0f9c56043dd87ba2b021f1c3e315810f861f08ac087cb0f945604443855e110a203c407158510062008ac2880b1014561440388062b0a2e4c2a70b91079e0f38aba83d307a455d4269800e09a23acc40915851d564c68ac08e97263c560474793222b023a1c2b315311d060048a9e8e7f1d6455e4733930e2b02066c0cd15711cc610a8abc842f085c55e459f8b3e))) (q (q (ReplayFast.packedGroup 6 0xbaa15bc2c7074e0ada170c3a705c114761638a05074e14747204425874e281416384248f2f0b1c1d38a050f2d125e1d382c7092d12861d382c7094115761638a05074e1572222c2c7074e28142228e1a961f0b1c1d386ae961b0b1c1d384a31aa510ce1d382c708650fe61d382c707f10ee61d382c707710ae61d382c705711f4600587d090271e4440945138f22144a3d4c7910f511ac63c886b0900f28344034803941a200a227ca07089d1aa65038e730d512c165068e9e8f772834750428f8f760a3c55f46df8dbe2af2581c14f02a20a1257fc5bd1a892bee4fc856095eb1f2c508476b8eda2da43b54af3912a225c1484a8794962a1a578c0bf05252bbe3208b4d0c752bae561843102961582572cab706fe00c40594ae38a0227dc42c4ae1957e01ec243832e842b2af4111821495bf043c2ed81c295bb259c43b874a8f7f0a743df85fe955f20bc557829095b72af40a4824b042d2b663db829c95af2af4126873095ab0b1c1d383f90dfa16fa569c7f7159b251449444ef80f601f430244e5956e02d457580b8857f13bc27282be880b2b0c20f8139080929e603a81f30385086608682188847121c53c42198072108c0af41a78d3e2aec0d3824b04312b2e55e87170e7e15bc2834ac985f237cc6eb8dde956314243d3854515612b1e3f487ed05212b161118214956b01ec55b4aaf9582292c3d786008f8325544a2854c80170e9c3e08ab519aa2acc557800a956b0e6c0054ab382fe330a506cac31d320ebc74d43a79912043c64542c7858e13b41d34a05940a283455f4a07940e2ada558cf2d05fd2abe17582e0927b24f455f4aad8ae213ec45e4aab90be19742524aa98ae213ec15f4aa798d20384633425b84b626d2552c37b06dd2a8e0d9813d05212a862b685710521028605480a106612a7e0278a9a953b097c12488e2953700bc015417582ea066c2cd459f8b3e05b42cc4043805a010c01549b98f9e26e24f2c9e508312a664f185db09b9106620c8ac0952f1f2c14845a98cda17ac330425b84b626b2233c46708c9169e2d485a715a127560ed89d4952b2b0c09f8a8d882e10024c7c4a5131e0a724fdc4a513f52a1e4b38a3493b7276c412432d94de299a11dc86d047501a60428068810319b42ea832d16721902035c08100d52a16245864700de071c0df4a83881a2b3a4d3cabd0496269a540c66d05391f0e46c87c311c6076414e4a7f8cde198a53ecec1102225fc7688eb71d7529e603d8a4883b7076c0e9859a8573310c15c4a7789da02ca539c3a709da0b1a538c4a5103d29ae6ef8df294d31de401d80b282ff339c0bf8ce894cf11ec2d284b70f8e150414e4a618a8e0a4252ec5eb136a08a43334a5791da150446f4a559d563aea14bcabf0f762abc14b4a5399ce1a046744a4f80de1bb2524c10d0375290e23a8464944b036c55c45f59ca217d472941e383b2074c3b541dd83c607743b540ed81da0a4a511c10d07c9077e2c881df0c0928463d58788832f06540cb828493d7020c04e485d90ba2dbc42f423b89d627ac40f41ff83fe08ec2924a0f99ce19ec6744a0d9b3a0a3c6cf4a079cea0e2473b4a059b3a1eec6cf4a0391c6076446c4a018f72264a4ffc5cb0b9127ee14e86970f66276e59c882293af140455c49d58d161daa221c5d913821cca077cc6918ce03ae07580ef0525060e0c18442939b392472e406b80d61d6a4e5cac3059624524e2cabd04a6269e0a4820e9097014442542a3854609e23e1c7c311c6098c4314997894a0a743e1886293230dec1b2498f8f6a20820c3c639030e18fa4c6c9e30939262e5a5863a93133abc75f8ece930f0e4c1b1498185aa0a4a4bfc8130d6214243d383d90a8a11020d6c181035a166a173c2e705de0d8a4bec4ed0a1925ee1268ab892f30da4590836492e73454695485190a22b0a40fc81f16d220824b6c5310e492596274863c92c714042bd49618a66233a4afc4e90521257623d829d0f86238a4acc60104121d1a273c4e7057d253e2d18b430b39252e3dc8947903a06244124553957e124c23d85330aa524f623d829d0f661dba495cac3027e248e56184170bd11b0620b86c0922b2454561491f8a8e1c9248ecac30292158248bc4f50cc6066c2ce4915829210c42b04911885210343ac421f957a087c1208730921f2afc14e847b0a661dba32ac47d07c9122e2458654921b2ae412680cc913f2b0443b889e92172afc52f86ee92131d8c2cb475d8ec622fc3ae490793f2100a3d8c7b10f19240e0f38aff03d123ee14888d7057d23de0d581a9106523c63b186110eb91226239848881e71ad445f88bd0a0d03c607980f1159d187e30f813f0e251d5e3898b590ead235e30e861b0521233630f8400919704ec14248c995822b442a189db0ea9231e4f886730cc523163b987850a85230e303859d035a21da460c24b043522fe30c8617052122f627482be915700bc2fd489f95821d1c3a587b50bb20a72130c74b04c21802449c96912d60a42441c7ad0f1122060a487630c2a1c6243fc41510a1214e4b4885290fb068407e4879850a193407e4877937e270414e45398a7214aa439c449091121c6128824b0ead21a623c8489891228ca42ac2c31071214e3d7878c90a3100458287588df70eac37d45fb956e08c42fd484f8ee61d84282484b805e04dc01548498356) (ReplayFast.packedGroup 6 0x129434b84eb103d304e24381ba9823122c52681ba875f0ebc561466589f21992605c5eb0cee199a5c2cac3083e04fc20048b5916a2e14605465d8a021dfc32e487b9bfe21ec7004c0f8b7a35025cec187173a18fa45ac8b9116a1cca606c7f709fe2162605c8b9116a1802604c9ad170a26ba603c01500221252602c8ed03a6237a601cecb1d9a17e475387a097d33b1c76489d317d130065258b2897ff190459ccb390c7d2ff6094812d12792fee52b895c97f31d843b38ad0905713e433886628d2720ac3494bf797e20b5a58aca930d3e2c522ccc5470b312fd654985071651096e12d8a8093d701d44f54bf39586107c09f85e897e307d40f78ace80b7020c02d4bef8a7a14aa392c8b90e492fb64528a3097d71ecc480876e900f359411b8d6285c3201c1708b0919b90b861708cf49613339c6748b0919a92fa6763876b1d912f9e183899097cb2b042ed87b917c71ccc5c2860097c3088409f870c97bf122c525833497bb16ac2d8829c97b727e42b040938376024c0de4bd980f608c45ebc1bb16172c2c0dc4bd586de0e041ba8ace96e324bc49a8b71017e0cc2186cab7061a0a125e9c7f309cd2a7e0a08a9e97a32b043c18b6b0e952de62b5856f0521236e46c8b7911b502764aa836280af017402f805701392f3e0a4821a979b392475f8e5d175e277a5e5ccd50d55156e55e822704272af42ad82129793228425c4bc7973e23ce3748e588a1723cc2854bc58cda175c31f4bc3929225541b34bc188f60a743e388e2976b2af4111821095b32b04525887715ba2d942eb8ad88fa71f4c6978d22918b2b045268600918724bc44889289007088c0cc821a8b7327dc2dc48019572231446147bb90021eea354c6a90f7510f6354880287930f2421e439b873633d2403c2e119ed1eee3dd880696fb1eec75844478a923954735443f887e28142238de8963b10fc6f24b05887e378a2a4c5491609113e737844e85bf13b416f4237846e2ada2ecc1270bb12b7656e8ac0955f2abc56048c1844605244604aad91222ed2423cabf090e211a309c61315590866118821895eb1fa457a47b192d21ec2484c909157920b6450882c941b1a742988836909f213c55e48399496259c51942c5858a20e243fcac3058621fa204c9f90811274655b837b09510bee00682fa826f013409b489d913a2c72180c875060221ec506488f89d22df23b5c3f713a11d5e3b58abe8b9f1d5c55e45c98d36173c30b85c890a7223c42946b98f7a1ae25dfcab9010603425deca6f14752eee4aa894506d12ee65288a36976f1a7c5194bb595262d7a5d9c88914de2a1a5d8c41508012ebe736844e975b140432f45d98bb22b025d5c88b0a8e12da5d4cab7006202e22ecc8770bb21e0a332c6710cc92e9e02780d28bc7178c4ff43b187620ecc1424ba587260dba5d1cab9049a0e4c0684ae79572034457380d2973720044014137826e2a6a574cb9b0dd22afa02dcab901a22ba42aa405780ae016c0df4295851e0a525d0ce59173f2c1473485488e2f007c00b871704a2022c0418aba9207240c55d405f80be01940df405d80ba01840df4a818ce22a025cec229053927ae00f801d002e17f44f54b9b9ca20d247294b259bfe2c94700479f8f3e11322efc7f30bbd2e6655c894d0b312e5e55c824d01a103160628292972b34ac6a04b93890e01ec0e243b9956e310c1dc49898f7626220bec03502fa057a4f5c46f13d517f60f885fc97230c1c23c846496b717ac4fb866116b61992455cab706f622ac55b4b8f9582175c3004b8d913222741484b7f82a20034162803116fd2a0e2098a829717062c32145358a6a2ae2325ca6f0c952dfe015828496fb184c2714b57846e088c266c4cd15790fce7638ec907da0fca593c4a7164d20c655b892f106127461fa829313a22d5a4efc7bb1d5d1d963b289df0e852dee03d860896ef15dc2ba829086672afc14583328f4b01ec03e87a496eb021c46c4b71926a24bc19a4b63957a15dc5b14aed821e1cca19cc94511b10cce55f833915da0cca07fc69f01fd2d8e08a811116c62af25a6cb4d15812d4e4db8b5313612db602480ce96cb2b045258967169903fe07f8aba83c72afc0f1852a80fb01f455b4b638ec622fc3a94b5f8d3e294451e4b4d8f062d343a340ff81fe07c42f64b5d806e13925abc00305392d563e6878896a325142bd4b4b82062d2611881ba968b1fc44414b3f957a1a7c3b18706966f08dc0dd4b35870a0cc2599c25915752cc64fb838a8c9325143244b2f8c221332595c57315712ca64b38b2794de28f2512c573144a2ada591c0790669016618e8059019907460ae824303a12c863708e08963f0dec1858978928f20944a3826305392c762b6891e94ff1ddc53f408d837602340df4b198a02167258bc0dd01be2b3a58ac77f11e11b1656084150d890ee615c83b9154e314a589c45d13212c462b7861909fa22f254bc9f7097a2a5c2694a7d88f20cc2539c0cf06a61392266c57309992836155829c940f0a3c56387888f231e4453e46af874e33545398c430d5e1bf42df497f8f2225fa35ec7910d7920065038800889b2834503844c8d5b1e443564549940e15223dec3a70f791ade50286b687470e9c50282c7074637d221eca050879128e1d382c70946356221fca05087d1f6650287d887370e9c1cd42eb874e)) (q (ReplayFast.packedGroup 6 0x128c1e44cf790ee26da10bcabd0442085a67ac37b08ba25e2678c86d09f22192172c2e517f9292611489ae92af11d4524478f8f1e255a655c5bf0db5325e15d86508f2704ac6554497892e16f43c94c1f8bde11c257cc4fb0cbd11b6358846c8f23151c29a45698ad2137a378ce0b192d168e1bf82e28a8b13d42d1446d8a261ab428486f1084e151417f43e795820f9c57c83e08843307c3c84239884211b41c082390ef533be58b831c90471ecc433882290f721ec35b46a39d8e3b242ab83f707ea1a8a676c00517b910e60878600826726fc3e289b6823704cc08d411f84b2033208ec439023e0472607cc0f157533ae5be8ebe843b087410d487b998e1e4a3d3cdff1c0221ec3d3476b93a61daa590cb21192d33966f98cda99c72aec2de8d4099c3356c1fe49c39d8e270c76441c1821a070266fccf11925336e7048c9699b30cac43b4cd78d5616fa669c19d033e0a12668cb0507921132667c1c70385333665b8ec895ef06f457b81be999716fc68b4cc9997211325d6c77f1759331e2df86e4998b1bc42a24cc19bc237ca65fce45197b382464b8e308c0b292c3024cbb9c8a2e8265ccd5707912ac65d7880913be3afc76786b115610ec61d88a42996f0fd41fb82928efb11ec4cb829d094a2dbc3d9877c996b1ee452581de99673b1c4e18ec8996319b42eb863c858b013416240ed84d203a407644af8ad614e208dc1a902350c0e18184ae97a7088c3864a0d89e22f4a176c2ed153510ee2a38a0c873f14e4148439d85f2375a123c24715810b965a0855281cf0e043bd40cb81ee039c17280cb086a0e741cf843a8f331e543cc4caf8f562d52656c5c3120a1df2655c12508f615042a84ca992aa1c0a653c8ed0ead2ede5288bb6994b11bc0674ca38a9a1d5a3a0c7810e81328610089b694c7298c51d4c9f8a0216e21f1c3e315812fee4a98bfa993b0d3c14e84f50ded326e3e385a4993317543204c858f7219a2641c08712d930c666a8c3086e70e3c1b9836698ff2fc40f64c31961e30c2413c7af104d31962a388da980322246004c318dfa16fa4abc9570e8118163dc860498072b043db8c648d0313d414e467b8cf61a0414e4b3d8f5e20b2502c24503de17dc04381ec8ed3040c3b4416d82da066c331487585520a72233c48d08cd1e5e3cb8798900f27244e78ad08fc3217c59e8862813b251404e47a790ea0a722b2ceb71d76300a2a4c7a70a8911366418c850fc10e9e6418c7f18621522163cc83186231fc403844d140a0b1c1d385651ccd1e4664287908d5f30c463f86ae95ab31fc6188ad48f33320c3cc43a398fe30c440383a2894730c463f84a28fc7320c3f1454b9906152a15bcc31056d14766418c3118fe201c28e4797986231fc3cb4497986231fc24b44a1986231fc250455d990631fc61888070ab92c3e6188b0e961b30c463f8b0c886730c463f843287f330c41fc42b998620ae22dfcc7f0b7d1f4663f87d0801731fc0058d0b1a3d142664285088a8b32142a24c979906387a64acc7f1a11324e63f8d069923320c71046878f9e26da257c687095e137a4d9c5eb138226ca222c1050ed1091e086847507bd038e12380e3177d109663f8c83186210943cc8b2508892ac664287a91561323e2de8d2098233044646ca4b00f62afa2e9c5d311891d463a883c8982729345db40c7820e304a062cab9129a2c62031c0c701220a4a01fc063007e0312645c3d107aa0cc2644c8911771321e0868c12964b2c946f54c859e2a29ec78b4c839c2a320c70a888d1c2d320e55f830b1c2d320669886e2891311cc2458489171228da08dc105023531fe67e819319fd31f6561841f10a12bfe55d8d231a5e2bfa0c9c19315752bf61bf836487c70f9c57e83e298f717f4376403d807a0a4a63ccebb1cb2307a63bc77f159531d6447850698e7277c75f4c718fea1fdc1484c65958226fc3a348cb8282232a296c52d18c931be3c986b698db041426b4c6b8df62c0c2004c658bfa0a4c03c81c298c72b044df8b4c98c31f1442f426584aa09945a941a78d3e2af409a8227034d317e68685bd1a2a2e520e0c47503813176126813f044e086a62dc10d18b5099e1d484751445095e12b826716a5316e1188a7898b3064c5b389a698af1f1c5a982670b4931461c98366989f0e4c1b54c4d98622ae462a8aa707f1312e4f2840298932b0c1d4887e988f0a445c68788988b0c541b14c41820e03f21dccc31077130fe68b8d2b181d30f6280895310c930ee5828df694472b0420b8a2298730dec1b4469d821a2f6234dc69b0d3a0a4261bc10b037930d637d875898672afc1b38363127622942c84c2f95860ea449546138fe6184a616c13f16e7107c20149b580fa01ec3b649b393662dcc4da4c2b821e04343004c29828a052c24a4c27871a0dd41b34c25828204ec24a4c23957a1a7c3834c21879235046ab43019bfe0c047004c1f973e3aaa10bc18b042d307608283de8a93201c2a483a7140a0b1c2b28e6a8793201c1e446b7900e1ada1fec80707f91f5e40387d68637201c18d4425900e10923cbc8070f2d111640384448cc308043304c1b8df610542054c19809a00aa60bc9530e0126265288889146925fe16584310ac51f866ef8df90d4e1f6c71087e11c6a1f947248b9b1cba20245d7898912fd130e44884c2982b2a4c44d8a308d2f) (ReplayFast.packedGroup 6 0xa4252ccac10ba231c2498cac1126222b46ca48c9958223244f08ac1119229643004d958a862d326c9c0bf0bf9364662f8cc31b05363e6c18d1915fe317c5b6416582ca09a266cc9bb137a33625b9c13916e5363611b80b29b1711ec6c4c4eb1035361e14c83189b0b064455d4b959a2a2e5465c4d838d721bf466f4d81846e02c26bfc4a716a90246560810b0bda02441f249ff95723294057c0af01760bca02dcab901b2016a401c1f11005179e2f389fe9aef18542b04d3b88622bac5af856095632ac47634d039572052c0a28d03050907160e28ab699df0e4c1b14c1b8502306c5afc1450509200e08585ec85bb014442a41c5838a2aea16dc053072621bc17942ad8292094c40141c5838a22241568ac113c60b741d7845509a217445258a93051e207459482db1a521ad44a28ab90bbe15cc46142dd855a2b040e282cb11120a3c218875905ba20764f18a4b125e2a4c59486b50d66177c40e8d3b09d2128a156c2cb08620ea41568c290ac10ab61d48191038a0b2c2188a4308ce123c3ac8413081a0ab4549857312921fac46142ad957209641c9805319dd07161658431038a11546148560838b2aec165836307262ae44aa8889051e06441568a27143e2a3c5448a1314ae07141d4844915822d344bc89d910ee26f44f182db12761bac45a84eb06561344277881b0d86043c16b8b37035e35ea0e2c2ad14262a245478a1f144e0b2c1b1838d07222224218875916be0644147847508ce104c20683d315062fc411681c509de24ec4bc4b5f8c1e10c4165875907262b044f284d10ba2222455c895514ae0a3c2b0861513b235d45af8d769af71dcc0fb878a96bf2eac2b5884f0d850ab6165836307262ae45af860f03220e341c88431055a0e4c4448ab912aa29bc52b828f1496259c60089e30d6a1acc6bb8d74855b2b0423a8d7a83371a342f0819b035e1b0c1564d7d882610341e98bf10bd935ee2b087590c2a104c20683d317e217b46bcc69f0ec635ba6bbc2cb08621d6416e8ac7047535d65e085c590ee17125afc19105960d8c1c98ab912aa222414783af075211245608a4b16ca29bc59489e312f22d7c52b84d115b20b6c49d86eb021e13ac27788e710362cdc0dd8181035e1d0c11888010e7a2bba6b9c97515e935c651b8b8914652efe55c80d9177d35be3a98b470e7d35066a083fc9a4b2c146924197832e2f3a644ca93191135b655b8c43189935ae70687e29ad31ee41234d678f7220726b2cdeb0dc21e625ccc37f06c90dd61ba838f06d11be61ba86f8884f109c561467f88f619fc36149d785a20eac200448393ae2e62213c2c31709039e24180e685ff109c17f4b6f91be2dbc46e4d63952616da69fc4a51a7d242e3f78400916b297c48586eb0daa22d26a3c19105a6351c4194d6183222e424b1c95312c5357e52f8ca69abb1f3c4a98ae29ab7348c1e44d5987fa10fa399c5010c0d16663bf861b11ae2de42cc45a38072168a330c73304521982653c533194d355e34581db0ead251e0ef89470b2114be476852f0ead16de2b985b69aab396422749d993b226ec3a34217957a092c10b4af98efe2be26a9cabd027e156a6a8c9551185352e58e8df683c3078429a4d499cb6113a6a3c49519d914ee0d5853a9a7f13e442f496191da258269ec4a5132e13e442e4b4591262d141484d3b92d232ba69cc5770aea2ddc44986878f5e2d52220ca6f0d0d0f661ec84409a6f17ac4d74d3595261fdc3fa84a2884339745d784209a6705b414e467998d22f7463346778cee19e45684545957205b42a24d2d8db632e2667cccf0eb534a615d8ba49a4f0ae43554d259bee347e7068c929a3b38f43cd4d13938217fa688c03906fe02ca671c47900f606fa078cc6901e2319a08ec11d08691b6e6868d150db6338a67dce4b1cb933ce42e8167103d0ab634a82ac99a31aec3708cda996b15d46854c919a1a12846378c8f16192d065a0876e91c323b4470408b803e020c0454c7998f23b2a33dcce70cf633a25f5cabd03322ed25bfcabf126e2faa3ebc011001e2dfa21fc7d7087d0c6e18d843e8fb31f5c3ec450986361f62213c509084d0f6628483d88fc732443f14c95992238da649cc911c690e6e1cd8c9485c30b8464a43fd9aba0ff2635ccf3192531766688aba986715346194c3f98d62b0a5fac89b17e930b6497895512760da205bc237016d18163028abe97fb32d455f4827910e209a58ac1a518b92c466168ac2940f04bc5fe48b5916a2b024bfc573162923064bf8ac28bb304ac2ec48738242048c50340ff832603fa307c18b11810ece1d7887282370ecc08d426784ce2b022f1c60f0bc50b7e08782de8fdb1fb4588406599f62aea031c06500c51ade61f8aba8843277c72c8420892f125c35b43f187de0fc423740e387e6038c666490b86f6242a687c3071871342e4978acc99a3348c57f8c3f16db356c6ab83fd19a11b4655c80db16d91b3e36886cf0ead302e3b88c0a8b3b13d42ce44e789e2139a676c06f0a7503be6348c6719da03ba684c30706f625e2664cc5f1991201e4038ec89a0f397471e8e489a0b0a8413c4d03810a0332680c0730c5d2c3658686b699ff0aec1bf8c50999b33347634ab193923b2253acb9b1cba2ac23a0ca750e8133f66a0875081c7038c55c4cfb9a4630fa67cce3d1c89128e2838c008793)))) (q (q (q (ReplayFast.packedGroup 6 0x2bac69d8cd30c8e021c2cf81748d1b2b04206841308ea2aec0c88467070222040378d3b054612d4502826e8a271dfc282438188ce2a0a0bac7b91ae903c65098a29144e2a3c54487490e5203c41d484550892115c56089790dd60e0c47689e309a20eec3dc8743021e13bc5a440f19a12389c3a78d4d0e521d2439b8a131452287c5138a8f15123994165804b08621d642b089e50272051461485a10dfe24c44bc8dd712aa0e44629838114ae1d0c5608ea701e213ac31d868d02ea1a2436180870b4a2aec1518d3b0356191a078c43105961d642068c4307721ef4170800b0ac204e46618d831a361f4c2848a5718521ba471e8ed70aae3adc35f8abb0b7a064423380f115aa345c69886e319c22c1469186b71972377c3538df919261f6c724854b0ffa39745cd8baf1012277c75f8ecf0d62144c1ec8cc50d5a3b2c75d8eab173e39647228e3119a231bc37280811a191d0e37587b911d623a42a885d7173a264a39acac102c2292a35fc47b19360a72325ca5f0775168616582dd0931148e6918abb05d60b843b18d0d0772363a261c37f05960d920b0cac110ee1d2c601852281db04640b080ec80970b2c02543c38d3e2a4c26143bb9582278c5f242f58d3e29446b840578bfa015c149428994de195a140c91f12a61f3c2a388b911c907160c68c40830716845a3859a812f0a143268c4081272b044f185d112e21342025c611156e025c55d81c5111229bc04980af079e2b04144828103060ebc1d683bf0786195c0c988030bda17f402582f515720b142378285010a035217ac889079509be2d289b1135a09bc36141839576071404b8093015e21fc560409394de10c45498c5917660dfc16e8ac105122c6c43f8c1b075e0efc1dd83c31312309c1b38979072201540208093100617b40dd81f303ea17f411a82f503062b3a04cc93901310f562b9894907a91546473847b09d621ba1eac5df11850f3e34f8bb887971fb46b985068633377c3538df919261f6c72487e30ffa29d218bc547094d0a665858b36815f22243254097812e2ada04cca89148e1d0a04bcabb038a222421880991526227455c8053012e0ebc5db87f3077e0f0c5378c15032617b40f8839313fd025e55c892f038a2224147843116be1afc53780af00a624bc25382a50726025a057cc150d661ad428385df16a9026655d81c5111210c46be8abb038a222414784310796014c12c893118a20e4c057809906460a5c14c8319062e0214020805501ae11bc05482ab179e0f3c1d78b6d077e0f0c0dd8a6f0d3e26221e7c93b11120a3c5af85610eb204e41ea83d3079e06ec3b1869f14a22d046b78c3309d62a2454788eb11ce21ba1eac88915821cd452588390dd50f2e7328dd71576071444486e91c7a3c042188c5305721ef4170800b07aa0f2c1d78bb71a1a348c2de860f1a321f546a68d2f0a1235146708b051dae361c1e283bb0ac63adc7538ec7027215446618e271b0633226c3c3af11122b045258a6f147535f655c805304b224c41c980af019a02641918297010a361a3f9c889051e207456046bf8fe61afa44eca930ae6252446187f30fe2141c4a4888914de195c51b84a7113a22e45d54b6d927622245608a4b13c61bac5fe84a51b1520e6275847a87970f5462982b90f7a0b846eb8d2310721b046618d831a362bfc48a8d4d19c22c146bc8431184e24546a68aeb1cca2aec0e28e3d1e0235f41e583911c4e0c8c1b1483987aa2b0441c86b514de07145608a4b111228ec3f6882e90730714444883891032b3c5f8822d037d0f5662982b90f7a0b840058e651bae2aec3748e3d038a3c042188c591dae0f541d78d231b2a158c1d683c50776052c0a481391d6e3a9c7638b131a9a330c5378e271b06262468d8aff18be1f4c5b643d5838a2a3c5448abb18b2314c15c87bd05c2375c147843116be24542b08d4d0272330c6c18d1b07aa071448a8d4d1bae314c15c87bd05c210c42b081391986360c68d8aeb157631647328e3d1e020e341c88d2315fe33845828d9f14de35f44c4897512ee2de43bf88809b3f071455d8c5917662b021eac36301320c8c69d8e27054a348c57f8ce1160a367c53783cb0ec629444c483d51865367e62c8bb315812db63ec8b6c9b2b2ecc5604551864626421eac4a711d6239c27485271b290f2e218875907963b1c1ea8ea7122a35346eb82b90f7a0b8400585610272330c6c18d1b0fa614247328abb038a1ba471e8f011d6e15426bec75907963b1c1ea8ea7079e375c15c87bd05c2002c2b081391986360c68d87d30a121ba46be864d0506389c75b85509b3b13ac0cd863c9b0f361c18b4d9b89722de24b0c88512c136661588ad09b2f18544604b5f93ca1d625a0c55308f62d02179c14b16bd025e14784310eb234ec4f2809705e5108664a8e310fb61f8c3f38e491c8a2e6c21046858d0a1b0a6cac86f08f5102e311840a9b233b5c358486f8bc218ea179c2f30fd621bc4124d29850a021c52cc19f0c8d261e2bb8575168924c6165898691932b042eb89c10ea91e4e1c883668e6b1c0c286405780ea015a2a8ced70ac2113409c8d9119710afe165837f06de067c037875b010e22142a888e711d223ac3c98d2912aa0a9456085731b2a1dcc3c288c90ba2175c14e893114b224a45aa8735057d3656560859f10ee2d3452542bf857e) (ReplayFast.packedGroup 6 0x51424c851315722d1c21881bd07522d7c0258d970a861d8c444847506c6255411b8a6f1576179c53381911006000c2758057103606b40438a590af107be2e78d850f0a29bc5218abb147a295c52083bb03de367435f85e704de0bcc037864704f3073c0df426f84f20a8c382826f0a8e07f44b2829083df11d41d4810f05ae0f7c0f783808afb12dc47180870546296417945799a0a0bca2a1c1490a2635bc55c452380823002289cc291261130e24a8cee82c3061c0b044b994de28ea226cac10f6e318a159c485056506f656081bd008202ba1decab70462344218bc54b0fc906f60de8ab6857f2b042e8896b0c0107d655d8191091a07d20dec2bf157206f41628317077907d60fa81e8884327bc5fc43178026005418b43bd86fe12545d243bb800234a425c42bf837a0b7456087b907760ebc1db8623092a168415f43bb958201041dd81110242128a1ddc0410776024c1ea43bb837a0eec0de831109850eee2d080131a750c5e1db8d3a837b06f455b4299953e0a120dec1bd110a2b043dc881c837b2b0402081bd015d02663b38098837b2b044f187b9037a0edc14c839312621c0c6148495183213b42864299837a11540de8abb0322342456087b913c60ebc020836312f225541c18889116a292c2688b6518021b745fe844909de058408788e703762cdc27582310132206c0d781810c761cf440041bd886206f44988c290ac106f65608ab9008222241e58c0081e323bc2d240ad8ec6176c31f40ab9582175c4e0868e80ab25a43434041956e03c41dd8b67015602b41de83bb015602b41d780f1114a3b5c5498e6516ce2a3c5448f0105960a646cb88c1075a052c0a4813905e63adc22e8d4d19860a9402a80411c7a389c17586e9176629bc1708ea7131228d40058d0d0916290468c87d3157616f46918d2f1a8a338421f82db18be32e40de8b1d089a375c1bf836712aa295c3e787ed1ae6169414888ad11ce22e42f3893d09ee17843bf89f7062d0ef655c805307262ecc56088c105e60114066825915750c5e2f8866a837b3b1c76483bd07ea274c0de85fd00062fea16dc3b91b050a665d98ac082eb08dc14c40ab81e20eec76b8a931cca2d9c78082cb0862272c57585611a9a04e40a28cc308ba0bac71e8e2705c21ba40058bb315823a9c43f8dd702ea02ac3e789530fda0c5c25a4175957231540298393154e0ae46c18d1b0fa6142455d86d104b201646668c4315aa3adc62e40ab81e20b2c1dd84310ac22d9c5d98ac110fe29bc0ba88a5146a02ac07883bb114a0b2c57584310ac205145378b67146a2ecc560887f08ba272c0ba8d77151e2a24210884f0a2502ae55c83930e062aec21882cb15721f3c1c9805314de229412c80cd1a06021c05588dd096a0b6c45988451049144e5208a6f12a61f3c14087ed1ae6137c52b85a5052222b445c88b30bce362449e442181e20eec5b38bb3158221fc6eb8a931cca2aec2108c530f9e163c2c584b48843229421882cb1aee2bac2b0814514de144c4c485bd1396353409c8cc305d60b846868d1918860ee46c18d151a621b8c6708b0500161f4c2848bb31d4e1ba422e8e271c7a3b5c7808ad51a461b6c3728cb918de377c66886a71bf21082289cc6918ce15f42bc85b114ce12e428944b38ce218f21ddcab701e22a4c5b382cb06c625541dd859f11820eac179806f157612cc0438700877703c44e58a9312622ae421882cb0a860eec560887f1bae3a9c2b0814515d60d8c1c8838d12aa0ee47328a8f15123c043208a1d1576148c5898e268a4722242188d77109e1ef4170800b0ac204e46618d831a361f4c6a685090d1a10c43ac8413081a1d8c5f885228d1b1dfc282464181e2272c5498931157210c41658543077215841dd8ac110fe375c3ac8413081a3a9c0a28aeb06c60e441c689551cca2d9c5478a891e0229bc55d898917e219045898e268c8335343de82e10862158409c8cc31b06346c4448a6f1aee213c00587d30a12148c3bf85048b3f0ebc165836312aa24c455c88891582292c51a897906fe0e0c36e88d513c61ee45c7847b09d6061440d81810305148e21885610272330c5758ed7009608dc2918d3b0c9a293a291c6e91c7a0a8c4718eb70a462ac4361455194a2154a2a1c0f115260b2c21883bb158205d41b18391071a24c455c8b67151e2a242b5856f0e52129c4988ab908621d64209840d0ac204e45758d7706c62554444804b14de2aec51a898909162fc42a1800105462de447185e70541150e69d864d0c8e0b5c04381871792299c289c5e716f10eee0788b6717650ba65fc864081e303c454942a191d61542076c2a304f20a8446d808701da07b2078c0f115720e4c16582e907520edc5608cef06ce30a424a89e318320eec55b42e985960ba418883131a750eee2768ab9158233fc1c187b90a190ba60788931157105d64f2875881e32adc5098a29143e289c5478a89059603c41d483b708aa112422b8ac106c616844bc895507061bac52b89e307761ee42688abb11d6239c39a8b4d13b2061416b85e10a862fe46bd40f181e20b2c2188d771396144c16584310ac230a41b18391071a25543ac89cb01e235dc4278a131452287c5138a8f1512012c3b1871f0d1a0b2c218856118520d8c4aa8a5702ea0ba413c4175859610c42b08c2906c62554498875913ca)) (q (ReplayFast.packedGroup 6 0x67c039452392d2148a472c96911c920763b1881c970335e455e4279910a09e25b9cb73158527664ec8ac08887110c560452f8a5e2afa51ccca7157d28ce6af8abe93af275c561474193ea1d024f8c887195d032e4fc80ca886b27e421a484b94722e04519430f861e27c223bc61b08ed144e1288512813327a404c41c5875a07120c1c18315710b36166884a983335bc55e4895912a35ca54fc18f19d90b3e1678a9e8877222c21d439987060e621c8c3911ca1170608a812314de1702595c4ed016521c612c8b2b10e130562458a4d191a2d2a5f2c8851a152c06561856116021d62159cac112ce293444f4225844a0aca227c44f1cb2396c3748e290f3509fe13f8abe979f259c5de4bb98f7a2b0c6c1896b1986337466a843116e5126e24d896714792dd654e829c96db0aac3844b4196822afa5a4ca6f11c52d0623c819116732afc03d8331066a023405f8056966b31dc55e4b33956e29a40de45659582121c56082830ac92c8e4198be696370b2c5584b0d90da1462575c95506d12b761478330930304342438b0b190d0e467298ae913010db61c8836c8baf175c56e4203957213ec2b7820295cb2afc14688468187030c05e427f84fe0cc212ac24904aa208223fcabf06f601c41984345957e11fc1a28b22832f088c0cb4ad7957e11e4183833095630dec6274a75957e0a3455a8b34949f2b941424a2195be121c1d24a1d8c222f12502c69f149a28d24ffcac3082a0ea442849f180e214ea4f3c94514de1f3c44d8a0289ab2e3c26a87469363174420d441993ce10624b8c9e5080125ae37e8cde92cb335466186fd19ad252e0cc8479011924f647a88fd15a123963d68b5491ab27dc61e42c78a3a1e7c16388c58dd238a245ac9f7181111de3598476913b1f3c537847b11c5220e2e88b4490df2af434f87a290bf1b2465c4857928a143a422c07b156d20e65ba855489b3251426c48259cb62e7a40ec237156a06ea403c28f050618044f18ac08c17286c30548018a0621623fec5770aea132a3f9c5db1189132e253829109961e3214cc2c905311dce56084170e851d464a5829c8e8730745604735949a226c59447258ee21e043614625846217f402b81090bd91596560810d0c4911b675b8ead1d761594768846c8e0b1fac4614205846e064c10287528dc725544a483688db70a3419d46c987721ef466e8cdf00c91b0630880808d1f0dec5d2468d8ee614120ecc1d303b21d5a343c93b06f6251a208c4110805192e56388268c83348c58645bf900e3b1a2d8c9530a82239208fcab9010a047a2d0c3af075228d22cfc06f04dd164e1428833183115f655c8c55154e2c3a2bcc56b0b9d025e37d80968a87375c6b242e98a2a18441748bf916710ba6308851505d10e0e1c18ab68a471f2c4414073801a0bdc039875a8a27021c2c980cc896b29bc60a421583260852250c7cf12a621621f7c30717d90f2e43589f110bd0f263648d9887772af4111818b15ad0c666868abb1a4616f428e42898fea2dda140cc43156e2ae462a8aa7192107be1dc87bd19ba337c35585bf0db6343425083c9191e1d42079cb0317a503b62758aee80b3192c560404b93c6359a020c2cb00960164020888905e9016630881ef0082012c02c8ab916660e4c02980cd010e29bc44487cf11ba03b44448d7310ae211445e80f3035a1c946b842798fd6342a0f7ca6f11120f2c0258059008207ba11ac7ed052107be4448d7105021fb40d641bd9006015a073c413046a039a02cc04b037a010402c83af157607bc55c805307260964066888914de1f3c0438085146228ec46c88dd0df61acc35a88b3053e0a444228b5484df04345a441ef8082012c2b5856f035a141c4448d7280b309e455b8041009607bc55c805315762224537839304b2033404387cf096a23740de84151bae34343e88c5505721ef41708d190fa6105c6618d831a2a34c437187d9123639940578ea70dd2016471e81c51e022a9c30786d11a9a33346708b051d6e3b5c14486b51a46317c65c83191c4e22ec373826f14750a266eb8d0d05721ef41708d191986360c68a8d310dc6338458287d10fa61f647808a371176310c7138ad51a5a0c6213cc4310eb109be14f84a683df07bc2b786b315e60f2a0f7c56b0ade012c02081ad894e0a22025c04b156d02a608385ec809706f44608c2900961a7c02081bd009606b40f783a908ea2ae41c98ab900a605140a58ba501522aea0f7c6b30d6a0f520d6cc29009624c455c8a2f0795012e0258ab6829b0fac1f78b16809706f42188563009601040d6814d124215d40a48b6314a22c9a0d6c1bd0862158c0d68ab9037a11d41c980530752052c0a28c29174a2aec054cab904b2033c0c880cd014602a413c86d2835b0104025857312921fac461404b837a10c4025856281db1f3c25a404b809601040de8d970a861d8c2898ab7185211d41b18391071a255411b8149075210c40d68a2101da2ae42b7856b094d03b62e78d8504a2290c55d848d0eb21034209838111022fc403780ed05e506b621881bd07522d7c0208ab70096365c2a187630a262ae4614888908ea0d8c1c8838d12aa1d843b38237028a05240a586c10a4607bc0de83a900822adc0258513157230a4444836312aa05140a5856f0ad629bc593857d077622cc5bc8041156e30a44bc83830296) (ReplayFast.packedGroup 6 0xa745b585d892d32ae427d877f129d090e4b4882704862bd20c0c18110b133ce3f58d3c8df308dc37c8ab6928f25644a34ba590da33ca3cac1d916dd0d5e009800d08ba0d5a378ccdb0de22c943ca4ae586fe2e9252ecabf070a2b9248bc02d050909ee55c8a5d122e0a7213bcb2d157d09d655b806f077909ce13d827704ea09cc3378bf90f152d363e78b48940b29bc50246378c6e18f23bdcac10ba22d343d6829086f334044194233890a08cc1bc877a93b32b0452589d88ed30edc3b44c89846219125c4c6fb12451e463c88ab887870f0c5c48c889b0b01ec3214d7f8fde0b2c6ae4d7d822a04444f184e90c71058e1c9830706dd051e0b1814708e135ee0fb8aba8ca30b2c3284d7991120f3a6bbc2af17e12e3e20b8b8e9aeb13dc10085fe882310a42084d7380f602f606d803501792b165628abc84a704e4231841712ce2b020cbc253032d35be1bf82bb18a120de35a88369ad304fc1094d6799aa1bf45a74d6395fe33822d8c8ed0b61357e1c1897885e3140c17884d290032ae46af880101992e3e1d48b8e986330c437245d38ba62b02623c7cd188d2db65b683908d5f315455c8ab7154e1aba606c7cf13ee303219cc7cf06711f761bd83648fb71f6c3ee8b251bed2c6658c8ab88d570ee43554d5f80a60e4c06649bf95821ed44df8b2e981f303c65c4d5190660d8a5e5c2b917952d3e66e8cde965f2d3c5604777965e2af228bc7770a2d35164fc8b5898d3259c25a470f890e200a059cabf0b2224ec05940bb957e31a4423403f807e11bc05d832e82b7043c0ad870e96f701f45bd4d3f85962b0a69dca6f111228f269cc241049e2b3a5f1cbe3158134de3f58d629a5f2af43bf859699cb25143e488d899b334bc6a24b739bd61b8467249c193822b0215ec2bd15852bb62458c8d06610af621882bd16e527060878aed170e1d522cec9c10bd61492132cab910ee33642ce42578f8e095c132832083030604431489f825a04a444f89e50bd134ce2f58af884ff117413f4d31885a34c25c6c2910bbe2e32698c48f0e2134b655f807b08f209fa694c6b309692d3e3a38b4f0ea9253e4a78ab8823307c408c43c787820f1c0dd4d1d92ea1f2c4394d11891611d46b84d0b93f2101a682c763156a031a48fc8a3123d09f613e8d048d0b13043424bb197622b0a67fc9f9160133be3b18a9899db1974699448395721dfc2b9848296b318542b0468b8bb618e231bcb590c6d09c642c827110c113663fa84d88cd31a2c0ed8668920b077c2c88905053920fe183883e88330dec53b416190a231f420c816099d31bec43f4c1392ce304a448c48b090e11d455f88911ae1317608885df18b9339e3f78c5c99af04a40928a8109d618ea27ac4f50ce211c2669c889163e2afa46ac9530f9e280c46c84a50a8e2b1c46a4ccf93a634da027c503009e2d4201ec08f00792b160cc8ac49993226c48a4cb5872e2c5a1f8c3f1162d08ae115877a995f0a443e48c46994f1c240018390993727944fc840699231c2c25d81a310662c4a5c6cb8d11c9323e25384b4929701ec4a5413785a604da57ec2c315f91fce4f187f2990f10ac2178ace86e30e3c1b8836898cf050c1484b61876e1252569c33308dd111614286fb08892a8655f87b90cf128464978d66938b0a2c3b6c2d5065d02ce3b6807d016524ae5638a108baf175c14e44578326115a3f9c7f3158124565378bbd16c228c2177c2f105de0332405cb9f042b347472d4153875e259c4958ac0826304c4493888e826304c444d894510162b0c3fb8115022624a4550814302a62adc55c89f7128a2af43e7886510b221b44338215075e272c34c89e7053908561658abd14de226c56989c5122a085422b4ad38d32279c14e480b9226223a22bc4571461138e27f857a826315dc63384e31526226c2bb8ad30fee1f3c4a2880b026227dc4324c7785962cb2634c283012d319e08a811111ad317e0c9869f0845317630c88bc982f30244d789cf07c918e645f8638971f0a3c6b44b2d860e1a3a4f9c50113ee12f2258c9f309612c1e4a6870492b70b0c5b944b192b612c2211c231084519e655f8125025611ec444876c8a4704b40958aa70cf22ae2224c087182d024e291888907522b04525845501262c1c44480930fd61122583cbe706ca0d8c3778955112a1c0453787cf03620a442f888b48127148c1db83a915820ebc3f78833054a209c04982908a47115414f86230a462c1c29d8aba960f2ae422a8457053e188c291875b010e254c3804523853e01bc3114449965a0ea4224845708aa0ebc56087b9149601644f18b8f0c021a1c037810f06ca06ec1118abd160e15dc2914b2d876e0ed41d48ac108ae1154142829f111231741bf838907522b04025837b07120ea456087b91496077c5964c5d8a462af458182230421148e1b28a930a46128a596cac113c613ac56c4b0786ca0dbc5498d5091f70a4427d88fa92f7255417784d290af140c280897b01991a26043885687370e6c67382e105d6330c5838ce88d0f0dfc3434381965a0e020cdc689033531660d18cce989f221469c411d93f20472620c88b19691b261c989550f9e134a219c4330d91164e179859290bf10cc42f4c3d80822b0a60ec1271a7d306e69d8ac2905304846bf45998b322ae2349c8290d252bae3f587ef06c5067e4a28aea80e7))) (q (q (ReplayFast.packedGroup 6 0xa24753889516ee39943748e3d1c4e1bf466a8b7918aa310c42f8dd705d60b8415b8d6d18d6346c56a8d17190201941fe8b051bbe1a9c6498e491cba2ebc4ef844b00161f4c3ec87db0a961f945cd86111dae1b843e78a6f053e04f40a1849510461a6455d8d2300da125c1ef8cd1051e3adc71889db1d7e391441a886d102239646f58173121e2e7c18c8a1305290a2614881b3036a2dbc476828906962a0428a87b311d22904467434b90d627743c389c70d2d0c7655f837b060e067c46c8a03036a0c743e788d9036a21441658859035e050c26784a719410c76678831d0c221a642f58143099d0c764cb88d505962cb455c429b838a2aea14bc6110f9e23b447482891502307443589dd0f0e271c23d42958f3e11b20b7c3a90f9e29bc46c81b5052222fc0a18859059630f40b7875882e32b0c0b882c302ba1f3c0c481d101920ea44288759119a05bc55f8473060e29d2144c8e90e4a03d20b8c955123612aa0b7c7cf14de2d2446c8a0311d2021c0da80f504a22d1c397873705de21640a18291094e2c9c4598b5482bb2b0c3e7818903a2039406483a90fde0a245f38abf02ba1fbc5378ac70132214446681b50a422dbc4a8884311da23a437b86990e3a1c944ee82a080972b0c3e7818903a203241d4804b0fde05c40b7875880971f3c0c481d114de012c56187cf0312074406483a914de11cc1bd8307052e0324561816f06fe0b0c0b88295157e0c1c03d86d8852f067c3ac88d9059606d442c88e518cd012e55f829500950746452889b19a622240e884f3157e050c1bd819f10b10a564b381890f9e2b0c53789f1104e12ac4aa88d9036a0d2a0b8c189158603241d487cf14de0a242558be713fe23344aa8abf1692280c47480f50e5e1cdc600416f83121f3c4c3816f0fde05745638be7036606d455f8605195214820b7c1890f9e261c53788e500960dec1838d0f033e25ec0b0c8d9028606d4148404b91ca278c4b38abf0f72292c24e804b02de278c55f87b9093a23944578aa30f2a05820b7c7571542171423d41618b8a263a025c04b157d03960c48ac301920ea43e782f714de105c211829513ee0d344aa895312a225041ff82e71a1e2afc25588950132058420089d7080e0b4c419810501ca2ae420b83a90896116422285f7181226bc60b83e513920fdc1fa8ad108de146c0b78171063903961cc8475009604141d484170ee60f9406080e5052e0a6c1ca8abb11ee046c232848f08690d363e78a6f084623640da8295031203245618ac70699012e0258aa30c0912ae1bf82c306cd108e0c488a51136228444484f316f22afc0a189f715721b2461c43ff8fde0d8c6128400869b0d340b0c3a90596248c0b08b00869b1f3c46c81b513ee21640d781430bd6129c1c542e7827630946a8429581922b0c0c483a905ee29bc54985730aea15dc4a28b7705121ff455c84a700020a540c9869f08461eac55f4295964e105c4658d0b051e1f3c24589850e86365c14c81e58bd606be0c087c2831325dc4fb85f10715032656080c9145626c40648a290e521d2456087cf15860bdc53781e505ce236450181b503121fbc41982cb052a2394148813d028612ac4368867094a17644d6852683131f3c53780c914520b9c46c81b514062d240f28a930e521cdc3a48a8f1512284c560896705ee2f9c55f8c03069a0dfc1b28455180e27dc1a588270f5e25643a387bf13760ffc0c48693035e31f457743ff89f2216c60d8c1e869b2b0412187b9158e0a444ac813d14e10d2e5bc8291157205740a18d6f10b10b9e0f280c9152628a45098ac1158625546878abf052a0d9c1c1837f04861ee43778aa30a190a565098ac112ce2afc60187cf14de1fbc16182cb0f7225640b989f7174907964f18ac082c3309417340f593ee20ac1a7829c819303244f18ac081932b0456182f714de03246008abb03261ad435987230e5e1cf44f88ac1149622244b387cf015605843dc8ac70d0e12743a38ad908f617fc3ca8307033d0326064889b0aee15d456087cf110611dc4c340c9957e2b0403d896715860bdc5f38b2306f60c1c3f782c305a20edc1b4819f08f2067456b833517220a3c05f80c901ea127446482950b8e0a6c5a6834d14320d2c631887482e7222414e847b0cf2074c46e41619582292c44489670f9e0dfc161845506ce0d944aa8451180e236c5a48a0308f627dc4158173021e05820b9c82b05e621e41ff8c0910aa05cc0f249f19a6a313a4d6c07b08f226b241cc31d12aa20e24d6c19d1695115622a836485ef367418989ad0fde0d8c4aa82f7157e1c040438a58935b0c4c4d6856f157201bc3178aba935b0a9425382f7157e29bc4f882910f9e27dc2f889ac9b3f0b0c24c4d9d85ee2afc4448a6f0672021c1898a5885ef36744a287cf1b3a226c006801305ee29bc46c808714b136766ce8ab9061e2aea439c2a5094e1f3c14884f313e221cc23f4d9d801a004c5898d7f1585366603d8b4a8b1316242c388589b2f342c4d64711885e1c42479c79d11e5365644a82909b1f03041ef4b378322290a365c10f00fa1b2c59b4d8b95860ea42134d8986920cba642ca5f190916b644385ac9b0f15cc5498b069053048c27988288f270b2c3c94b938c76043c4f283de96d7105c09c86f295eb042c2fe8b92842b38a43ce82148bb32b0452689670566) (ReplayFast.packedGroup 6 0x1b362c48afe8d73254c46d46b78d56331a0eac4e903a91abe4a28cf28d4f35ec30646979a42331a345c9f70f9e21922b3cacf17e2159a325c64b05210ae615c8cdf18d62c2469346878512359a335c6fd1995061e3e88186852f149c2c487d315fe0a5a15bc289056d19967078c928c7f383c64a463d9c1e1f8a30dcb1d0fb5181e58e8df88bb32c143ed45c7960a37e21fecd4307f917166a18cb887370e6c68c45a38736346a005c39b00150b861708d188b130b8468d452785c2002a28dcad50dc9132656a8d1687730ee435c44ad87721ef215cc2b90d7111b64f289f90eb10f5654983d483af075c5614161875e058222bcb89158511563bd8bd0888b271455f4435920a2afa219cc71195d109e091892a88472de447d441f8866356a208c7eb188105764bb815c87ff321455f43f596d62b0a1e5c41115850e8615d8ae4873304ec3b443959132339208cc11915750e0611b8d0486af292c576434d94b61d9218ec89b19a5044e0898c5c8633049460e42f791162fba178c11510510af64fc82f0856b0ebc22b429b93f225ea02ac88700a909de3038cec84e71fac49782b50b6d092e3f8889911c908063f58acc83af052441d41d58ec61a2a065c0cb1585069e0e282768197032c55e861107721ef41708d4d1886080462180cb157a0ee43de82e11a9a2a4c0d382c301960ee43de82e11a9a092c0eb8d1b0636338457f41a7957231540ea8aa712d6075c18d8ce104e61abc0d38ad484032e040ea820112d60e020d3c1a71985092e5dc8962834f0b0c255825312b627e418e838a8197032c55d41878fa60bda065cac30196061c62982b9157225fc12540cb8632061c62982b906fe0d5c15d81a7158612ac669839505362c446a9841f057a032c1a68a6f0b462b044c486cc85370d5c0c38c5305721ef417082bb1772075c691829b087e0ff435b89650c1e2b0a1cac37f158625e415d8d0908aa301c1898abf16062ec402c41a78f7a0b8434f82011a9e0c6c670829b1b06359c0d38cc287030c6c14d8ce086af061c4b18ab88633061c55c896318a60ae43de82e1075e109c6618d8303ae272c4b28273087e0ff435b8d228497092c1138d688497353c3de82e11986360c0eb831b19c209cc4b2824b029212b20c3cac30586061c41d8187075e2b0c1618b8519860bac17081491ace075c68d8d2315fe10fc1fe86b7077225920c3c18707762aea0c3c18712fe315415c87bd05c22b0c55d8d2304022f4c09f81491ace259468d8aff0d6e35620c3cac3030e0eec55d429799c20c6a0c3cafd114a0dfc161829713c629342ed86110ec60d343608cef030e206440b855306321fca1a6c42708aa281218ec6590d910bde6b1831a852f0bdc14b8ac115860d343088a9313ee1fac561876314a222244978bb7155a0ab46c583a9033229ec360883f17ca0c742a9434d957e29741848305069703cc55d431d8e7220aa14bc7630c222b041bf8d6f15860a5c57e895513ee229418e873b06322afc5288a39069604fc0a486c1105634f43ff855286972f4c55d431d95fa229455d82230e1a12ec0a882771b3e2eda18ccafd05860dfc14b841504460d5c182807b187e2c0c01880c300550bde1dd8aba8537346c57f429785860d9a14acabb1a4616f43ea428985721ef213bcabf08ba2972139cd1b1a2e3202104cabb1a4616f466c42019a462aec00585bd0fa9075e0058d1b0fa5075655c8c55154e0ada0e8c7cf169106ce24584750a9d062630d877f13e505ce1848d0082e32ae412c880082df2adc1c4877882db27e4267416182c213220b3c9f70cc9008e0118ab680e7004c0394161840211020aec5f11661050e26f8ad113da218a09ecaef02ce11c2072c5f107410326602876e80db05b4139404b8322200a011c9f71586032453782f70f9e0ea40c481d100da039455c813d05e6230402581431236255414d88330b260a141b38023014e033c55d414391b206bc0da8ac6827b29bc17b8ac30f9e03241d4818903a201b40728ab9000200546038b771aa225540b086c881cb15ac4a98b79158e236400085890596306a025c04b13ca03943e78a6f0c2217ac336813d0cd6140455c866d0c2217ac53782f715861f3c06480e500962794036813d0cd61404281818903a20ea40a1847502ba082455d863d04b207140c884ed10721be42c980dd0022301c369848f070105763e789ae828717ac31f8209055a26e45138a2d0e7d04f633686110e3a18fc10489ae80db012c4f287cf01ca29bc308806d069e17ac336871d0c7e08244d7406d8c222b0c064804b082a27943e7818903a2039453788d5157201b44aa891b12a2343c55f8895013204f43f78ac710861c0c0d981b5140e2dbc47682a10e3a1bda09ecabf013208ec23d88dd036a0a4409e881f094a1e540eb81d51482019426f406d91b2280c0da84a5158e218c67882cb12ba09da032c77104e5012e56187cf0312074406483a914de057418e8ac301920ea417b804b10a220cc14d404b831222545bb8ac301921f3c0e8815d02de2554687894112a20264537861100960b2c14b88dd036a0a440a183cb0d322174252879514821454568877108e1012e308818902e222545bb8b7915722b0c06487cf03a205740b789551a1e25044a88aa70132012c0728cc307520bdc53784010e060d8c6038b031a9a)) (q (ReplayFast.packedGroup 6 0x12841528873133e22fc262424391f624ac08b81230c2e131445286390cb2322c42887ef059612844cf89ab132620141214591957e0dec3b185db1afa278c07e8ab90b222afc1bd85db13c629341838be3051e21922c8c8fb125629344b38735022e048c30b84c50ba622945e886390cb2267c3fd89790941090e4a9886081fb223407e869f176503f655d8259111a090c07e813716c2196431180850a76126c020857a81fb2aec12186590b2204dc09c87cf01fa2bec24a86c906c62bac4a2883510b116461218abb026e0964165865901fa20cc24a80850a7615ec24dc95512a6067c05180d084872234121869f1765090e4f1888d0f72176c52f8243075e0ea4300424393c622343dc890f0cb22aec02c8965038a090c18983110b2627dc27686c90e061432121c059048622242ed87631afa1a6c3e789e30f72297c59b8a6f0936259c2c886ff0cfe23b447486c91a8a2e724b2c059157607146a3490f911a312402c47bd928a1ef2446cabf0cb222344958735114a2c7c61c89550af522361bd8307121e067c2bd43c187821bea1ffc8ed0a6628cc1ff888d1abd219e3f787eb06c91fa61d785608e97377c5b98e3083531fa43a540fd835203f2306c4c10c19120615c8c4309910e1e206842b080d08ae2098481070e08aa190c7c510ce0c8214ac00b0529256e1db800e8ea3375c6f586e11a49120e04384828e2b310c2be434d95160d32221cac10f72297c625871508861d424acc4a518c20a72491cdeb1a96248a49fcde11be62c823cbc6e10f2d1e9e3cc847f824a049c3d343c5957e11ec44543c1878a0f0423f492b92ce2812491c6e11a3d1c562b08c4b0ac60ebc4df434d92660d32306c7150c1919663e78a6f13ee1964604488b8a62222c3ab490f85961a3a482ca6f131109a60208ac283f707ec13448fb92ce13cc50248f385961532472ccab0e0923863788e308e533374394411b823620cc3d6463b93ba18ea0fec1fd14912376528869f111229bc5d9854f15820ebc43f478d9a461e3455d40fd820603f239ac69f15261cd246cc173012d229e1658834913338a468f488399b618fa2a8cabf111215423f4cb2f09162b72135c7cd04d62f22332cd4b0cc91e566ef87e889331e5424c478d99961e3243dcccb195520465018cf68fd3181c40847ad95860ea454646ad998a3b5c35645559572020c06c855481172aec00b808a80771fa43d64029805200ec06746db890e1b6a3e1ccd50d0e2c3c3e14845911228f23bdcabb1a4616f443d44cd82a2220c0138abd099a1d8c3bd8abc899b2aec30a802502a2220c44c8ab7108a229c266837b1b19229e44c8845004a2adc46c8899108a2b040138473032220644538ab9156e11bc44d894503a20dec22248d986f602e2453c885125e220c0138151157a008c100489982a2220c0138abd157e221449782010045220e0a88abd1525199668f8ac90cc91fc62de8b948f9727bc333478d9a561c162de8c208a27043c5ff43959a1a1d9210ac215173d009e30a829f02a222644418151157a0a7c28388a7004e25bc3c687cb14de153c4c18b5281db278c5e28a8101da0a72013c151157a2a4c44c8615099a2aec013802514e60e5448d8ac102a22af454986151132133455c8ab7053e2aec34f8507114e064c44a8abf108a121c1bd870f08de11140e84395853e054455e85070fe22b04453869f03262a4c44c8abb0c2a133455c8027004a14143c08771072a226430a81510a0a094455e8a93099a0a7c28388a71572009c1c9868901990e561ca8a9312aa0d4c3828929157e0d74418848701722adc40c8b7108dd0e562898395128a1f241008a650a2224cc26f489982a22af401288990e46236455f8a9304f1236655b8ab506f63632467c8cf156d22660128ab711b2054455e829f1131236655f8ab506f63632467cab506f63632457c3af096922665498411191d221e0678aba91072af45498c8f0aea1d4a43ac4f50d7d219603d8a7c8aa3154455f41e984a207a2431c76302e920fe00f801d002e08dc3b18057156d20d656184311601171e6ef85c68e873114651465f8a06197a360c231021a105c0bec13902f916464718ab712aa25146168c390b211aee3a18abe8ab31d8c360442787060d9a007c00f109203f2135c26b11b908fe6f086ba847b28645f141e5822a048c41a8ab7047e08f43e5897513ee0c640f2855912aa109a41ac4f30f9625d43f48788905b105c12341e593ee29bc598894503c9109e0908d0f084e2afa2acc9f71692143c59884410bd61562414cabd0d3e242210ac8f304291eb63d6882c84ef2ae428082771631209e1618b989047112c1b148218dfa349c663481983e230da40bc1b30b3d204668f8665164a37ca3ffcab907261b423fec97f15711fce4fc87588fc71dfc3088c9c8fb72e9c55c47c38dfa332a3dfcac310662a521dcc3b919be31ac58486aa8f7b25541b3479585862b0a3c3c945035d1dee0118c22883301ec20c476998de1bf46634765995630842e287498b7a1a5a3a3cb9f194e39623a1c37b108d1cfe19a8a6915e11ca666f8ab305711c7649f892d1251085e6638ab30a3504d609a82168e1b121c5ec46f9933a268433346f58a82238233fc9e31401197e029865e8cef23ac33b867e8dcb187457c41d593c60752131c25f04c6208236cc6f51501) (ReplayFast.packedGroup 6 0x2b041d78ab9154e21444f288890cfe1f643ef854b0ec62aec12c87cf03522a2454786e91dae399475389551c7a2d243f2814317362d643a682bd1a9a3adc2aa8ce1199a044a07ec14502362b0c053869f14de02ec4c4800f15820ebc428841311ba279420688890f9e2ae455d837b0f8215341948323064e236c5a4839713ee021c45888b701fa14341f88a77036e0f820a2c11b1586029c34f8a6f017626246bc82530ec60ebc42889e50f9e22245448a8f0dfe25545a4861102870a842ea868517fd02ee55f811b15722b0c0078ac10176105c09b814306121bec42841438236264455f40bb957e0dec08d83670176375c3708c550512330c15c858909922b0c55c8abf1c7a38a408d80a714de1f3c6f58abb04b22a9c76b8e65001e3a9c5608955072e050c18583050612127c0d48b4905e6021c2b189f908560af407e8eb70aaa310c666824519021f643ef854b0c1e039c6a68b1719c20d1c3a88e510cb1050e55f811b132102ee5618ab9001e2b0455f82c502860dec05d8aba82872b0c18486fb10fd046e0078ac115762ae408d89550f9e029c537814311121a7c4c483af14a22b0c16182d305a21fbc3b181450272105c4fb83f5070e10bc0b28355045228e40d585d503fe1b5c0738231021a01f43bc83f10caa2c5a0d5c139094a07b404b4145801e2b0455d8ab904b2046c4aa8bbf0f9e029c5378143111206a46668d7915121a7c4c48ac305862254528894112a20b4c16887ef154e3b5c7328ea7028a28e411c81f5198606aa0fac1f503da025a11ccab904b22efc66187cf14de22240d48ccd15860b0c16982d10fde2a9c76b84a5035607b404b422986460c9c3b9845c82cb2ae40b28ac083eb17543b18a510d3e21ac18186d70a6222fc5ff868304521b0c1e441ed875e0a9408f84a70a0613a442e8c9b103d06ae7138c5505120ae42c484c90dd21b846eb8deb029235342848e3d09021f7c640854b19c23adc3324165953e025a0a2cabb1586003c46c8ac082872aec55c8abf001e2b0c56082d105a6236208dcac305861fbc0538a6f0d3e2aec55c8259001e2b0408d89891af222245288a8f15121d8c0b2814506b628e40a1813906b6222416887ef0f9e2ae412c861505e6340c15285031692129c13888610d8613a425284c11931050e1d7888914de1f3c46d8b490356021c47588e70baa20040a189a5132a18320b2c11b15860b4c1688a6f0f9e2aec0078ac111b6021c3268647012d051616982d111b1046e56182d105a6003c5608abb1572236455f41138ea220244e684c5175e31cc2ae40a795762b0c0078ac1014e003c5608abb15862ae416882d30236044c189809682272b0c55d82d305a2003c56082590226025a08dc11b15862aec0078ac115720b4c16888d9157d029e0a289550f7a0d8c0e280a6828b2ae45618be7157e003c56083a910a2104c2068a6f15761f3c46d8087028a114422c8c29120627dc2b180fd085e037c5f8414595722b0c5f38abf0f9e29bc46d80871112003c56083a910a2104c2068abb04b20d8c1ba8397032207d45f88a83196a07b411681651071046e55d8ab90f9e29bc4448ac30fde003c5608c4902360ea411c8ac3028a2aea11cc5590357280c0d7895d0476342a08dcac307522ae409c811b047227dc1fa8387010a0c4c0d580fd085e119c58b40a786220c4c55c84950b26013405380ce828b05146a346e389360f6234dceb7101d172675585c88d1b37ac37087de8cff0bac15c85891902310c12246779bae1d2a332c7510cb31f944e68b9b175e202463984c50abb3b3c1ec86b109350e9e2ae8e5b074d111e72c84468c731e84766460196fa20322edcb7d1d81174e4ef880c8b93277c76045919c96397a2a4ce490ff114ee7248e5e8a4f1f443ea44c98a4e1f4a005c00b0fa51316780881289433c043d4449b9e0215221ffc3ff157d107662382908783006457a43b591ce19da1ccc013162501c60388abc869b222c55f4325905a2b0217dc3a9115d07564328abe822304440ea4135826a2af2119c41d046506760ce8398856f1994491424587721322117c227192107ee111841882f70c2403440bb953e02ea074c17b045e091407481fa83532ae406d8183808e20e2089c085093614ea07ecab901aa2b9c28186c8801f003c5614051856e337a015c54b0fcd003e007802b00a20ea434f8bb280e31d7c346405180b200ae55f84c5059616442628abf06f6003c07e8ab9157619641da83071a121b8c01582cd0c46212417d80870ca500ae07e8ab9157e0dec1e084c505960c1c250800f0dc6342432c83af15761d8c2ed834d0496278c08983250d3601c40a58051005613b454c40719572188c03882a50f0a2a443ae40718bb61d8c1da8abf075e2ae43118849054a01c417d88bf0352021c5ce89bb137a060a2c8c92b0e6a22944c841838b4e060a1e0cabf06f6003c1d4892b0e6a22941e082d306c9131607e89631571003e07e8ab9001e229c3e789f70cb2090a250c57306c9090e4a984d2801f03f455c87630bb635f40078a5f087601044a988930f9e19fc32585c90cb2267c269400f8ec6176c6be89e301fa2ae455f837b0b2229344b3807b04862afc55d859100f61cd44b38a4d06f61d8c2ed8d7d13c603f455c830708e61964198828f100e0f6c4c9800f06ca34243f7883303ca))))) (q (q (q (ReplayFast.packedGroup 6 0x294c172867a900b27dc34c88d482cb2e6c0b248018dd233ea3fdc131094d1fe655d860f158502863708e29197e028217fceb705fd1f9e2758518879f1cec1e747e5875e1d622e9cb030425059663985d302c91f5648b85928fa737ac6a587748fa32ebc65e87d08943152c72289cd17362e846aa87be82cb1d7c25081648f7f3adc3e146e38b921b8a17fcceb101e13143df82fe8fa339145d086a90f851b8e30086e28f8733ac40784c507b21efe24d87bd8ebe1d943828a548dc713143af86e28c733b2c38286388f532f343af47a7975e1e8e639875e8e0b17e4753400b8286002a34bc39b0015168e2d1800a8287050c2d145c590f61c1434b85c48f432e840fa86591c89113e71e844e8c7b273429a86e90c79113e36d85351c8a113a3cbcab912a609da3c4ca0316e91e164a28c0c8eeb1b843a547699bd633043b4440794de05742034773847e23823a0c6e90e810c0e6f583028cfb3adc52a458d8b1a19f234cc69916760d3a33ec587096d0ed623d867d07691da637088828cb31b8436d46418dc232f231ece291979107e71e863c874721ec19441ff9a1a07fa13dc74f04f50a8615086588733107c3208de1074500360068398828712b40a181708e531a1c14487288ecb3b446c844a19d9e12823afcecf1b211d767568eba8c0f378430344c59dae131235eced70d7915266b585488c7b18f42a4454b8a9615223a5cd6b0fc91d2631e87e48e8318f43f34245848a3202378cccb190118fe378863e8dff1bc471946db99b638ca335c3af08010f0611b82230ea50e1e577838683ff19ac0ff417f8cd605fa10bc0210781045610b8c308123024455b4111822a044236cc01512b519ae028866a8d1b10fc34646d7830e1a3235bca3f14ca28f2358c4f910b51a1651f8a6514750e9e71e83a6846b00ec11a4683914225bc2a745d58f86175233fc7f51679068e33786730db101460288170834306840d187be8ccb0c644fd459d93ee1f3c2ce40a79c7a029a32fc50310710e5666a842484f72ae43bf874d04f505fe1ca817f077115762ae8a308cb71a9441946598f9e29bc560841713ee0584667810d09ad195621b88fa8c7729bc4b38a4b1112153a2aecb87146d098e4b18ab884bf2e84462855c84ab098c12a85a48493097c12485a48c1b27dc764855713320c622edc7cf0bd629bc45a45d59a56303a2dfc429081a1d6210ecd39043a2b3a2aec79d101514d667c85908a272bdc19a8d930661029e6aa80a71a91130e547878e8983283414e44bd985606ea244c9f913650d1e1658346890325541c981ae800f0fcc00385be88ff1304361437791661e221b7c45d06ee0dba233c6b5114628c21b5c37708ba0daa209c4f71619101e27988d487fb141c0d643f9911222ec3e081d087e30b2c2a643b99a1a330c1dc8d1507f2343437e876487cf117436d43e195260e4c479430b9576348c2de830b19f9017602e829287a7140c37b43c992ee34a21adc2cb06b50e1e5c98bfe86b70e4c2a643558a8214d21a4c10709290d1e0a7815109850d060ae80ba85df1a24177433d8a2a18ec5684337854a0b62199ca4114c50cae128865e8617335418543299a821d241fe432392a21d02185ccc30dfa1ada0b3cec90aae266c0b34303927e38c216cc9f7097a3652150c9f712ce26ca138c9f70b51090e2f182908477140434c8bfa8473259c408422b9d5a176a110c51506a107fe55d86fd11c907d66f5879683db17e42e940a7814e2db20dbcabd04420b620d5c7cf14de0ebc1d68161088220cc3e085fe83531f3c4fb84f9063215ec3f787c082e312b46b3416d8b462bfa0b2c49b07b1052603e8774828b0cac14e4143828a0ee207dc0fb071a2f5208dc8e90a3d037619e8341159d029e3d3879a814338a4412879b0ed2150a007c0a7001e221405080a7001e2a4c13c802281432a4c17a407782862774361406987ce144c1f0400f814e25fc0078abb0d3e029c549876310e22ae4029889b07261a24066400f814e003c560869f15860bec44d8a930ec62afc4a287eb06f62aec438811b02921f3c53784890d1201a41b0835d02c901a655f822b0fd62ae45a4807701be037403489f9190e1e1c1a382ab15a501a655f806902922474203883310fa12ec1e980a082cb2bec0b8411b814e1a7c549811a828b2acc5a7411b96a2196c3d140fd9c8a11fc65e405185722acc0284077957e238c5018839035203f455f807706920cda07ec50310c21294155829306860cca053c0a7158603f4020896281fb003c56080fd15862afc08d830506120bcc460411b81fa2afc1bd897881fb029c07e897512ee1fb405d40fd81fa029c4a987cf1586003c5608abf14de046c185849f060a0c242a382f30ac61fb44fc816d048635d44db411b81fa264455f4113923e0a4207ecac31afe029a05dc95314c21482053c0a7187a029c5618ab907262afc165854c814f31541448abb157209645538ed7158639940078ea7158237ac3e780a70d3e29bc08d80bb0dd2262446e88891bae06a412986e119860ae42c484c901fa389c33f87d90fbe152c0898bbf199a38f43f28b9b028a1d44670860f1a9905163748e3d139a2ebc2e984c507b2126c3588ecf1d6e31ca089c0fd1c4e37ac05380bb11ba1b846eb8c550512046c561869f14de26246bc825319860ae42c484c9001e) (q (ReplayFast.packedGroup 6 0xca6686839b19861bf457f86ab06511c463d28a77142115864fc85608d632f4c55d469391d211ec46888d30d261ac2385c397091e1c4235fcc15179d01262378049110d1af645486b51461003e0078ab68d5b0ae466a86fd101919ee1c1837b0cf62afa347cabf05061aea345c195018d19f668686fd065119ee56087b9128d088604c861104410e8e686828905c21a1c57f8cd519861bf469383a2842737ac109404385a6052c02146398b261ee44be45db80823352109cdd70fbe084a239c07501b21de221bc37b0ef10c9655c8aa7189a31540ff885f001e33520eacabf06f60752060c26701820c92177c75d0eca18e4177400f8072003c55e43e5894e153a02cc05912c62ae21a3cc73068d0ede639875f1c8a31e4177405980720edc0f28abb00b20f9455e802314a222240ae869f167e223c513829116620d344b685eb03410f962a28039157a27dc3e7815d03ca29bc01185db082e22241d4830f164610dc239859d020a333c1f245db94a222242a28039157a1564308876301322cfc414888f0b3a2a3c3b8829100ee0d32234ccc305d6359c37e8cd51a9a1aac3c6405980b20eda21bc7cf00722af44fb84370a8a2f9c68787ef12aa29bc2ed84e308d212022cecbe71a1e1fbc24043b79576151401c8abd157e0c3c5f38d0f060e2c8c3f788f712aa0a9c1db867b108229ec4fb87cf0c4615642ce8ccf082e31b233dc545157e2aec1878b23054e343c4aa8be70fde2b042ed86228ca719f43b2463f93ee197427345f586c2110a12ec25d1a61170e660839c87a71b4476486a3199a26541e9454580722af45498039157a008c59f44f1856e2c9468f439d91060e7431f433d9ca2394c38488f511fa204427589e90679139e3f58945094a1a2a25dccd50be9115e2bb888e888730943d643ff957a1a7c5498b63191e15d459f43d38252049455c80d900b6033c12883d2879f330c66a86aa86b7355471e8e4485fb33ac17e42ef8d7a0bba1a3cba105fb1d7c52a86bd1d960bbe35683d885db3304159c773073a32f213dc92f11362ddc10042278efa0a744fd89390b8506be3e7885909fe14fc53781ae843725544a284aa842729ac37083170ea227343e841a5920214520bdcab90a021ccc48989d482c72b0c1618bb080732b0c0bd8abb02c62c541768c2f04262b041778abf086e2ae421d834700720ebc5b0829f0c9500e656182ed00722aec109817b02c604fc1658c2f15820bbc3fc81a5162a2ae455f82fd07fe089c10d825117b625c45608a5f15721a7c01181531a7629bc159889f0e9a09ec5a18544868f2b0c17680391576084c0bd8163027e0b2c6178ac105de1fe40d28b1515722afc17e83ff06c625540498ac114be2f6c34f81531a7629bc44f827a85fb2afc21d8ac114be10dc1258573110a24bc33d82fd0bbe235c22184e713f234cc2a942ef9a121cd201cc21302c605ec1768c2f158210dc5618abb162a00e402c8abe807330bc5608ab900723422176cabb02f6058c5618b1512c62ae2117cab9053a256400285031949058e3fc82130c2205ec561869f004608bc165855902c62afc52888890132024c5378a39049a2ae41c987030aa220444ee8971068e2a4c5568a0d11e2129c392834c849b18443bf887482c70dec0b187fd1a1108be29f817b0426008c34f81e50ab2223c148822f0ab214fc1bd8307049a1fbc5dd8622849b0c1c29f8be7154a1fac4aa8622845f2afc52888890a6225b43ab81a193ee1f3c1e288d109f2134a0bdc2130d3e06840bd8153045e241455f422f9586054c09f82cb0d3e0c7449584b515820fc4006845705da158a0bdcac303420b2c109869f15761fe430883cf072605ec44483c305ea0d6c328873b0e9e0e242ac8905045e154433884710a0613c44868c83094d05ee55d83cf049a06841c9821315860b2c55f83e107e21a3c0bd8cc9113625fc1828b0305de1fa21e7cac303420b2c10987f915720f3c444822e879f1fe456181a10596084c55c897f0c2214fc55f800d13222c7c182892b14de2c0c56085810d322352117ca510c221dfc27a897f0d3e10ec5378905094e13ec238866d08f6299c35f89550a66328a0d0c22f157e2944109869f15762b0c3fc888914de2ecc4828d71079e2b041d7874f0e9a258c55c84bb044e04fc0d0870a897727dc55f8a510ab220ac44783c5094d08be1098abb15861f3c4b18ab902f608bc5608787044e04fc20b84bb13ae20cc14287c10ca6158a3c3cac31576258c55c817b0f0e0b445818bd28f0f2b0c55d821312c6156429f8ab90f9e29bc4fb87c109c613cc50186af0b222f4a329c2bd1535188e3e78a6f13ee138c0d7c4f3035d16fe44d8786845f1cd432a8591053e08bc08845a78b7e2b0a109cabb0b4e088c10945a7957618542d3831d14de14fc1dd87f9100a2ae22d3cabb12c60eec55c4591829e0544589817b10650b9650782e4828b169c0a2424984922a02004ca6d13fa002222dce27157e1e742c88baf0f762f1c3e140399586089c01c8bf308b6252414f87d70a06204c329445b88b6188a409c547171917d66618820827b0a74540813c8a7717e43af40fd9c4e2afc4e6853b01fa17d2408c4eb0ce2262c259480d9a4e1712405c10f09b90bf65c6843705f9201e27d84708e672ae44a68732896713ac259467b94be24bc3dc896085cb) (ReplayFast.packedGroup 6 0x2ae40e48abf0a8e0f241ea4175803e259c0278ab9039234a4409861d031d007e55b854500c2013c55c877f0ae6226c00f8ac1082e11d41d4810d0c22091c14785371436141455d87a502e9072e4b48290803f007c0278ab90392150413d81cb0496235c280863e84f7013c55c80610efe184429b418f8a8e34a45c685df09d22aa2061c141005e030c54d40d18e4a1a4a035c1f300ea0c82027c04f00d602f65498411026202d644a83fc80d701ac02780b5089611641838ab70a8a08c40e48a4b0f7218245bd89e3036206ec5a58c2b092a0a7c41740b58bea2b02035cabb00d62b041d48ab7009e1514060847504620644068804b037a11bc01a80b480d7013c549806b0d6619fc13d406b95263002027cab7157e013c2a2830700d62aea027cabb156e2afc1bd823100f6063c2398ab704620dec03d80bd11360ab4027418f9302063c560404f956e08c4560804f0aca0aa414942ad8d3e2a4c5268d70855322ac326821684c3043438641c9913629bc19c41c182822a6a0bec4210fc503465498885156e15140c8823100c2034c49a8353012605f420b8b3708ea07041378b8f119a07240e780a309de182c068417d956e0dec49a888515822ff452586eb11d22adc04980d31526008c600896704961ad42838b0111ae1224260406b84622afc035837b1ae5034e069889b06b20d840cf850e81a70b2c4fb80d30396279c3c286af0bd6133a069c17d15720d7c1658b510a062adc04380d301b603643e789f70fde2a4c53785bf05560a4c55d889b05a20d841698ab70c9a2a7c0278833182a2ca20bec2cb12c501ae55f837b1681007e55d806b15822adc007810d0e1a2afc00f81911526064c13c84110aee323a035c01f03260644634401f956e08c400f82d306c20b441ac806b02fa003c5bd8a6902f22d020bec01f05a60b440c7806b956e003c1188ac1009e043420b809702fa01bc63d401f803e01ac0c782610552007c035817885532adc007823106f60c1c5a0803506f617ea130c01f00d62afc0bc418f8f9e31a444d81310d661ad45a2417990a62a4c09884a280d72adc11881391582013c086841702f2057c428802f031d007e55b800f046204e400b801d003e29e462d8057021e040c560848b04c20ab423c8abf0f722f8c4f282a905a601ac41942a9920e25c456087b90f9e0aa44a283af0f0621dc3f58180855b2a4c1564261891610c455b82cd0596003c118813914f2316c087810300d6102c13089e5055a14a45f1440b84c2102c156406b80d60c2424a863b157d09ce00b801d003e015a027cac108460ea455b8d53075e34a4211818f099a2adc1698a9b1aa62b04549829f156e013c17d8ab918be09cc55f4423956e354c56083b1152622443598487157e225413d43b19582105c0868d8f1445063e55b8d5315820ebc1d486fb031e2a4c537889b122a205a064c47b01920a721d0cab918aa2a9c02843758a0e179a190c6ed0372122c0c98a36817f2f7c05f8356862b22245fd43118516037419d42ad91362f3a09ecbc50279084630a86110421098655b8a93157a04fc2ad8aba841f09443bf820e80bf0cd4534805f15e107f63708d1e83f7257c21141f991ce250c25b4199936a29a2033c26117b901865618ab7007206641118067157e0c1c23c837b19c601ec4a589d103aa018439f41e788d61234232809283b720dc14841c380822b1208dc4a71346319204ec66d08e1019e1568ab7013a2ae41ba850100ce0c4418a83131606254c5f589f714de1f3c53381fd16b5019e1ba89f700ce0ea40cc8a4314f6222404e8ab90a020ab40fd85a917f5019e5608067013a2ae408d83750a0207ec138411b855a027455c811b0a820a7423d832082370ab423d809d1572254c28081fb156e046c4428d7f0f72258c1908be71496357c334829c8237027455c850112a607ec2cd82ad08f6292c28f829d17ba076c4e8875680cf2aec560809d15722adc156837506260c4458183a103f20c4c1888b03062a027455c895306ea14040fd8ab70072066411180050f6e046c474808709220ec436e831314d217f40f381c30bee019c419856109c107e65f58315060e07ec25f8a4b1572254c28081f91aae0a7225fcd7f157107e655c8953158214042b0865d03f216644b887af0cc10ec64da8c8c87430c544a983af13ee1f3c4d986f508f60c8414e4375956e183c55d42ad956e0ab43078aba855b2adc156809d157213d40fdcab7013a2ae4128877f097d07de0fb8aba816721dc540829d0bd61a9a04ecab715860274358803904462afc0ea847906f601ec4a58335017e11bc21b409d813a2b0411187b9149622241d8837509da07ec275847b01650dd61ba86b10742027456087b913c60e2643383890a190ec6095809d1582292c4f1812f024e175a1d0c889013a2b0452583750742278c35882230762259c33d43b18f72278c388836487431ac41688abb153e03ca1bac6b106fe209c1d0809d15822aec1dd8a9f01e600046968a4b0f0a2fd2156c6150c222faa04ecabb15861ac454f8bd308ea066409f80f3055a0544073861500020b441d8868f00720eec04c848f00461ac40cc888f013a0574290829109e614f424888e9150203d439d87210e4a09e45ff82af06ea2fda358c31106261ac45818ac28653343466182eb0dfa2d3c19486ab10f5))) (q (q (ReplayFast.packedGroup 6 0xbf2045cabf1ac234241bd830717ce0dc403d848d091e067c433837911021f3c4fb815d0c46041c2068ccf09ad015e37483111a1a335434b839b1cca2b0423a8ab7009638f40c883a91d4e018455e80231a9a3adc4988d6f0c220b2c5968c2708a2375c713850901fa286c50983c10dbe1c4c10487ff04a2338402b808b0bb20304666831719862e6c37e880903bd03f61888d0d19aa1a5c0308d4d0a122adc1658b2d1c4e114455e8ac10c221ba41cd8e3d1d4e008c75b80fd024e04ac50785eb0aae07f42f58a2d166107f62218cc315fe33842ec8317173620240ef8a27166103f675386e9156e0b2c5968e27158238f41888d0d19aa1a5c0308d4d0a120e6c55e80fd041233842ec83171736348c5378a2b0726097422886111112039c23a85bd0322008c75b84431986026437e82ad05b625cc6108795139a2ebc639880f0d560ce43bd8201049a1dcc52b8e4512862e8400382fc83d70b6c66a8d4d0d5617120efccd51a1a2b0423a81911a9a1b7c1568c5505021ab43b98795067220041ad40fd8622343466a869700c235342848ab705960e4c3818b2d1c4e114455e8ac10c221ba41cd8e3d03223a9c0118eb70886330c37e8aff19c2176418b8b9b01fa07f45138ea70dd2389c71e8d0d19aa1a5c6a6850907361bf416d8aff19c2176418b8b9b157a22245608475032229bc55b8237107e1c7c35585c50f2a27345d78c73101e0ce412684f503be14bc0f584930f560a4403e829f069206ea0fecd2f0b2e31543ff82511a4e1ab4045877b0f2a33343b989cd10120d6c1db40fd9d4e1ba455b82cb165a389c5608e3d1a1a335434b80611a9a14241cd8abd08861bf46618aff19c2176418b8b9b072618442de8aa714de008c75b88450dbe348c1e98c5518860a0421288090d5a0e64303877303fa1e7407e835b068d0ce655b8ea715821ffc1408ccd0ee60eda188cab71582018455e80230a8a1a7c02c89310c220b2c5968393063a2afc3818a51088615643b189090132154c26387810ee21b5403b8742831f20940c742f19a262d4a16fc78506810ab655e883f0e2d0aa62a28ab682fb080455f807d09de26d433c893711d223ac0be420194de27d426141eb8bc6106c3658492839b289c51686de83931e7c0c7417b9582278c268417580de18bc241864682b72ae44a4835480cf06440c98c6880532b0409880290c1e2af40bc8abf06f6183c55e8611001e00243078abd003e2a4c0bc8abf00f6226c03383af02ea1d4c1e083b30d6e1d9c4678b2b03762ce4087830717da29b4100892d02b60ba2033c60f157a05e4033803b0a0d019e55f800f0c1e2af454980090782019c5a084511ac105d63078abd0076141a08ac68311c6122c3b640679526226c537855c80532dec55c80db008e183c55e8611019e0d4c54980091572036c3078abd0c661d4c01d850680132aec0ba8193005215cc4d38abd04461cc41288bb5029e0184013821f042215c40e685010012045416c8abe801300a42b98abd007200240ba819304461cc41288bb5029e018401389a704220eec2b881cd1242249c489891b02f60dec03d845d090e29a40578b38801305d40c980290ae6269c55e8223003e084439882510a02231c0308009176a053c01383bb0ae2073449089271226246c560882f0d0a05ec0e4806f15820944111803906f6117425486a516562a1462c8087021e166c2da85b315a22784658806683930aa4000815d052105ee55f8a4b0cfe07240bd8291150207ac1a841159582039c127822300720dec03d845d090e2ccc376831107d60a2c0e3840d07c61d6c37d4029957200a40ba83bb022a2b042bb82ad18ee2afc11642ad80522ae41dd857702ea0794283422d8cfe141a0e4cabf11d21a8208ac02902ea2ae41dd873d0e5e15dc490891b022a072400280d301ea1f3c5378a02822b05d455c83bb0d3e00a42bb8921123604543ff81c8822b11d40258ab908de0ea41dd81930bfa0a4c05489eb0106072455c8c7707262afc3ed811483930794283411591de1244369402982ea2ae41dd869f055a2b040738ea7154e315400f8c430e8a35341dc8cc305d60ae42c4824519c216f46868d6d1a46045463786070aee141c00084c9087e186c37e82df0dc228943ff8deb0ed233040148ab9077605d42bb81cd124e02d2014cabf1c520dec03d8173086e107c181827b09ca38f411685351bae072401680291c8a10f404b838f072e33541f983a70dc50b7e55c83bb02ea15dc283892505be0dec55f87ab05e10b7e1568ac115720eec2bb81750a0e1a7c39e8723039a064c490892512360ce42fe8a6f05e2129c3e681b3100617b423784e505be19c4336878886730ab45608ab9077615dc0ba85071242249448d8339142a282c17887cd051e013c1accae105aa238a19cc17515720eec2bb81cd1242249c177c4a717790ab655c83bb02ea15dc01d850685532af411185d282eb05d453740a9831a02a213dc0db16b9091e22e868e8393150c370844e82eb249c49081751462072449389210aee28c42ba84a6839307242b68571094d072655c83bb1575068e47481a30f961b0a0c7c80f05dd05d603080231579034e63b81c3157d013e1bb88e2803f007c55b8d531575007e55b801f1526013c55c857301a605d4560818f18be12d43bf861f082e19aa0c7c01f009e) (ReplayFast.packedGroup 6 0x12c0688a6f014a018455e86110226012c0398a4b1112034c55b896707263144498882307061bbc22c825717fa01f454080ed015a08dc36580b30dd9034604c80d0827b3a940be82cb014a01cc0258a4b12ce11340308abd0c22044c44480d3156e0e4c628893110460e0c36e86ef08b21ee404c89d902f62ff439286cb027905f603986e91c7a33540528cc305d6359c2d186fd0226389c02580d31cca2adc2fc80611a9a3adc6f580591a1a0f3c366878d0ef6338434682b706061f4c4e68e4517362ebc5d0880905f905e652589670f72278c42882d305a2025c21c887881a3259c4fb8441137626cc3e78a6f157a184444480d112ce27dc22089bb157a039444486dd0e4a05f2068c36712aa120438081d114060342059c4b30165015e0258061157a029402b80e50c2227dc089807312ce008c44a817d111e141c1488a6f04ae128c17b817880af063c4f280d3156e015c0ce82c5093106760398ab701a6012c4b38113111206740e888e914de1f3c5018701013e20cc0308abd0082079452587b90386301c1b283830dde14340d884eb09d222fc32583750539070e039804b0f722adc4b3819d0e02021c3e78a6f013e096444489f70b260e2c11c84ed0bee26342f2838880af2ae44a98061157a01cc02081e51112012c01181c300c22af4011804b00e626f44dd804103ca222402b41c392ce074422088eb13da015a0cecab701a6012c04f883300e6255410d8d5106ce301c1c1863880af2af455c84b100ae074442788e70d862fe45448b34831f27dc039804b12ce063c36c810f020e05ea0c7c2a70226012c039806102fa02940308abd0c220a9c089804b00e6292c444896700462254447829114de095c2978179094505f655e8611149622244b38023112a223c28382910b9e287c09980f503b214aa0bcc71f01d9049e2558955113902960c78179024e2ae40258073156e1ee40498113149622244b38061157a008c5378963008218440728cff0efe315c3f188290a0a14bc11b817d014a06444ab4179824e2ae40398ab702f220cc53787cf0d72021c41e4127956e049c0bc818f153e20ca0c7c04b12ce06742fb8b3082f30b4c0258967092a06742fb8b30824f012c4b38127033a17dc598412782f20c4c6038ab70126125414c81c100b2140c4fb812682f3034c08980731112012c0308abd12620d941b181e507062554302870109c603942dd409380e6024c55b416785ee0a72093cab7013e08c40c8804b00e61ee4525888901a6259c364882305ce1c0c4b884ef0979044e55b80d3060e29bc1bd80731112012c4b3819f0f9e07444138365116e1fbc4f1849d05e103f655c877f14de15042af8bc90406044a06fc7cf0b49022e55c877f13ee259c53781330f2d01ce55f8307156e0dec069804b12ce018455e802314de01cc30880e501161f3c0cf89f7026626cc06f859d09c613ca06fcab90efe09da045cab701a63422039c04b156e034c55f830701be01cc0ea828f14de0dec4b387cf033e022c55b8abf06f60c1c0cf804b01a6037c03981d5051e018403d8479066a2af4011803b01fa015c42740fd89621f3c4b389e30fda02ec2e882bf0eaa286452289bb127a2d22045cab9104e0d9404587ef0db2278c24e810f1382232411e85fe80e72adc55f8307001e075423c8191038a1a3c30183db050a17b40e7807281bf0b4c3ee40d391360aa40c88061157a2a4c55b804b004605e40988abf06f60c1c23c807b15ae1ec42838611157e01ec1e0805f811a017a062cab90efe0312052c77f008218d43168631100e2aba025c0a501a62b0400784750322012c55c8ab700c22af401189630efe070c2828abf046e0dec183807b14d22ce2069c061157a008c0258ab9014a073453780d318ae1dfc27a80df025603d206fcab9053a15044a981e111bd034e5148a2f0dbd029603086111579015e30b86190175012e0308abd0046015c549804b060e09e455f404b80ae018455e8a93004609e455b805700c22af45498ac108ea0c440258023157e1aec1bd8c7700f60a2c0f2878508de141c3198706813f0c4c54f4057956e2b0402b81c501162afc44480d30f9e079412c870b0622039c0c88a6f0752018455e802312c627dc0ae888f05220a944198851081a029460384950b26013404f8838814b022c55f819103ce354458b865f0d91027e052809f01be03065f886ec81170c3c591405786222adc56080e708ea064453783a901162adc56080e7032229bc0308abd0046222402b81e50f9e057404c8611111e030428382911bae0bdc161882706e6086c25584510e0207442308397010e03d40f48d770e49030602b815d13ee1f3c0f28889158211d455b83110096343471e85bd032229bc1d48ea700c22af4011888f0a0e0a4417b80fd19861a74060826704de316c1498ccf00fa1dac0018b5308f6285c3ab40fd957a008c447850702ba0a4417b86fd1cca1ba466a86971a9a0e6c4b18c5515fe338434686e11bd630ec3a58b9b13ee1f3c4448aa714de3adc0f58d2714d6220c4e68baf18e6203c07e8deb0dfa07ac5358cd513ee1f3c7328aa714de353475b8a17166217ac6918c430b3a07d4163851d1c4e19643ce818e81fb03f45138b310bd61dec2ce8d651c4e19643cd879d104a072207eccd5157a184437e8d4d108a059c6918c430f42)) (q (ReplayFast.packedGroup 6 0x26a419940658d860742025cac30093011401180bc808b008c022804b013e22240498d71014a399455b8087009238f41fc8a6f0dd2258c7138657157231541d78aa7152a2aec7538deb0dc2375c14480391a1a0b842648cc315fe1f643ef831717361bf4011860f19aa0e8c3a889cd175e0bfc5d08e45197a03445354049813e012c0118ab7184e010430880451112024c6888a6f0cae0ebc0a980ad06ce0124092808b1576008c55b8523013e01140498a6f0cae02b41f88e27010e375c01c8d0d0082335434b839b02a6330c57f87d90dd238f430880a51d4e399437e8c5507a60e8c2ec83171d6e05945d789cd01a21e52024cabb0092019427d877f0121012601c818b122218440738223009206f40518005053a0324059408b9112022c03240d1988607ba064c6710c2200e43908bff19ae2aec5af818b085a2fda051c61101ce00e4111866d019209443908bff1576043c0c58bf70bda06ec1be80a3039e2e8a064c12f01e902b653780410c2222244aa83931572019427d877f14ae024604e824c810f184401180450096027c44480931ae2291c68880a5156e039c01c837f095610544aa8a6f0cae0ebc0eb883b0fca1fcc0a7820d041603dc0488087192e2ae452b86990499021e53786110f9e07443808a0311d2021c07a87e30e4a2ae455d82af06e6047463f4093912a024a052c0230c75027e011863b1581012e0258ab90fde01140118ab705960b441698197112a024c04f8895012627dc3088099008a008c55b888f09fe1ce42388abb0cde03cc54f88a510ba0c8c6b88a4109bd027e55d80f3054a06b2049c74518e9012e44a87ed0a0e0b2c44a87ef156e2aec30781890c2227dc3bf850103f622245bc84f5069e14e44ac404581262a4c561874d0e761d3c4fb80b3156e01141c18a6f1112223c4b18ab901a20d3c23d8b6f03a2021c4aa836705a22aec42b833701e501163a6873b158602cc0228ab700f61d3439d822300722b0c05989f7004629bc444863b15821a2c068834f08f62dbc0e880870cb61f02022cac3008a2adc3078aba808b2b0c049874f111e22244fb8a930e9a1cec55b834f008a04b43e280ad095619943a6873b025a29bc5e0847b140e210c5b781b105b1011639d89f70e9a0d3c5b3874f111e222444a829d014a027c0228a0912aa032445981d0808b1cec5498ab715861d3c4478889112a2ae4022873b13ee1d341a7829d0e9e223c5b3804b013d01161b3836905a2034c15385b910662aec022885681a70a44152834a81a32b0c3078aba816727dc4158abb0c1e2ada056c7c513ee25542698501157229bc23040a583120e7a04fc02303c6129c537854e80972824520848b0e7627dc3a6834f053a2adc44a874f111e2a3c5b3847b05ee0a442f88abb00960882049cac30e9a1cec0208093025604bc07a409395262adc56182cb0126019455c8c5107060e4c02483e111121d3c5448a8f16ce027c3388673014a02cc2458a41141214540688223007200145bf807d015a2aea068c5ef053a0bdc0258aba81672a4c56182cb1112024c0328ab907c231441c1809f0ce20e4c5448a8f01661d3c5b3802303c6129c537854e81670a743d98c33086a0692025c2230072062c059818b044600e404381d3172e1a4405187ab0376012c14840b3896e09ac13682910836043c16b81bb03ee0522056c18b18f5029656089671496278c5fe844d0bad027e561804119aa2adc01c8d0d0736024c0328c550d0e2bfc55c8aa711121d3439d8b670dfa008c6218b0f10f619f404f8a6f11122d9c0118a871d4e3adc55b8a9315720e4c024874d0e7611c4281888701b233346b78dd719aa00e468686970736315457f87d90bb22b0c62183e11c4e2a9c73286fd00461ba40528be11575029666181ef0f2a00ac0b28baf1c7a273204fcac1150e1ee437c8b6481271d3c4474065814a008c032856b0e9e1d140d64065911229bc3bf8611008213d401180930402222453780410c221dfc34c866d08e2027c69f80990b0204fc032409f8082184434c8a6f0596046c2c0813f013e222453780230c221a6408d854f148e29043bf866d08e227bc2f582010346239c45c876105d2172c103878b0afe2f240ed409f8b5a2eac2838242812711ec12685ad0a0e027c29c809315120ff2052c0230c762b02032c6110d3227bc2f5877f1286160c42685a5034623ac032820705d1027e4448a6f0c221dfc23d824d0b5a141c29c85cd06a1024e100888914de008c336866f0ce617bc196824d0b5a250c2838ad10a7229041f2408b81322adc02086110efe008c30984fb0ade22f40a38ce70cda19bc339832d14de11ec100894312aa09342d28ad10a9a1c0c520854f03ba266415840738c221dfc28088c713ee29fc331865d0962062404c87ed112a0b642838af316f234bc29c862b0c520a7425287b30f8a206c49b8cad0d2901863b9877a80af1fb416c4049803600640248ab88047008c56140559c7a1ba465d405198860142025c10f0835008e55d8061157a008c025805500ae1844045405780aa2ae402b809300e62adc025819102f20c4c224864680ab015c0498073156e012c02a809f02f1015602589e314de012c0308abd01ca01cc4b38023014a1fbc16180550f72095c44789f7093a141c14889b302cd029609e8061157a044c03980d3156e) (ReplayFast.packedGroup 6 0xaa0a0c6e91a0d04ee71e81ee824f04341188b0b04dd01d603a81b881b31b447648ccd1336036402d832b019d041600d8ab904b211bc0c140fb8dd200aa065cab70d822b02040cea5175e10f475b8ac11d4a17e40d040718a021dfc238401f8072353428480cb1bad002e561800b12c62ae2005c00b157e222429f8039157a007c2ac800b157e01c429984a50a622b1c04084ff13ee2172040c00b157e01c42988895052101de23d83b509f221b43f3407180162afc5288757003e016401c8abd01321d8c3088071003e002c55f8039157a29443ab8059001e02643b1861116d219e403b88e90ee203d2038c45f00e21dc403b407180162afc01c8abd001e29443088a3901e9016601c8abd151e1e040b3401f80b2007a032c0391a9a003c2ea401f80722af43088039157a002c55f869f120a00e455e800b157e020417a8a89151e225400789f712ee01944bb8039157a002c55f808105ea2a24547800f13ee294434f8ac70a621d5c3e788e711d6007c01c8abd001e17ac60585dd0a49007e1e280fb076a13e400f896c80cb0194280877f16f22eb403889a915c61f8455585850b2a15a2032c039157a002c55f808105ea2a245478ab7035a003c4fb8eb714a206c43e78a390632183408281270436302c288886b00c9041601c8d4d001e335462a868702da33840058abf0dd2168c4b38ea71c4e1b846f58dd70a121f7c3a8802b17362024056875f18e62ebc71e89cc8103002c4448abe803f1cdc238400b956e0dec56181f7158227dc0ae87cf035229bc0d781ab15862adc00f837b028202040fb813b02ba06bc53787cf158227dc20b890b08020b4c0aa8ac3003e020402c813b03ee2b0420b840105a6242c0b18ab714de003c0d487cf02ba3adc01c8d4d19aa310c00581710dfa050c082800f13ee00e455e86110fda197420341058afa1bc4670831b1c7a27dc1bd8e650dc2041426b8ccf0e12188c0cf82291c52084c3c6415588ba0da415084808283003c01c8abd0ec6184434f8ab90a021dfc3f68d2f0ad6254c54b413b956e0dec0a0813b02ae055422e830d05a20d920d5c3af02c206ac4db8309033e17fa0fcce4504bd07de00f805900722af455b837b13ee258c49586551572229427f86c906d107d6441863c803f020400f8ac283df1d2c2a486e9113107366f58769198218f20dac809039906c600f8e64835f22942798111833e138a040c02300722af400786110ec6044455d8ac30dc237ac6a68cd519860bac37e8b4f052e1f7c3668ce11a46223c2ac8ab70d3e053c0be8d2f03622a4c5478771157231546a58e65154e0dec71e80810eea06bc7538b9b0a7e06a427981b50dc22adc6f588831a3e29ac71481271bad06d64e68baf0f7e2e8472281b50a7e13cc53789f700722af45498ab715122a3c34f87630c22156403b8905024e07445b784a71282032429e87ef044d06d671483031886125a0d7c039157a044444786548223016401c8abd022215ac5a3800f0a0215bc3088953152d04465618ab700122adc55c8aa718aa06bc4a881110072003c6618cd50dfa3534621885e8223044401c8abd0ec6003c3088e511ca6020447c88ff0ee203d2088c1111d4e06bc01c800f158638f47328cd519860bac37e8b4f0b46162435586f11a9a33843468deb1a961dd45cd81ef18862adc0078ab9154e315401c86fd1986353466a81b51a4507be3708deb0ed2330431e8baf03de1b8455b86db0436150a0f7ce4517421efa0dac4971575044601c8abd022219520d7c039157a15644fb853f035e2b1c0da84e30a4107ae7148e3d0a9507a666186aa83cf2aec69187f083bb25cc0ee41e58446063a0f1cabf060a1a3a0edc18d03b5078603d81f1011a085c56f83a483bf062c395880b1821077667e86fd198d076e13f864c816f0dfc11b80b7149e189c23741d78c9a017a0eaccc305d6359c37e8cd50d5621ec18541b983e606e2058c0eb0161074e11b82231a5d073e2f587cf116907363d480ac82032e6c08041a190120682080c809020106863d180ac82031e9c056405f80be0cc207dc1a1069903e608080f901f50206040833c83930b9455f41c38446164464841c180720aa41ff41b18072003c23440599586016455b41ad8d3e0aa41e140ad815a008c26241a5925e109a0d1c18b0439067613d8ab6817f323405f419b886e2ada0bfc17f01ed065e54986bc83230b4c0e0418f80721a2a038c03900e105f601c882882f725dc694417992ea17020b3c03910dd059601c8b8082a700e45c5414f80722cfa0a4c0391211051e1598302828b170c3b4413f85da0c0a065cab7019504f627e89530f9e27dc269412d86fe01ec1f3404f8f9e222453781310ff60ff417787f5009d04764a987cf025213dc275811d09a6104c4f68144822b2afc143811482572af401c8d0d095a0b8208ec19b1282178208dc00904f1044e66186ac81ef335458781fe815b02b41ec40d3832622945438abf01a30c1432640c992aa24641b340b3957a2c0c5da403980722ada056c49b0045029635a84ae81470bac1708208813f12b4366820902e20b840078d0c81271ad444b8d708123232c10c4057958601043bf86110a02015a045c54103f1021e44486110efe141c27d84710ce6012c5b38b350ec21d9c372869909ea008c1968a6f0f1e11ec4a185a515a2)))) (q (q (q (ReplayFast.packedGroup 6 0x2adc0bd8abb001e2a4c085880310c6064c0c5817916ee1c1a016c02d008600dc0148293008f2adc55f828b14de226c4a2837b0f9e0d62021cab900a62aec12c8083019900de0168041158500b655b8a931586046c55b80370dc238f46f58d23001e343455d85bd0a4e375c62a828905c208243ec87df18860e844b98d41187607bc4a287eb15722a9c0148ac3157e38a403d8487024e330c6b6851b02d229ac05e8cbd1c8a183c6a68c6f014e1e64354879b02f63adc07b844707220aac3114029956e00b455d8ac300ce2a4c021811b157e00a455b8a931586002455d860f005a00ec3f685070efe173a014cab901b6011c0b980cf06ba00a43478096805b2adc0168d87157e2b0c5608abb038a010c22e868f050a19340ba402d956e2aec5618ac11572036c023808915260d4c06a84e5010a00b404b811b06ba1a3a044c0cf1575013e55b80891b3100de55d8a931586089c35a86b3009e2ae42b980371582226c1618c710b6e055420a80d7053e009c40a8463086500de1138131045a031455f8ab700f62b0c11386b50d66013c55c8037026220bc219828f0a0e1f2444d894d06fe2a4c02082dd01fe2adc56182271526013c55c889b0c1e064c058877681ff29bc0f6811509160d5c14980ff08b90316113804f15721acc35a8c711ab902c641f848b042d00de11386b30d6a31c40278ab90ae62a4c0aa8abf0c22013c55b838500f62ae45498b57156e00dc00d8019157215cc05880c481af069c55b404f956e013c55f838500f6096411386b30d6a064c5498c71113629bc09887fb035e1074344848b051e0464198832f0c9201cc1a1846f0526011c1ae80d6809f089c35a87fb0046013a113c1dd15822b0c20a82fb05862142110c5770aea132a10ec107075a1b12066c3930199061655b8a93077505b6320860709e214d209ec88302d901e60c28b9a80e72afc03c8d888003012c3bf861109ea000413a807280e3008c03840b5804629bc09e86b90a8e02d203ac02300e900ce0118032806b008c01a402f804600ba0aac02302a9085e01184b88127008c049421380461282069c02301a50456011811480d7008c035420d80461afa105c0230641081e011821283ff008c22d41fd804615720fdc0230c7507e6011846683ef008c48240278046009a0f6c023179d07760118c6882f7008c0bd41d98046304a0bcc02302f106e6011884a8363008c2a741af80462ef20d6c02305e902be01180ae8357008c6b841a980462eca0d0c0231469065e0118a3a83231e44148411f8f32047a031c063065d06162ec85c70275060e55f8e270f2a05020acce3d02b105b63a081ea82d3343455d8d230b7a07720b3c715156d018e03183e882c318dc0b08aee82c718441558cb1143a11bc2768d8082c3043c40e415f8a860852047cdd7011e0e5437f415d8bb615f20acc6e10c79055e3cc811f8dfe07e207bcceb101e1ef405640bd9bd6375c3708a6b03e902e62e481ed0a7602b2048c22b0ebd023e6eb823f0ee61bfc71480410a8501966918064811727dc55c89530efe14040c48b790b321e5a043c4ed017101f6537831480e329bc55b89050366049a000c77f0c2213d40258ac3156e01cc0c480710cea18b4048850500022de2036ca6f08ce0ff43bf861100962b2c3b0876704022224537845309f6021c23889ef0cda11fc12685a50116268c1998ad080b32b0c02081ad12620b2c1c988a5034a02642ac876300b229443088ac314de15442d08811098e277423686c70daa1d5c361872500d901de55e818b15b62b0a027ca6f128a2a4c0cb804e80eb2adc037863b15822b0c20a87cf00ea0eb41d586fb05820bcc1628ab912a6100c15e885480eb18ec43f8ac0807b3b1c7648ccd07ee0412019cabb00662aec4bb83af112a2adc28184ff05220a9401e8cd500ea18ec5608ac3156e04340c8813900ee21e203accc31ad900ce4fb8ab90d9200ca01ecab9154e31546218b0e806700f466a8033198635b201ecab715722a9c62a8c43161d00ce55b8ab9075e18ec5608ac3026e04e41fa807702ee047c04b402b94de222431d8ac103660ebc3798487156e2b0c05e8ea70dd210a41f6842b1bd6002c75b8cd500663434024839b1a9a1b5c6868cd50736315457f8ce115722a9c7138e65188603dc15b802b17362024056875f18e62ebc71e89cc806b29bc444863b158206cc019cac31afe19aa017c02f00ee2adc31d8ac1111229bc093806f006900be019828f00ee2adc31d8ac1021a1c345618417046222543e789f7111229bc1d783ad02c20efc2a7815d024e291c03e806f050a20cc14f8191005e1844148850302be119c0b48a8f08060af414d821b034a00f2019c63b15822b0c20b810d156e08c44fb803300ee2adc31d8ac1021a1c3456184170f9e27dc4448a6f091606cc1d783e3199e242c20085e91aba0b4c18c8ab90c9a11ec240875700fa322411781d916dd00ce093807507be0f7403783af0df611040c8802f196e00cc0af40778c762b04561841713ad00f63b78a0711da11ec03b80f5030a2774392403595822b0c20b810d07be0a3c093807d046201d41d88a230e1a1f3c4fb88cb199e00d40478159007a0a4c2728003127617ca01ac15f006a00bc326862482ab222453789450c92013c49488ad0125050e75385c90d36194c056402b8dd2) (ReplayFast.packedGroup 6 0x310c5538289074216241228ce10c0e3a9c264843f0c36010437e8cd507320e740ac8baf00aa023c17c807c80cb07ec55d8ab700522b0c01f8d4d18aa310c55c8aa705120e842c4801f1986091467084c9087e010437e83250c3633542de8ea700ca3434140860709e203ec5cd8141175e01540a383991a4501f675b805280cb22240d6401f956e310c561815d007e353455c8aa718aa007c0048abb156e2ae456182cf05960e4c1f08b1b0dce22241938229031a07646cc401f9c4e007c0bf8064803f007c0fd8ac0803f2adc00f8ac3007e353462183a118aa0a242c48d0d15fe33840c3861b03f63a9c0048ab715762b0c20b80e705962ae41c987ff0eb2309c6b7842d1d6e375c2e380e30181007e0048ab71576310c561815d007e35341658c5505120e842c484c915720e4c34f801f14a203345608ea7082e033c1f084091ade184444481a51d6e375c0fb8a3901b207243788ce100f9033e528869f111206aa03ec61b00f9033634f81a880e301c455d40c7841a2ada062c2b700d103062788068810f2f5c55d407d8f2a01a601480fb02820402000ce2719aa34341cd8209009635346708295063605c40f3861b00d21e5407d807d0002011a03ec0291c4e1dcc29a8baf0d520156014805480d301a430889f7069e13d403e4069956e00246eb8d6f157100160048ab715860b2c006800915762adc0588ac306f61e4c243807b01ce02cc3088005158602cc308829f09e603040638ab8800b193414286fb03ca0e040548505018a2ae43ff85fd000a0a2c54080ed00d20e1c0a68086818b2adc0048ac30ade2de427987cd018a314c58d858f0b16127a063ca6f1009031655d8ab7005216f466a8d0d0736082469180b119860bac37e8b4f12e6350414a843f097633f430d80c31c52011c30384f103d6310c6a6861109ea155c5378e3d06f61c3c062812f0f8e1c2407785a5139a0e6447c8baf15c21aa41468dd7084a010a062c61101e902ce55b8abb157a062c05940c394de1844126812f01e9030656180bb80122adc165837b18a102c655b82611575029e0a5824705e502560048ab705962ac41f083ee8123002455b801106f620cc14280c30a9901de0148e3d139a020202fc0c1157500fe55b800915762ae41dd8bd302a201240e18abe805300247324027956e2aec0c58223007200143da81e100520a4a004cabb156e009c55e82230316002403b8185157214044fb803f157600240c28ab90a02279c273403f84e21a6430a820e80132b0c55b803f157e025400488c315762adc01383bb12922ae201fcabb156e00fc01380950776357455c403f95762adc44d8027157a088c01c818b1b0a01ec04a809106f6017c55b8abb06f6009c55e803900f6062c1118487031e1bb45998ac30e622ed40e381510d4a117401f405f95822b0c1dd8731059606dc5da801300122ae4120824f0c2a05445e188c30e3a24a420c89e319621174499816f01f2017c2458485159e0abc05387910b662f7426d8254814f2aec55b8ac113c6009c04a83bb1572184c44d871d157a062c111873104a220bc0cb845509b60f342d9815b0d02253a048cab715760aec0138abd070a226c01c807b012a062c1118ac307762ed4009800901222ae40a88bc3118610a4207845d0eb2017c1d7848b035d02565618abb156e009c1dd8ab9012a1fd43fb8abd0316088c3988251193e02ea04acabb157a062c4d34091956e2aec55e82230072062c6c28bb5044a1cc40a88d39071a004c1b7408d9586105461a4089956e2aec0c5822300720f1c3ac8ab7044600e41eb83d1037502163828042807f1bec14282c904f9005655b8abf070a01ec5618487082a00fc1714013956e004c00a81950165020e44d8b1f156d01ce55b8b83163d015602a81fb0285019e10e8ac080bb2adc43684eb0252049403d861109f219c40768519046e03840cd405b956e0b1402d4011956e004400a82d11625016e55b8027058600346744029956e01ec0f98a2104e5009e014802703ba2b02029ce3d027607d4080403781e62ada014c02700522b02013c027152600dc13c40478dfa34346a681e90ef5010e0a382150f3618043cf8091015900de55b80091585009e0138aba8053115c01d8506804f2adc44d8611157e121c03d8a93004e042c0f88a6f02f6070440c820b032608140bc8b76804f00dc55b817b14de226c0148611004e2ae455f848700f62a4c4a2837b0262279c32480f5088a2a7423784cb044212a435a8712806f094455b8a6f1136009c55f848700f60dec01b87ff00b60a4c2228648806f2adc0138ab9157e0dec561800914de226c308848700f62a4c3c289f70f9e1924222846f0ef220e41e0850309b2141a013cab70efe15cc55f8a9306f6009c55b8a930c222d5c55f837b090e01ec1458036804f2b844238027005a2aea013cab706c22a4c561861116ae15cc0a7837b01ce121c03d81bf018e11740138563008610b421480370ef2025406e404393f2140426c82de806f15cc549814f0efe29a43bc8037005a2aea01bc08d00b900b60c9818b0b9d00a601b8ac1005a25242b9889b00522aec0078a93160e34dc3f68abf070620c4243817b03a2011c05d81791a3a064c0398819052500de016803b0fda141c0ee402d805a2b040ee824b0262141a016cab7006e2afc243807b005a)) (q (ReplayFast.packedGroup 6 0x3b4540872710d20582009c009156e2aec165801100e6309c1bd879300f6088c0a982330796068a002cabb156e0004560818b158600140fd871a800b00a45618001002600e40078cd5065200146eb8d0d003e1a5c1cd8aff0fb217643748e271c7a0c5c0c18080804b00044b38ac0803f003c0ea401380122adc16580011582004400681fb0165001655d8ab70012003c5618d6f0956255455c888900022b040c582230422278c002800103f62b02002c73104a2259c27a80ab0659000655d8009156e003c66a8ac30596000455e8d4f0776354c00980390446062c01f8c53198634345da87310256087c61383a30226349c10880e702a2061c128824f07e6186c27a8cf5157e389c71e888914de1ba4002802500de169c2b3801f13f208ea00fc0290072343437e8759011a0f5c6eb8ea70f2a007a012c009156e2aec0078ac30596000455e8d4f0072062c5da82230e62354c1dd8c53074634340898cc319aa349c127821f01ce309c1f9812b030e186c009815119ea2afc71380050b4e017a00fc0610425001655b81510072343437e86fb07f63adc03780891d4e03043bd86068003003c0008abf111229bc308801f00ae045c4024001956e007c56182cb06f600041d5830505060a8c537807b090e026c19d888901e1000655b837b003e003c3bf861109ea2b0c1658005111200042b7856b004a129c09186b30bc600b4064832c805b008c036400180122adc0078ac3000a00044448045003e0dec308877f02fa141411b8ab5090e021c3bc810f018611dc47680a50b5616bc0e54025803e15bc2b58b7915e6129c2d788bb14de06c2002c01f001e1dfc3088ac3059600b40398005054e01fc1c085050ade13cc5378804800b2adc55d801f15860b2c016807306f618443bf807b090e0104012801f001e0624020800f003e15bc537877f16f213cc00287cd12a6280a012c505046e3634012845d03ad01ce0048ab713220c245814041801e007c537861102ca14fc0398804805b2adc55d8ac30002023c1bd8611003e1dfc165807b090e00b455b8abb090e01ec00f8041013a029c5bc8863021e11da053cab7003e15bc2b584a7090e01ec0078ac3040229bc308877f059602745bc84770be2043c043822315962a24039858109c2199c28b858d0ce6142c12d402d82fa02740538abb156e05f411b886314d206f43bc810f0216193401680eb08ee0a7c0648190814f1414111818b156e2afc243807b06f62cca020c01f0ade15ac253800f158629bc308877f0596059402080730a82161c2c08c570ded027655b800f158629bc1bd801f0efe0b2c09188a10f9a00145e18a02811f007c55b8a6f05160dec03d84870d76111445280de80832adc561837b0c22007c3bf82cb0d3e05240b2853f00e603246cd400f95762adc561800f0c1e2af402084310596023a04dc1e3156d023e55d8009156e071455f800d014e158a007cab715762b04561800f0c1e2af40208001003e039455f837b00f6026c0478a8916ce01cc4f1809d16f22adc55d8ac30c1e2af400f8ac101ca048411a409d956e2aec560896714de2af40d8848b01ca0804308877f0a0a074c027826510c62cac08789c1049218da047cab715762b0c3078abd003e2b04537809d011e07f204ec31d156d026e55b8abb1586183c55e8953003d013e537854101fa080c5e48506801f2b0c55d800f157e010409a400f95860b2c129800915762adc0078431059604d4166809d001a2c04537804f00e606c2027cab701622b041bd848b009e1174142809b06ad02760048ab71576003c09c8431059602c4560807b06f60b3411880c70372122c5258bd90206042422e836d017e2f7c1ab809d156e01ec1bd823114d1027628982930c9a027405d833f0136188437940cd8a6a07ec714813e818f03340048ab7001e0b340588ac103260b2c1bd88a1018e11741b240cd957604d428387ed003d02ee55b80e91575027655b8abb157e01ec1bd834501a2190a04ac6b50af1019671e87748003000403281fb157d023e35986b50469019605d8ac280030024561800107260b2c2a64059956e0ebc15a88170df5000602c8abf158209a400f877f0001016655f8889003e003c01c869f08761dfc0d6820100b22a2430e856f09f61c6404e8471076a1b3a02cc4a703ed007e004801f15822b0c1658ab9072607ec2a68abe803f016434f8ac3003e0ebc55c8a6f03ee025455f40599576002455b8ac3003e0eb41d583af157224c44528065059e0a6432680590b3d019655d8009156e00a455c839315860b2c2a68abf1c4e00fc6a68c430742315414485891a1a2bfc67081871ade375c2ec8aa702ba05fc3ca80fb0b7a3adc661804119aa1bf4140877303fe1094691405994de06ca00fc00915862ae400f8abf07260b2c2a6401f801200a455b8ac3007e353462a828918860e842c484c915722a9c00f8cc30082091466a8ce10dfa10fc192861b00ca0f845b381fb1ade389c5608ea71bae01643ca828101f61dcc5cd8535175e0152032c00915762adc0148ac3007e353462a8c4315722a9c14483a10b12007c661824519c2132421f80410dfa0c9430d8cd50b7a01947138b1b063e222471e8e5113d606b40fd8d0d05023a9c3038d230732023c3a48b9a811f2aec55b80290ffe2b0c55c81fb1582333401f8d4d18aa) (ReplayFast.packedGroup 6 0x3c01480011a46149c0138cd5073608246a68ce10d1a38a40b881e7056e07ac5608e3d14de073c38489cd0101006e0028001001a003c0148ab700162aec7528d230a4e009c66a839b041200446a68ce10d1a38a40b881e7056e07ac5cd8ac1157e00dc11881031d6e006c296403b8142050a01bc00d001e002c00280010052004c01389f71d4a348c2938cd5073608246a68ce10d1a38a40b881e7056e07ac5cd8ac11c7a011c660830302da39145d780b9174239447298b6d11fe23e43f1803e804f00340008ab715762b0c3078d4d004e079c4b18ab718860e82010ccc305b5006e0148e3d003600841c889c30369009e006800f00022adc00280291576013c55c8259157e05cc69185271586183c6a6809f19c21a346a586e1004e2b04753809b038a00dc3ea82c5009a375c2aa8a6b199a3adc029402795762adc01d8057009e29bc3e78abf06f6009c00c8105114a228c0cf8050804f27dc01340579576004c4b38abf009e2ae40b98ac3006e0a7c00380e500930124148402780262b0c01d89e312ce29bc3e78abf004e015c45281b10916291451f805b00ba25444a0851480bb000432784d280b7001c30880e500920fbc148819309d2058202bc009156e2afc1bd819f1322001455b8abb001a003c00087cf1a46149c561860f1a9a027c670868d1c520adc0f587ef03022db403b4027800a00340078ab715760004014804f1572348c2938ac30c1e353404f8ce10d1a38a415b81eb1a9638f409b80571576004c55b896714de009c55f405780ae0b0c05e808080af002455b8991157d01460098001007603942718290809f00044b14049802629bc0fc401180122aec55b8ac3157e00440b980f2808b003401486e11bae2bfc2e28ce100f200e201bc037157500e6002800100523304181816d175e057c05c40379586026c04b4033801e003455d8ab71a46330c15c897303ce33f46a6860f0975007e0078abb156e003414482e105722bfc6708d411a9a1bf43078bcb10f5001e000896300122adc55d8025157e2ae40b98011006e353401c8cc30dfa001c6218324800f00340048abb0002007c0128abf157205cc00880371a9a315414482e100722bfc67081870dae38a40228005000200340048ab70016004c55d8025157e2ae40b98011006e353462a828905c200e436b8e2915fe338415b81eb1a96007c073803306f62a3c54482c306e612ac146805b072e2b8466a8eb7008e001455b800b157600040148e3d02e601ec660830302b239145d786a901ee2e847298ae911fe0b5447c88f5060202dc0768ea7000e014a022ceb7000a00040148dd714d61b846a58e3d040e39447298ae911fe01047538be900a501060098ab71ca2394c16a807b06f6278c02e81630e11007e55d8009004a2afc55c8173002200dc6a6803919860b6c00f403f80262b0455c805d157d007e0008005001a004c62a828905c22bfc67086d70dfa330c0f38d4b003e35b43bd40398026002c55d8ab70002009455f837b16ce02c40168ac1054e063460a896714de0684452811109e500ce3088012804b004c0128b67035100b655b8abb046201ec0b98090804b003c0058005005200040068ab7158200b40588e270dd238f47538d230a4e00e40058ab7002600340008005158200b40198cd507360824444821b14de1f3c50180b11c4e3a9c02480251a9a05c475b8ce103ce1b5c06240399bae1b844b18ab918aa00fc55382891a9a0b8428482090fbe33843a882130cee01440f3403380260b0c4448b6700ea094c038402d800a2adc01480130002003437488891c7a3a9c66186fd05d60b8410480490f9e29bc6a682db19c2079c36b8d4b00ca2e6c016821b03a2280c75b8025101203040568e270ebe22ec63981b1175e1b844b180330ef60732016c029000a003400080131d4e1ba466186fd00920b6c17582e11a9a1b5c1048ce103ce352c0328b9b1c7a375c370896314d6220c0a08baf0286055c6b6877a804b00043e789f70aae13e4269401395762adc00083bb04c5003e2de8aba801b3434005c001001500166f58001801a2af40028001004a2b02006c001158200140fd8abe800b002455b8ac30596264455d8ab7001200143ff800f00262b0c165800d060a02cc5b381d306f601ec534400f9576002455b8ac305960dec628800d000a1ffc0008ac1002202cc2b7856b105e003a013c8a508ba034c60a81b0802700045608013015e2afa012c9e3156e00045608abf14960c7411180050f72009c55f800115821ee45258005000623b401284d4804f1b740cc4013956e004c002822306f601ec534401f80522b040a28cc1083e0334040401395762adc00287ff157a1dfc0008ac100262afc1bd807b0c220254534823718321acc11a401380022af40fd8ac0800b00140098abf00022b040fd8abc8027002455b8005157a2b0c1bd82cb18a2004c007c001158229bc007803b13ee04cc04540138002259c560400580022b044b3800915762adc0028ac3157e062c11182cb00220dec32880130a9a255400680b300022b0410889e308322ae4013801f0e9e1cb426e80ed0ba2013a00fc009156e2aec0028ac3157e062c11182cb00220dec328800d0166020c2a689550026000456080270832084455c801f03da03940ef804e803f2aec55b82230832020c0c580011582))) (q (q (ReplayFast.packedGroup 5 0x2afc1bd801b033a003c002800b001a000401480031c5200446a68027005a00840f38cd5073608246708047198205b469185270d1a0adc0f58baf0d521bf40f4831b1c7a2afc2a18041010a0112001c00500162aec000800f0052003400d80191c5200446a68027005a00840f38cd5073608246708047198205b469185270d1a0adc0f58baf0d5207a45618abf02e6000c0c688331c7a2b0404d864d002a00ea00dc001001e002c002800d157600a40138cd5073608240088d4d19c200b401081e71a96011c6608ac3157e05cc001818d1066348c293868d00362b04753809b0c9a00c400a801d0dc2333403e4031800a002c007800d0052000400d8e2900223534013802d0042079c66a839b041233840238cc102da348c293868d056e07ac5d786a903d238f40508142803732cc4b3800f000a002c0068001005238a40088d4d004e00b401081e719aa0e6c1048ce1008e33040b68d230a4e1a3415b81eb175e1aa471e8abf00623a9400d8ab70006064c5618007157e297453783ee8037150c00d4031956e003c005800d1576000c0c98ac3004e001c0dc848b1c5200446a6802d004233541cd820919c2011c69185270dfa07a418d8abf00f60dec02281db053e05e44d88048805b2aec001818d158600b455f40039576002c55b800300222afc03d80310032322401b40318022000c5608ea5007229bc0e78ca7006100e60078005001a000455b8abb001600a40138a6f039e348c2938cd5073608246a68ce10d1a38f455f807b1c52375c3a88963187607ac62a8b9b0e52079c05e867700722ebc7228047017208c4322874680632adc007800d000a00a4000800b1d4a38a46918527004e33541cd82091a9a33843468e3d062e2e6c5608abf00f6258c62a872903ce0adc4e68baf01722e847228303077a011a001cabb156e002c0028001001e00340148ac3157e05cc00188331a46149c0138cd5073608240088d4d19c21a3471e8e290136121c0588803050a008402381e903ce33040b682b7175e07ac35480150a8602840a185f9003701040214015956e2afc03d837b00620a3400a8ba88007002c55d8ab7157e000c2438803156e2aec002800b0002003c014800d1c5200446a68027157e02c401081e719aa0e6c1048ce1008e33040b68d4b1a46149c346848701521b8409e8baf0d5207a40838ac3075a38f400d8ab7001e002c0068029000200140138a6f1c5200446a68abf016200840f38cd5073608246708047198205b46a58d230a4e1a34370813d175e1aa42438ac31c7a01ec1bd85f9039e329c0218543082a0a340ce80628037019c01d40038022006c0018005001a) (ReplayFast.packedGroup 4 0x389c0088535175e0152008c001001a353418181670ef5003e000896280173adc003800b198600340008005156e2aec00182eb05c2132453787cf0012389c6a688891d4e2b040518ce10d1a352c06080110026000c0008ec71d92273c4e98099002e1a8c00784b1023900465f485b10079003e55d8ab70006222455c825913d62efc477895503a1002e55b8abb0006004c09c8ac1082e29bc3e780e71112002c23e81b3001e008c015400f806a0ebc55c86f304b210bc58b81771071002e55d80130006002c09c802e800f001c62a87cf0026000400180250169001e0068abb0006000455b8013001600247138d4d11123a9c560828905c213240198231021a027c0f38ce10d1a1a1c09c80cb000e3adc3e78a6f00d6333405a806915721d4409b82c3043201640b5840480132b0400780091585003e005800d0162353401081e680132adc0048003158200541618067000e0044009800305860a7c00783f901250046096836b11de25540084015801a002c00280290002000c56080b11986005462a801f1a9638f405e8baf1bae29ac3708ea70dd2353417582e109920c6c30d87d31736050c08f86fd001a35346b6877a802b00044b14011800622240e8400f8026000c161888914de129c1fc81b0800700040018ab90a02254c2bd4003956e)) (q (ReplayFast.packedGroup 1 0x7ec00140018026000c0258ac3000a00a400680030002002c0078ea70012389c6a68cd507361b5c0038aff19c20adc07d8b9b0052004c00186fd19aa) (ReplayFast.packedGroup 0 0x10026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804800080a0000040a0001000000004000040084000000020000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804800080a0000040a0001000000004000040084000000020000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804800080a0000040a0001000000004000040084000000020000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 86, 91, 102, 122, 156, 173, 175, 182, 205, 207, 215, 231, 234, 243] 0x804800080a0000040a0001000000004000040084000000020000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
