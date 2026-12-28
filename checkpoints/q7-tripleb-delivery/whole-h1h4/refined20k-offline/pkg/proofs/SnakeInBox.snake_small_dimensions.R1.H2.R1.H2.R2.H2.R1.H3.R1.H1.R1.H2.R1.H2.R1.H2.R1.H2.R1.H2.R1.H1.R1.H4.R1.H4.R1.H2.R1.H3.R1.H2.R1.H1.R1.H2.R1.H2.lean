import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1762ac4d83b)) (.fork (leaf 0xba1542681d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x17627c4d88b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de33c6384f)) (.fork (leaf 0x1021f43a86d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x103145) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca35462845)) (.fork (leaf 0xfa1b43584d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844e899) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14224446889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xee1bc33827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e6394718c3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ae354698c3)) (.fork (leaf 0x13623c45883) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x2023c460881)) (.fork (leaf 0x1622bc56831) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3346588d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63cc69873)) (.fork (leaf 0x15229c52889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xba15426845)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842f851) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0x20220430841) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3384f) (leaf 0x122814))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13a2644a893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2cc53897) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x19631461883)) (.fork (leaf 0x1d21a433849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e636c698c3)) (.fork (leaf 0x19a2b44680d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459893) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc39837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762b45588b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b634c6585b)) (.fork (leaf 0x1b22e44c889) (leaf 0x134838))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc217c2d81f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ba2844e89b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x2022043f841) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17e2c45782f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21bc35867) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23bc678af)) (.fork (leaf 0x14e29451883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3646b897)) (.fork (leaf 0x13625449883) (leaf 0x130830))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722dc59897) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ca38c628a5)) (.fork (leaf 0x17e2844f897) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1e635469893)) (.fork (leaf 0x19a2744688b) (leaf 0x12c828))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5d03a)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a23344684d)) (.fork (leaf 0xf21d42a835) (leaf 0x12589a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1d22c454889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63746d89b)) (.fork (leaf 0x1422644b889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b899) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe61ac31843) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17a2844e81d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233c48851)) (.fork (leaf 0x15224444809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b63346588b)) (.fork (leaf 0x1e61dc39863) (leaf 0x123816))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c23646b899)) (.fork (leaf 0x1aa2d44c895) (leaf 0x106605262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x720dc1a833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1aa334628c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23a472869)) (.fork (leaf 0x1822844f89d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3646a895)) (.fork (leaf 0x19e27c4788b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x18620c21803)) (.fork (leaf 0x1762dc59833) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de37c688cf)) (.fork (leaf 0x106a0b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622b45288d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c23746d89d)) (.fork (leaf 0x1b62744d893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfa1742681d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021fc3b83f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x112a23)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ae324638c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1da3946686d)) (.fork (leaf 0x1c22844e891) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1a228448889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2d44a835) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d2394718c5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b6354698c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x7)) (.fork (leaf 0x1822c457891) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba344668c5)) (.fork (leaf 0xf21d439835) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1622a452889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619c31823) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422744a81d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c234467891)) (.fork (leaf 0x14624c41803) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2fc5782f) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e334658c3)) (.fork (leaf 0x108a0f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c632c61883)) (.fork (leaf 0xde1b43582b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x15e27c4888f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62d459893) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1a233c6584f)) (.fork (leaf 0xfe1dc33837) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15e2ac4582b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x17627c4e89b) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62f45d83b) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x2022043c861) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x104147) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2bc558a7) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d232463889)) (.fork (leaf 0xde1ac3382f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c4778d1)) (.fork (leaf 0x16629c51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1a625c49883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21c434867) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b635c69853)) (.fork (leaf 0x19a2b44888d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x73066)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21dc39867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762bc568ab) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1722644a889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722d454839) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822fc5789f)) (.fork (leaf 0xd219c31827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023846e8a1)) (.fork (leaf 0x17a2744a81d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c234466891)) (.fork (leaf 0x1922a444809) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023f470881)) (.fork (leaf 0x1622bc568a9) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1121cb)) (.fork (leaf 0x1e61cc29833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f23646b899)) (.fork (leaf 0x16e2644b893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ca334648c5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239464869)) (.fork (leaf 0x1c22844f899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x12223c46889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19e32c6388f)) (.fork (leaf 0x1021e434859) (leaf 0x12781e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1762744d81b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x17a2d4568a5)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xfa1742a81d) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021f43683d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x107145) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1111c5)) (.fork (leaf 0xda1ac2682d) (leaf 0x120810))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1422744c821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c698c7)) (.fork (leaf 0x1a224446889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xea1541a815)) (.fork (leaf 0x17a2e45a835) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xee19c23827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1e639471863)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae35469893)) (.fork (leaf 0x19626c45883) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3346584d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e638c698b3)) (.fork (leaf 0x1722a453889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23646a899)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe61ac33863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be36c6789f)) (.fork (leaf 0x17a2844e895) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e2344678c9)) (.fork (leaf 0x14622c41803) (leaf 0x129822))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d236464889)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2cc53837) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19631c61883)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e634c49853)) (.fork (leaf 0x15e2444788b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1762d459833) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de344678cb)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12681c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13e2744d893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62f45d89b) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xbe16c2781f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ba3344e85d)) (.fork (leaf 0x17a2744d895) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x2022043e861) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2c45782f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1a232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c629451883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee35c63897)) (.fork (leaf 0x1a625449883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1722dc59837) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023045e8a1)) (.fork (leaf 0xe21a433849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17e2844f81f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x15a2744888d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x6a054)) (.fork (leaf 0x1e22c456891) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba3344684d)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1b22644b889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xee1a433863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13a2544681d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e2344668c9)) (.fork (leaf 0x15226444809) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61cc31853) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2b452825) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x107607262))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1cc1a833)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ca354628c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4e821) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1aa3144a855)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1322240c809)) (.fork (leaf 0x1e62dc59893) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de3446784f)) (.fork (leaf 0x1021e43a869) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2c45688d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1b62744d88b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x10615d) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba3546685d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17e2c45788f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae33c638c3)) (.fork (leaf 0x10316d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844e821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x340580a012223846010) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da394718c5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b635469893)) (.fork (leaf 0x19a2444688b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x4f01e)) (.fork (leaf 0x1622bc48831) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1cc2a835) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d22a452889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xde1ac33863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe619c31843) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be35c6785f)) (.fork (leaf 0x1422744681d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e234467891)) (.fork (leaf 0x18628c41803) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e3346588b)) (.fork (leaf 0x1021c436869) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b235c6a859)) (.fork (leaf 0x16a2744c895) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1622b41882d)) (.fork (leaf 0x16e29c4b837) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19a324628c3)) (.fork (leaf 0xde1ac3182b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4e899) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3646a855)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc59893) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c6388f)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1da2b45588d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13e2744d81b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1c237c6789f)) (.fork (leaf 0x13a26c4681d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e2344678cd)) (.fork (leaf 0x20220438861) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b232462889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023c4688b1)) (.fork (leaf 0x1662ac51883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1a626c49883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2dc59897) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a433829) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e635c69893)) (.fork (leaf 0x15a2744680d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x79072)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21dc33837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e2b45582b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1722844c889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1da3345688d)) (.fork (leaf 0x1722d44c839) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee1a433847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ba2744681d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a233448851)) (.fork (leaf 0x13623445883) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e460881)) (.fork (leaf 0x1622bc56891) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da334658c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63cc718b3)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b235c4c859)) (.fork (leaf 0x16e27c4c897) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21b43584d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1822844f891) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x16224447889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe214426811) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2d459835) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1de33c6584f)) (.fork (leaf 0x102a03) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x17627c4d893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x17e2dc578a7)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1ba1742a84d) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021f43685d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x105145) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xfa1b43582d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844e899) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x16224446889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x13a2540e815)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5783f)) (.fork (leaf 0xde19c23827) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e6394718a3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19623c45883) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x20238460881)) (.fork (leaf 0x1822c4578a9) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba3346584d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622a453889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1b235464859)) (.fork (leaf 0x16e27c4b893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xde19c27847)) (.fork (leaf 0x1722dc5a899) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422744a88d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c2344678c9)) (.fork (leaf 0x12622c41803) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d234464889)) (.fork (leaf 0xde19c2782f) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x16a2644a893) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1a631461883)) (.fork (leaf 0x1d21a433829) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e636c69893)) (.fork (leaf 0x13e2444788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee1cc33837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1762bc558a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f636c6985b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3746689d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2022043e871) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622bc4782f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc3584f) (leaf 0x121812))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16629451883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae34c63897)) (.fork (leaf 0x16625449883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1b635c698c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x6604c)) (.fork (leaf 0x1822c456891) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1d42a835) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d22e454889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63746d85b)) (.fork (leaf 0x1722644b889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc4c839) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac31823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c2344668c9)) (.fork (leaf 0x19224444809) (leaf 0x12a824))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c23646b859)) (.fork (leaf 0x1aa2d44e895) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca334628c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3646a855)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12222408809)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be3446788f)) (.fork (leaf 0x1021e43b869) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2c45682d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1762744d88b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021fc3785f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1622bc5382f) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1da3945686d)) (.fork (leaf 0x14227448821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be3646b897)) (.fork (leaf 0x1a22c448889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2944a835) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d2394718a5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x15a2444688b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x87)) (.fork (leaf 0x1e22c457891) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a23346284d)) (.fork (leaf 0xfa1d439835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722a452889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x133836))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b899) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1c61ac33863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c234467851)) (.fork (leaf 0x18624c41803) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b633c668cb)) (.fork (leaf 0x1021c437851) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1aa2d44a893) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1ac3182b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3646a895)) (.fork (leaf 0x19e27c4888f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11620c05803)) (.fork (leaf 0x1762dc598a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de344678c7)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e2ec5983b) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ba2744d88d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c2344678cd)) (.fork (leaf 0x2022043c841) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a232462889)) (.fork (leaf 0x1de1bc35867) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c629c51883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x16626c49883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc53837) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x202304588a1)) (.fork (leaf 0xf21a433849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d2394628a5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e635c698c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x7506a)) (.fork (leaf 0x16e2d459893) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21dc39837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15e2b45588b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c6585b)) (.fork (leaf 0x1b22644a889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f22e45a899) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xee1bc34867) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e234466891)) (.fork (leaf 0x11e23445883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023e470881)) (.fork (leaf 0x1822c4578ad) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba334658c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23646b859)) (.fork (leaf 0x1ae2644b893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1722d41c835)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239454869)) (.fork (leaf 0x14227c4c821) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x14224447889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62ec59893) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1be33c6584f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12789e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b62744d81b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1da394568a5)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1c23746689d)) (.fork (leaf 0x17627c4d81b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622bc5388f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19e324638c3)) (.fork (leaf 0x1da1b43584d) (leaf 0x120890))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1822844e891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c69897)) (.fork (leaf 0x16228448889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722d452835) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae35469853)) (.fork (leaf 0x1962ac45883) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x85)) (.fork (leaf 0x1622bc54831) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19a32c4684d)) (.fork (leaf 0xf21d439855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e638c59873)) (.fork (leaf 0x1d22a453889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b23544c859)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc5a839) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822f45689d)) (.fork (leaf 0xd619c31843) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ba2844e895) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233c64851)) (.fork (leaf 0x18622c41803) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10416f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16a2744a893) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ee2dc59837) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c631c61883)) (.fork (leaf 0x104169) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x19e2444788b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762bc5582b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f636c6585b)) (.fork (leaf 0x13e2744d88b) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ba2744d895) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2022043e841) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b232463889)) (.fork (leaf 0xde1ac3384f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023c4778e9)) (.fork (leaf 0x15629c51883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16625c49883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x101153) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023045c8b1)) (.fork (leaf 0xe21a433829) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1be2844f81f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b635c69893)) (.fork (leaf 0x19a2744888d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x72064)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x108175) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c6985b)) (.fork (leaf 0x1422644a889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a899) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd219c31847) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ba2f44e895) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233464851)) (.fork (leaf 0x19226444809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023fc60881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0x1e61cc31833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x13e2644b893) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23a472869)) (.fork (leaf 0x1822844f899) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19e2bc4780f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x15222414809)) (.fork (leaf 0x1e62dc59833) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de33c658c7)) (.fork (leaf 0x1021e43a859) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13583a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762cc5583b) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1422744d895) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128820))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1de2fc588af) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ae31c61847)) (.fork (leaf 0x10616d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844e821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c63897)) (.fork (leaf 0x12e25449883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722dc598a7) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea394718a5)) (.fork (leaf 0x14227c4d897) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e6354698c3)) (.fork (leaf 0x15a2744688b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x1822c4568a9) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da3446684d)) (.fork (leaf 0x1ea1d439835) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1722c454889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x13225c4a889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc54839) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe619c31823) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e234467851)) (.fork (leaf 0x13224444809) (leaf 0xeadce252))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61d439853) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1aa2744c895) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2dc53837) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca324628c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14227c4e891) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235462895)) (.fork (leaf 0x15e27c4788b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14620c11803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c6384f)) (.fork (leaf 0x104177) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1762744d893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842f859) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x17a2744d81d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c66891)) (.fork (leaf 0x20220438841) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c62cc51883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x15a29416825)) (.fork (leaf 0x17e2dc59837) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x18e31461883)) (.fork (leaf 0x1d21e434867) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea394628a5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e635c69853)) (.fork (leaf 0x19a2744680d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d4598a3) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1dc39867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762b4558a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1b22844c889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17e2ec5789f)) (.fork (leaf 0xee1bc33847) (leaf 0x11b806))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x19623445883) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023c470881)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63cc71873)) (.fork (leaf 0x16e2bc53827) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c23646a899)) (.fork (leaf 0x1ae27c4c897) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x20230440841)) (.fork (leaf 0x1822e45b8b5) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca33462845)) (.fork (leaf 0xe21b43582d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c22844f891) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1a224447889) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2cc52895) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1be33c6384f)) (.fork (leaf 0x104a07) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x102145) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1b627c4d893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1622bc568ab)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x222c4894177932e05dc4ce42fd96021ec217dc165088d0be65a882a703e20a5a14dc1e305350bde48f891903690bc65a98559123e2372176c42505cf138c25d42e5942e28845b442db934e0b6a171c9f513de2da2170c3f307b20b7e1c78391035d0a1e143897d05b726ac0da42d18e5e2d64212849b08f10aee27184e50f6d0ad608d811d03650a364a0894503610a265228b56850f2d544bc817f12f90a1610b8283870e0e0c0d74281871a0e2c0d7427f9fce3fda104c2091c8909f61048e4284f708247204275841238fa138c2091c7907360e68d5c84db07346ad426b839a3562134c1cd1aad099e0e68d5483b307646a7425983b2353212bc1d91a9509560ec8d4884a707646a341df83be34c2128c1df1a5d093e0ef8d2c848b077c695424383be34a2120c00b1a4108fe1068cca847b0834664423b841a331a11cc20d198908de0518ca88407080c64c422b8406325a102c205191508461028c8883bb31ec10881dd18d908a61088c68843f2d2418a421d968a0be20a7cb45029d086e4408b5684332b942d9878c842f0fac1ec42158e6a2f8c399420f8e721ab437f411182222d32104ce39000238ea0fdc6ff17b21bf20f6cca11946025e2da809716a9077e69281bd1a4d07666a18d450d7d075e6998b9f1a6907566af86dd1ac107366a881c11aa5034e2fc80d316a103be6888d0f17323392052ccf901de33ea005c00b1a1633e467d80f9001607ac1068d0b014a32ec6658cdd001608340518d0b014a34346788cf319ca33646648215197103e66678b9719a1029667d8cf919622e24659400b842e02941068ccd03d632fc1048caf0406327c07c81d503ae07640ef81cd00163fd47f98c2e8017002c61e41cd839a312a0efc1ed18a907660ef8c6283af076463941d583aa320a07cc1fb1921029610681eb0146080c1028ce119c6333c6688ccb197632f46588cb31956326464580f903ba075c6358c6d18ce316c0528c5881f331ec63a8c7701f2083a10bc20d03d6028c67a8cf719ca084c66e8ccb197a08566548ca11706328a109cce5199e2e4466842118422315c0dc8c588423075c62d420f8cb22d32106ccc1037e330a0f5c0a3041232b2051c20d041e07ac0ee81d718fa31fc63b8c6b18da319c62d80a318b1083e1028c8c841b080c64d4209841208140fd8c8e8413080c64e4205990a000c6434203992606ec64a41fb83aa07ac64041d583b2075463841d983be076463041df83da077c62941ed83da07ec7f98ff1185907ee0058c3a83db073462441eb83aa077463741d583b2075462f41d983be076462841df83be07ac7f88fef185507ae0058c3883bf073462341dd83aa075c62e41d583b2075462741d983b207747f78fed185107760058c3683b3073462241d783aa31340eb81d91fd63fa461241d9801630ca0ebc1cd188107560ea81d71fda3fac61341d7801630d20eacc43039b2d2461f400b968a30c2004c00917ae002a0e5c00917aa002a0e4c00917a6002a0e3c00917a2002a0e1c0091796002a003c009177e002a002c00516f2001a0e0c00516ee001a0dfc00516ea001a001c00516e6001a000c00116e2000a0dec00116de000a0ddc00116da000a0dcc00116d6000a0dacb4b168e2d920d9cb49168a2d8a0d8cb4716962d820d7cb4516922d7a0d6c00b166e00220d5cb33001506a6598800a834b2cac00541a3964e002a0cfcb0b0015067651e800a833728ec005418f914a001a0c5c8a1000d061644f800682ff2274003417b9136001a0bcc899000d05de44b800682eb225400341739126001a0b8c869000505be433800282db2194001416b90c6000a0b4c85f0005059e42d800a82bf214c005415b8da6001a0acc6d1000d055e367800682ab1b3400341518d96001a0a6c6c9000d05263638006828f1b1400341438d86001a0a0c6c1000d04fe34d8002827b1a64001413b8d2e000a09cc693000504de3488002826b178400341338bbe001a098c5dd000d04a62ed8006824f176400341238bae001a08cc5d5000d04262e98006820f174400341018b9e001a07ec59d000503ee2cd800281e7166400140f18b2a000a074c5930005039e2c8800281cb163c00140e38b16001a070c589000d037e2c3800681bb161400340db8b06001a06ac581000d02c62bf8006815f15f400340ad8af6001a055c579000d02a62a38002814f14fc00140a58a7a000a051c53b0005028600385390009026e00385370009026600385350009024600385330009023e003853100090226003852f00090216001852d0001020e001852b000102060018529000101f60018527000101ee0018525000101e60018523000101de004851d001501d60048513001501ce286800880e3142c004406f8a120022036c505001101ae27a800880d312b4004406789560022032c3270009018e192800480c30c8c002405786420012029c31b000901461708000809f0b7c000404b82e60012024c1710009010e0b68004807f04fc000403d827a0002016c067000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3e8a144c027005200cc1e980ff006a00b401b802503720a245a9800305360b1c5a9832d0db20d6c20e86fb0e761cfc5a98575146220fc2f483bb036a222c1988a930846281c50983ff06b22da44af839c858f0cb41ad82c70d5e2d5a163ca3116a215d41e284230c2e189c14a82c3058e198a14dcb53169a0ce408b82d516a21b641d285ef0c2e0cb41ad832516ad0a26014802705122d4420f882f075a0a6a20fc027004a00b407f828916a20ce4019803516a600dc00181b9065a0d6c21b82c3058e107c2df85c516ae1abc35481b505ee06c443c88a911b910de014802705120a521e9c81f105e0a6c1d68b50878b040421b810b05290e764da89a0866315d4518883f0bd20eec0da888b072a0cc4072841507390eee08081230cd50eb65db8292872b06d417b888b122e22a45ab86a903610ce65a682c3022d0a26019803516a600c401b8003004e207c36c828914620e541e2883f0bd2281c5058a130c962d54338866d07120cb420e86fb036a1cfc4458359134226d45b48009163e0eea144c037006a2d4c01986d9103e00a40168027004a03fc00181b900222d3408b84150836106416a82c3074a17bc1968b5b06b60eb41df828916ae1aa41bd81b11152223419c43ad8db2207c1d28b530bde0cb41ad8457103e1b645a983a50bde0cb437d873f0e7610741ad8a071416284c1ff83ad16aa0d641c483d30232268444681b10d522d5a22bc32516ad0f4e1ac81b505ee222c48a89a1115226d41d88b69163e203a1b6c10703690cbe40f836c822306d443b898081ff04440198029004e00c401b80ff006a2d4c00181b9065e009c07f8029006a2d4c01981b9000600c401b811108da2a1c5ab432f865a17345a9835f076e0f4c14a884b06262d5422e88ab06da0d6c19784570d7a1aec1cb846b0b4206c40b5816906fd115e3dd80e9064a2d5a189c3b716a616bc2d4831310ee115c0da81b10e721b5c37e432f824e0cba22bc3b716a616bc22b446d87a62d442e68295170e2d342ba8a2b058e0e8222bc5a9062621dc0d886a303690f4e5a9835f103e1b6422b841d16aa0f4c22ec3db178e0f5a088c03516a60cb4014802702220db40138031006e00d45a9803301fe0d7c0dc846d16a60d7c1db845d16aa21f45ab44759d9a3b8a236c35b0c8617c41928b5688a73cdc0e18f3886c73f0c229430990fa2d5a088c027004a00a40188037005a00d45a9803301fe04441af800303720e545a685cd170e2d4c18483d707b62f1c5aa835f103e190c2f78843065a0d6c1b1831303621af409c87ba88d70edc5a981b505ee21dc46d8b5511561172234cbc9098111761c283d688af207c1db8b53062621dc2d785a9036206d436f841c839307247e6445383923f2a224c5eb0c8911162618bb5097510d61d084350e0e1c5c37d429596a20a545d982908887207c2f4864488732d4c0b9817511ad10de20f8846886b1854312866488470edc5a981b510f22d5a210c87f16ad107637d814d0df10e5e094839687ab055c0a886f6872f0f540da4103872e1dcc17e40ff81fe040c2e58a310052009c20e88510aea0e8220fca350aea0e8220eca310206172c1ce8b51052a2ecc148440b8bca167a202c15902aa1bda1ffca1513fa0f621e2c309072a28541ec4361862a0e541b6836081ff00cc01a80370052009c00181b9169a173407f83c507fb2d4c18a834916a207c4148434996a60dac40f86d906b61bec0a68a2d076e0d241e7832516ad0f565a983490316235a1e9c5f71156191446d812305ed0f3e2d080f1036a222c4cf43cb899a12fa1e2cb4d01fe00dc01a802700622d4c019831500520dac0dc83c5103e190c1ad85ef064a2d5a1e2cb5103e20a421a4c12906910eb64fe86d9075a1bea1e1c73b0e7e2da21dfca9508dd0ef648a8be312250eb639f873b140e282c50a8a1316aa0f641ac8389075a26744dc8b69163e21041ddca9316690ede5a988d9182e235a0e4cfc703923f221d0c3a116990e5e1bd8b01072d05060a081430ded0ed635e837a873b2d342ba839c87631dec3bc81b086f725741bd43ad8e7e1ce41ac817703690e964058c0d10210e8e4aa82fd160205dc3db814703690e8632f8bf10cc10e765a6883f0bd2197a1cdc13503690e663ba877303610e5e3d889970eea1dcc44681b0872b207c2f48642826f04e409b87ba870f1af40d8437f943e267a1a7cb5103fa0a4218ac9fd069d04461af8111103e0c521bdc95b03610cbe5a988db065e0d6a1b6cb51105e07c4149436b950e2d5a1b4c72b17fe1cb21b1cb530c820d6c098815105ee0d8a1b2c91b123a2da21b1c1b510ee235a189c31316a504465a88295022220bc1b0c64317e219021afca1513fa0f6a14dcb51105e0a6a1aec13303690d6e37c8bff0ded05fe5a9813305ee06d40bf88d686b32bdc57e8b6886ab2234485434f941628545aa838507b10d260bf81b4867b267c60f8998867321cc4354335831e06d2198c90d182e242a184c81f06110cbe0a882f6865b2a1c5ab432b90fa2b7c5314077881601dc2454329852a2d42193cbfb06490a1e1438b54864b2d4c35481b1115221cc46c429185222d42191c9630eea17c42cf432192c206c218fc1c909f50c7635a8b5686371dbc17e4315861204441ed85e9142a190a189c8a910e22362184c9fd0bee190a182c1b505ee) (ReplayFast.packedGroup 6 0x6d21e0c0d105390b364d489a516d109064a1894705cd08f62e482fc846f127c0c0847a8427210c5a882cd109a2d32106cb5105560d620f5c415082e2d340efc5c90cbd07660c3835883af0c7408b41cd878226b45aa40ed88962d62052c1b90a91028e4a689490361002e0eb84b7039a07641018d4103be08f411b800b014607ac1068d211a1e348c6678213014a3344688860f194502966548cbd014a33446678d111a1e32c465980ed0c9e2d32052cccb1972332466f8cf1014a341a11bc23719b209040778cec847b0904077823d19e234240058d22896f07546b541d79afa35ec25b81d71ad912de1018d3d04b209b4128c1d51ad1080e12884b704763424101823d19e512de68f823b1a0633e467d8d1d1a222e6c687423b840633bc6768213040b077466a420383ba08dc66d41dd847612dc25c8203040a12d40ee44b983da329a25bc46b196d12d663a857718ed12c671580071c5912b673280051ccd12ae2558b4d1e56106c79644ab9e5628c479644a996ae3e345458f8e893b3ee42678fb689273f5c0e58fd8847f3f7c0048fe0847b08dc66f823f08d607ac65d4237847a124c0f68236892711ac65c44899cae224472c446d9bc209e46f1446b9962173465944599a1e344434586850369115e7518eb71d723aa47558e9d178a3a5221ccb530ab627f41db4437836a06fc0d9443590f626020bcc5550e0105ce5ab817902e62982211c87711c1107e5a988db11c215640b981b4880b133c55284c287ab248c1ea43fd8b5a1e32081c3f507d6040c32343d5925206d21e9c5e50bce06c21e7cb4d0b7a198409887b6878b3dc422c8f7287771cbc0a180e303690ed65ab8a67182629a2099cb4d023204cc330439792ee2d520a1c72b02861cba1cac38106ee06ca1b6cb5b092e11e21b5cb4d0c0a0d8641f865e86bf2d343318107069319bc0da433181a20f6a192c47d09022d9a190cb5b090a060c238431b83ce01fa061c0bb169902fe05f80c3035d0c562198431035d0c4e23f848316cd0a265188b4c84cb2d544be8c1312fd041e5a68663020e197a0cec97916a905ae5318b5682cf09840d941419386271c0da413782ce06745b44117845e2e041194115836a001415a40ff8eaa1d4c5b4406b92c60c8201bc76d0ed600d645781b0805b2d4440f802c8067207c4044031937a26dc0da402d96a21b642f4883f0749009e3e88b68804b00cc01a8b53006200b401b80030052009401380ff00d601cc1b5832f06c20d6c08a86af16ad04565a9835f051211ac22e81038b5e2d5207ec2f711b503ee6cb8dac81e337841328de281d32f84334407593422fb44cd4073822a2d32035c0ff006600d45a98031005a00dc0018029004a009c0dc810306d60cbc1ad806b0d5e2d5a035c31300d62d4c1b5831506c20e5c4238a31065e0d6c2e4816b01d201cc5a9836102160ff2039c4350f760e540da8439133e03c40d886a916ad01ae1898b53065e0c545a6811716a60dac1ad806b16a60dac1cb835b145a0cc41928b5680d72d4c1b586410636190c4258073076e05045ac8a2d06920e5408386830d0204dc0d880fb01fa17bc3dd87b70576267c5a886bf15f62c14208889105720db460b88f700d601d40e58b690e7e2d5c52d8a9e86db2d4c1b588db06ca072c035434996a60dac1db81b510f22d5a19ccb510db22042198c0e5079d05ae1cb8b53076e28b4436816b020206d2035cb5b084a0b1c225849116ce01ac0f884c086372d4c1db8141145a0c6a189cb5306d60cbc1ad831506720d841898b55070a2d641a48b5316b610941df833086932d440fe82ed16b50ce65a9836b062a0cbc1ad833916a20db41a480e5064a2d5a1b6c6430bde0c945ab432d96b6109424b82c6827326045aa40e981d204e40d8431b90da0db40b542d596b61094149c499058d0a265a988ab0bd6236c322866d05ed05fe4d08bef133d05ae446816b133d05061cb817f0c81040e0818289006a2d4c01980370052009c0a088470b920b520a0c1b90512009c0148037006600d45a98103005a009407f8b4d022e212c16a85c7065a0ed40d8888d0512040c35d8b01004e00a401b8033006a2d4c016802501fe2d3408b884b05aa0cb41498739003605043c886d50d5e2d5a0a0c1b90512040c35d8b01004e00a401b8033006a2d4c016802501fe2d3408b884b05aa171c1968a2d0e7200440a087b9104e20b40a887cd0dfa1b5c0d8837b11520c6c5488a9316d20d9450388da863710545a988a9065a245418d83b710e62d5a1dac7390dae1a8c37e431b919221ac5208b56852710140ad881f105e1ee45a8877705250b5658086bb0f621ecc18d877702a22d44149882f065a0d6a081c28905aa06e40018a31108e172408142d5806a2d4c1968289006600b40138025006e03fc0dc8003006a2d4c16a8b4d022e212c0078a2d020617042e381b505ee222c20a83bd11520e640d886d70d7a0ed410a86ef0d42290c5ab43b590962d4c51681030b820bdc0da888b082a0ef445485c703620d6c3548b56873b168419143958262049c320435985262d42081c359076a040a16acb4d022e212c16a8b51103e1b641ad86fb074a1c5438587130bde0c6c20d85c107290d665808177133a265c0da888d026a0e643db42d5969a0b2408b414182820f543dc42c788de2d6a14dcfa1038e))) (q (ReplayFast.packedGroup 6 0x162c758422b8456137474d422b891208ac12a82711c9d12262448e868457127411585891c29127624985871bfd124e21b85851bd110de13385831ba5099e13385811b79099e133857f1b5d099e12982671b31094e0ea82531b09075612181d51ae500be0dc805b005d0e061c0892712620ddc21b440b8e8e076c270439d92ba169c0dd87690b8a102a16cc1bb0b720e720a9c2d902a50c0e278830288cf13fc253431989fe119a17fc4ff0631096627e82fe83bb077412c421183ba33fc10884a91a2d090e0ee82430926340214dc29b0939166614d85988b2b16542cc46099eda3dfa2fdcf6f1ef9179e7b68f7c8bcb3d347ae45e39e9a3d6a2f0cf1b04f9177e77b8f0c8bbb3be478545db9dee3c2a2eccecd1dc9175e7678ee28bab3a9475d45d39d4e3aea2e8cea71d79173e1358e908413382410445cb9c1608222dacddf1be516b66ee8df28b3f377c6fa459d9b6a371a005c00b1b4909b60058da284b333fc12141dd84b2077466b425999a633aa11fcfcf047d09467e78fd4817b02f46c64229817a362a005c0bd0016363a101c2291ae902f62ce825104da096405e82031a7d16761148d788b3708a46bb423f9fa608fa0e4cfc5039112767da849c8b333ecc24e44f99f6213e22cbcfaf09f10a6e7c5829a8b2b3e2414d44b59f0e12d2255cf85096911ae7c1846a84fb3ca413e427b9e4e09ea229cf2508a612ac798445388a63cf22c9cee90b233b542c7cec30b1b3ab42c5ce9709bb1224741426b9caa09aa134ce5304d1095e7288256895b393412a448984e213742568e4b0912396a256c4ad1cd113767398e748413386c10442459c32091211cce17047112c6709822a84e3162413884b11c22137471044b1896238ba2c4cdfb0b0f37942c2cdcf0b0736e42c0cdab0aff3654133cd8104a707546b742439a2a08420eac4a903aa099c1298d371a26090a0eac1d51ac512a667e849399a6339a0f6cc6703d909fe63281ec847f09fc11f84931fb908fe11f8fe484ff09fc25484931fb512a611f8fe285370a6c7cf84a91f290a6e14d8fa8896b12d47ce84a91f2512d614d8fa688d711ac7cd84a91f2111ae14d8fa484fb09f42558f3484fb114c7a0427b84f612ac799427b88a63cfa13ac27509563cba13ac4531e7509ae13582750912398a13ac4ad1ce109ae7398e7c84d309a413584891cc109ae2568e6e84d339cc73d425784ae09a42448e5e84d312b473642579ce639e212ac25504ae122472e4257895a39aa12ace731ced0826104825509ba38a212ac4b11c6d091613e824509ba389a122c4b11c6908e613d823909ba389211cc4b11c6508ae13a822b09ba388a115c4b11c6108a6114826b017a34ec12b422983aa359a108c21104d209541228d38842307546b241ed847211ac0f6822b042208a425a442b88562d622becf9709363e622bdca430d561d9c298431b89c62d6204fc1bb013e0c6a106cb51030e0832277c3ef09dd15e61f78b5515be13ba25cc1bb0b4a167a03fc1bb010e01fa20dcb51107e12e2144c57908360a222bcc9c907b905e639e8178816b06ec05a809f00fd07e606881f90586065c14e43df943e28b451580c307bd0c8e0dd832288df11bc5ad45078c8a2f9c325429796a20d645d4829683970fc40e584810a0d0e961d28b50816706fc0594447888e2d62003c00710b90ebe1d78b548acb000443541c7838e2a7a2b0ca6516ad157e0e585068a9b20345a8454990122d422a3c1bf0bc515164bf8b548a8725ec5aa42e980020ba22a0c97d16a914fe001858c8a7b070c51f453b91c22d4a29cc8df16a505160de814487670ecc5aa453783821b5229ac1bb00fd0d2e1a58b528a6706e4017445188a22d62227c44f16b111362268b5888ef11dc5ad447188e22d6a239c47316b514c60de86a085bb001c16e435386a62d4a1a8c35116a50d361a68b528a5f11e45ad452d94ce2d5a295ca6916ad14a646b8b528a4f29ac5ab452591b22d4a291c1cb1651148646e8b528013002459a451f901e2d4228eca6116ad043e0878b4c821b04345a6451b852e2d4214cc29916a114663328b4c8a2f06ec2cf45158cd22d32289c65f1699143e3308b4c89ef20445a8445b8cc62d3222ac80b16a1093e4038b5084770024287420588aa116c5b340f996ae2a1c267816a808f011c2b08b52817b093c05e8d1901de343c6888d1b0cea2d3467d8cff19d2081466780d319a102f627b823b19f633e407c823b19f213dc05e820519d6334c11c846b03da08ac10884b5045231945be8c6681f3339467480f9040902f666780bd19a114460f182c30539143677d80311df9142e5a8880918062032284c0cf019606ba282c3f913e60f6a221c55b0885140e6c887411b250cae1958b568227044c5a64501837222b42b9854889f711dc5ad44b5896a31e211dc23b1a05127624e8fbc89f312747dd44f7847634120f6c1ed194911ae2358cb489eb2d5443e8a0d12f113ce46d8b5289df2d541f983f916a613b643e898086e33aa41b88eaa89d737843e38de289cf3bec4d68efc80c32d4c1a580610699139641f85690e6913863a681e1036a00140d944dd9c3e084c70e44db9bde37846f18bbc89af3aa44908eaa89ab0f5c5c783e089a320fc40344b98c0a201a24dc49b16b112de0b2844e88970b7c2624423893211ba20bc2f70846) (q (ReplayFast.packedGroup 6 0x39fc7444791915222b40d84297818e0a9c14b478b88c62d62382cb5715be21d40b5426d945a287c22e400b8afa09b43828d7f039e1e2c00547058452002a0e7c1cf1ad910ae5ad8f4308563d122becd33063a34d213fc57d16b507b60f6855d04fd1b4e369870516a51e3e79084031e3d1e2e10180bc8cf719ec5aa45c38bfe170c28b4789892e11ea3c3c6030ade18c23c2c497088d1e0e53d8a790369196e32d8b568f030fbc1f1477f8bfe180c0d84175831605d44cc405b80b61de23becb01160e130a3bdc18b02ea26823bcc0390a65143e05780df0a1d02b628c80ad0a251dde2d9819c8ecf2f9c09c4765831605ec2a1435f969a06d42b5835e8ec32d440c882c905291d7e5448b568e5b2a1c359835a8e1313cc0bd85248e0f0c3c17444038e0e28542018b528e0f28445aa43a1969a17241d041338e5a04ca377c7390d761cd235ccb5305ee1ae40da46cf8e721aec10a42c196a60bdc37740e596a60bdc0da88790a7502ce5a880c707ae2d6c5a880c70e0e0f6405982c101ca0fcc5a9840707de2d545ab8a8710fa037436746d18e721ab41078bdd0e011b3e1f78b5507e62d4c5a880c716ae15e45438adf10fa0b6c39c86af0a3a0524153876085832d4416086d0816728b45ad8b51018e039436783d9082a0fcc1f78b4d16aa17240598b5901c2125c384852e8d9f0394383875f16a2031c1ec8b01145a2d4406383f307de1b3c5aa86c90d761ce41538761842a1b741ac475f96a2031c15382968eab1ce40da4753932e1b2c4d081190369084610886c88e9f2c042e489968e6f06f40d8472d8246040428742118ada18e20eecde10f9e378a077c1dd01de0842394ce891d390866356882904311c9e7b88a7b1ee5073e6c881cf1b251c9629e8b688e432d640768bc3089d1c7e4d585bf13391c767a98f64816728b420a80b316991c6e128823e8e3336443a68d928e2f36dc6df47158d761ccc0ab87ba8e271aec3dc81570e651c466f087d31bc5050677d81411df91c3e08c81010a81051e3db81470f611c3609c812903391bc616689a081671bc458085c90d8d027604e80b28e17243c60a89108e132d4c2ac8a8f0d251c1e5a881f08e0b391c2108e488deb17044ce81350f6d1bce4d08119132d1bc658085c9047a051c3db46e98f7e1ba2377c1b5082e21dc5ee85388ddb15d45a6413382661502375c53103611ba63e28b688dbf3bcc78340e381c602c439a46d5882a2d32369ce4705e63922368c19105211b3e5a984070d291b3624b852e86230c4417440d581aa02ac28746cb911626840c589148d931b0c363c2db13390d3e161834e8d8b0bdc0da888b12291b0e5f785c10d191b061f783d88d7321e429040e596a2031c07283f307b103965a88b530cee2d545ab887d01ca0bc45a940e596a219dc0f880c7054e0a5c1ac8b5b0332065c36e80e48d6f1be406d86fe85e32a1c17840e596a612f45ab8a8716aa21f42678445160e1adc2e6807f035e0f64000840709ea13bc29280e505b6154c39c81b10d7a085235bcb530d7228b460a83dd1336101c4d389ab0d6e14ea35cc99d05b61ce435d82148d6f23c447983ba8d6b2fe437d46ab9eae1a967b48f788d47105426a41cd839a06ca350c595095607242cb825106c608fa102c20503651a7e35986f681c302c4070850e8d3b1f0c0da469b8d7e111a34cc6d70db606c234bcdbf1ba9187e30f8b5a8d2b2d4c48f8089011e0ef42b6890f152a14bc547841e8d2713cc607852086bb2d342e4899d02ee0d7428c46918b62260a347c7c30b821eda343cb4d14561a1a346c2db036a222c4d04687969a17242ba85128d07169c28b468182d60554293467f96a20a445d2851a8a2b1aec3e087b888b714545f6845a8cfb21f406ec52501ba14ea088cb55050e0b6c2d881108cf70b6c0da88770a8919e65a6866d0b7e146233bc1f10ce7133425e467196aa21f4579819c8ccb19945ad466996a6156c54385248ccf282c2ad85b31052190a332c191093e0b1a15bcb5710fa1acc07c42a396a20a8c15b851a8cc7207c329410387e619b4081466190320ce232fc0c1018a06ba179c21b05e62d5232ecb53090a01141a5465b8d6229ec28e46559032194e36c8812833f067c5b4429383020a4a307c2f70f9a183a2a6c24f18021532328c5510149193e37286e30361192e37384708c93060c0d7464795221cfc397463f85820a7231cc90b121e05d41dd46378dc21b7c0d846318aa60292315cb550b562bcc295cb5510fa16320c2c52b030a05aa20bc41716a5189e0c888190dba13da30ac0c70c2900ce0c886dd0065189606286128c3f11c45d5852e8c370bbc1744617899a07dc25f41ff840207fc0d7442f885e10b40d7461585820aac0be829c8c2700ec0c98532880f101c5068b548c23290452181b08c1f0d943e482f68b2729042c8c88d0ac9163e2c789f908062d522c7c9ff16a516365aa89f30339162e5a886d91032147a2c4cb510dca183412745879ea23d8a13acf471e4609d22c2ceff1e21160e76b8ef08b033b5c775457f9d5e3b1227fce851d3112c67428e9e895b12c425644fd9bce37f2278cde71c05099e1338dd089c336ec6e844dd9b76375a254cd711b1107560ea8d82894f35c46c144898912164c780448984e21644776427184e2163c76c427184aa163476342558456) (ReplayFast.packedGroup 6 0x1fca462c26304ba2d9a076cb5902ba03b2461c5bb0971230635687c10e7214da45ec21310760be2251cb5909460bea3e6ce0f105e383205ec7cd017a22ec6c340bd817a367a45dcd911b262ebc6bf46518be61942375c6110dd522e61c286c0913320ec423889916a122de15280d1030e14423e3c0df036907960f284290f8d22be5a9852117b614ea453c5c9101922962e480ac91472d4441d86e7049d0c2e18582e885f72d6427182fa91430a0433946cd884a1b3202dc18900b517f62fe86010361227e2d48516913b265c60d8998913728b451583d7113303445a643ad96a20eb419443f587ea2d4a1a7c34f16a1225e39c86af0dfd22565118a2d07b5224e43d8542911f0fc45b3435996a20a9c063835890cf0fac1f0466996a621cc3344807969a28ac1d0464596a203443b045b596a20d645c982988b3f16d42cf8de11bc637645de8dca8bcb1914091864283570a9c0f8829c833f06ac0cf45e3899e2b7c4074549818e181c2a4427d84fa179212bc27d0bc508e611c8256845308a46cf47cd817a36822f2c7cd0bc9114e3e68f5884d7114c77f8f1484d309a4369826b1d251f4e1348e8e8f8b09a4746445388a61f4a13dcf1904f517b606985ed1699181e069860716991e6e00a8866813b008404e47058e0a2d5a31fc2a7018e064431f47878db61e1a02dc0b700b51d9e3cd8b5a85270a4c5ad47658cc22d422c9c95b0b2511e624d8478896f2d6427184b68bf310b44034501924e0e5449885f888bf154c28043c59ee23dcc1e2845e83171f145aa417b82f62d540c587670ec91a4e3498b528a9b15345a8421d85e6087217ac2f3168a0bd2254c59b09510c8e2d485c7064520263ad8808910f109c21481ae910b0c5425e406d96b611c4163806d09222d9a441c5570a71220618a82e890ff17dc41d876f0cc521c62128b5890db21f45a9486b9e2e09ea434c5750e550a7e154829f16cd219e217870690cb20ec31c48638ae618e2430c9431602267242fc0c701d51cc639e873090bb07c41538230901316ac40440cd882a0f8a064c0c9019a06ba42dc87d0cd110ae21585e290b33a0474443c7878e139c5aa4857916622d442548559e06214e3e98f1308a5214640f8842909f212c127484d94e23dca3aac73d0ea9212e3b6876b036121160ac81b4878f3bec1e38efc824b344468781250cea2d32421c45518121522420c9071d2920e626b8b52906b3aa45e28eaa8b0b161413a483396a21b6441d851e806b22c401a4513969a2894289483196a2093c5f9851e90471edc5fe87b48d071d6c2e386828b4f17c42d3875b101120762ad882f0df11aae6e584eb1baa37aa1b7c7cd0d550ad61b78b54813b0ad404e416784be059a227c385099a1312223c44700ae113a40acb570d5e05aa408c7390d761cca407c4e303d21302406c0ad028e0d7217ec5c70eea0bf2405c95312ae06c2404c9570b8e145a403c38b05de1c1a05fc199001a00ec05f44db9be2136c6e58dd481c7038c0da4801819a14ca05fc1af017e14ca3ffc5730db6153c05247fd83ba1c440da445f88be2d9a280c6db0a011fee4fe855b0c8906de0a581b68737051c3db839b13350c7e4d6831e8fef1f347ab47f58b5e06d23f9cb590932111a3f8cb590932113a230c46116b11fbe306860b03611fb63bd83bc821f04345c5810e8fd717344cb47e98ede1f9e5808ad4884316a443a81b085e70bcc2108b528387070c5b447e1907a1ec22b0c56116ad1f763c18003036516262c48b508ac315845fd852680ab015403940ed809603b2116c14b055e08b22c7c58f13e60eba2c5c58b16a11f6e2e3864e8b1320ec2c4458b9076162a3ecce951d663ad426b8e8109fd1f5e1f7838907b1078629d80dd031606d20edcd911b26076c0f081b2869319b41a44049845a012411847d5823e04845b3478f907e1952370ca8b08e5185e37084330c2e0c52370c4cd0982130c0fa82808c2f0a0430b46318c021b842b886308d4313341d745f9838206d22f0c0d101a613da147c28f0bf213da2a1cb550ece150a285cb510bee2c8c285427f84fe1a82215c78f0bc109d6215878f04e911ae13f846a88a71e3c229459b8afa166a256c6d30959095e369825684d31b4c13445cf8da6173a114c57d0451080e2be8202817b15f405e427183da1b4c2be82711dd508ae2be86d303da08aa133c57d03da099a21bc57d03da10da12ac1ed0afa1b4c12a8ec483ab07b42be81d4893b15f40f6849c892707b42be84931bf9090e2be81ed048503be2be81ed01dd1676005859c8b2b09fc2ca429b84fe0a6a2ccc27f0b3112d613f84b4895709fc25545e5885617922f1c42b0bc509ee3c7827a84fb1e3c78e827c8fa710ac7a447cd88563d2a3e4c5ef0be606c2169c4e9092a1064169823a8f8f058c0a244d189a22d423dec197033206ba0bcc1790aaa1cf43de47c58a86303c2a04113969a02ec08947bf8e021ef65fd86fa87033aa41c08eaa8eef2d6c24f8193058d0dbe4fb877686a3378413b8de280832d4c1b7804106a11e9e2e0899a8ceb344433a8d0e8f4b333c2f68cd08e0b184438281b08f3f3dc43c18f728f3b2d4416180b90a35094e0f6857d04a6140c07d479b890a061c3cac471179a11ca1d5ca1f13d9086e10d83ab012e067204ac093012a06722b1c5630a9602921b8c3711d3a)))) (q (q (ReplayFast.packedGroup 6 0xc241db478f8c0a1e3a3cdc0110f35027600f809c8c7f078c31f4231929a08c2338c67116a9162e2c58b508c6322b4318414f863a053a10fc891043d270e4f983aa816b021c05a49c1870a0fbc1ec47e18b921f82256c83d0159124e24984ac93470fcc47e4983960e260a409c83b09e31d5c409422f918a08ba1b9cdeb09e10a961b98166842f0e1410b429996a20a940f8829892db0fbc14183d886230c4444e40fb81f61372433c38510cd24164828b5086df12ac235836e924f294c4d1490583fa241241ac4b10b71150675a896c89fb20ec418412f8c421502095cd110256343a096cd0f025a04ba1bbc4531ed10a86150829c83b7249c1bb84ad03b6138427e45979d523aac46a85968fb325b441a87d8937f3a742dc4931926203c46f549bb9c0a09124dccf7108c23dca4dbcd9b12c91c6638c87fc8817102c6c942318b5608c22dcceb312d912e62dc84b886e70dcc462475b894e03ea2e1c1f503ee06ba118c75b0b850136505804c845f08bc5ce823089f303ec6e044e181f6138220bc713082d0d8e27c8362936b3bbc4d9ceb312da3b6a3a6cadf0e99079613980050ff9076e6c88d9303b606fc0f249319b82372c3558dd5126126c67778854935f2b7c56a42399c0208e2352c0fb1b823752097c12f16cd19861588660893b1274256427f8bce1fdc352827e9347295409c43c1854a07c41e0404d85ee01324d0c55709e524ce41d86ce8c2721f456f870c8a673dc44998f72816f1ce435786fc80b3016405b8612881300ec29942b38566102433049958afe1602288c0b9054e14424c9c67b17d204424c8c4c9098115fe27f857e8eb31d643ad81b0931b26ac0c5434b96a60fcc1a5410f821e2d324c4c2c301a20a424c3c5550cde141a298c6bd0a61261651686c89307173444e4981945a288c26a497f90fa0e5a3d3c9ab0f4d227e3b6889e869f03441a7497d8e7a155437d497b85da2d624bcc41107ce0f6a4bbc2db133d25ce20189f707b1227e2e3889e87830b241e0497185b625be2d78264929f17a42fb894e925715cc0524929927e1b22492c40313ee0f6a2c8c8750b2119c62d986709233282c43e852486df0a6c27c836e8e9b21f40ce474791261fd20f2c7470e9a06d20a5c14b03c9226e43a859284e737841398de28f9b052c0a240db81b61cba339c3850ce501363498557082d0096012804c8e37287c44d46e991220ba2369c8750569165e49381b48afb0ae45b344898f861f04374892503690dbe0e483630e3509d62cb836283db24a4495836e81a724a406989190f9a09d436981ed0afa122478842539232034c129427f925609fa2bfc9290afd176649485d888eb24a423a42719252034c48c87cd04e1099e069891904cd10de0698919086d075606981d4893b034c48c849c8927034c48c849281df034c07740fb923203ea2cec9190b39002e48c800b1b6a37220e4c92b03910d8e495836292db24a47644969923236ca4b2c9191b6125864948eca8ce3282c33840e981d21462341c7c90d050136026853292bb130c5dc84bc8c9b17a41a4864c929f2d3420a83d6927b0f6449ccb9507c124de20a80d107ad1a763e0869c8cf314241eb435f969a17a4515867906bd09565a983f30cb908ae48c892901a608ac2bf892d04a924d60788dca926711840df8782926337b46db84e084df09bc5b344f189e208e2497c87d116124b641a8e9492573efc5838fc092533afc4948ebf128e3b02494cb5507123b0236acddb09b509de30385e90daa1172139c27704e606ca490cb55127e27dc2a049199b4e07cc6d4477196b6121430f41f383e62d443b84917818e0fcc1ec48dd9eca3c0c46e49138fee3da245ac8b3116a06c2171c2e3027119260c48648921f13f425647ff912226822fac5f5116a1ffa482cb510586034433f418f831e01d247ec41501760f6a2b2c1b1101615923d2c39307ad090e12180d3999e33443d280d3169923e63e28ea091ef2d5450585b3072d090e12180ef0cea33ea458cb5513e604e23c3c8b10f0d23d6242847288432d542a1842104c923c60c6819305bd23a60c4818305bd239e212880e83b32d441528b5103e20762447c3e7111d0e5675483951d55238611c8deb1c01140675485011d55237e5a881f10b6923764298f5284731f3411c44ad8f9a12b2122c7cd0489172e3e685ca84131f34104422b8f9a08aa12ac7cd04a9033e06780590a651f9e06885ed0d0d190e51286388af71af42bd4037916200da2ebc9550fcd115e505855b0c850dbe7448ea308ae174476585d71dbe176c779842b1e0e179c435836f04fd1c5e6f784db09d61c5a3c5cb5305ee105c2ac869288c311843c581b28e6315b439848db96b612140c3847091b31c545f7871290c722d443148d79116269c0bf41438aea20fc0a148d59d5224c475547dd8f161f72422c6b7108a1bfa343c687108e2d32330c4cb0abd121e243875f16a5162e3ab8b511076162c5fb866091a7005c00882de91a326ac080899c919f2d6c3668ba70659233640b882116d1232e2b6873d0e5d0eee47383ba919323140eb47f58fea2d52172c73b0e7e0b923c7cb230ec61e3a3eec4610fb9231e04680ea80872d643c28497008611423fac7f5050d224e5aa89a711251e163c28b588dd71ce437e46d780f6020436b86a90d7a1baa3f9cb5902ca) (q (ReplayFast.packedGroup 6 0x156c1db47b596ae2a1c3548a4306551ece5ac81650fe1148e504852281ff269416d855901fd019642989b51e05014e03280530f65148e58c8add0a451ece5ac816508991e0e49d82cc8d2706445098626891f182c404440d890e14ba1d2c757107a189a1d0c193143901de5ac807711e20cb21cfc31508f50cee212846a86673e0425540df8aaa141c06f87be80ef01dc2128b5880ef01dc5a68333093e2d5c51982f316a6282c2ad83b681ff03fc37d433380be127c20a82c70a5e0634199833b06ce013c4ec43178f661ed46044303909a3dc203fc1f700fd0bd626f84d90649096625e883d02e901de03b80510722289c2128b5881f3087412c831680ef03e403b83a5093e24fc4fb85e9103e261c41e85c916b22d5c1798425146611140ba8b0709c60e7c11f852d0e8d01de03b842516b101de03b8b5882eb0f3c36e82c680ef0e94222849f16ae28cc07c85e9103e261c17986d909c62c1c41e85c9079e0e7c25e823f099614b416d80770a8625040ba8a2d07c20cec29741758b9220f424f889d02ea064423d833b127a240c1d04175907a17a440f84f71096153c283888b069101de5ab8a3305e62d4c22b8a0b0ab616bc29481b5000a05d417a8a2d06060f84206848f0a5e0a4c03b452d94762d5a1e7c1f303e213da07ccb59084a03e41c8838f144d056e06a850f0df903e65ac842502b617241d2844509aa2c1c5168415113a03e41f983d90c0e240c51a40f982b60e945ac8425088a2c1c2e484d5145a227420a84e3093e2d5c519883d05e61a4c5a9815b09aa10541d28b59084a111458385c9145a227444884e3093e2d5c519883d05e603e40f987e10d7e113447a86a9027e14b40b58967079e156451c43cf8f06240c1e740f982b625045a983a516b210942228b0709aa28b420a84e305e612f407c8a3d0c0217f4425813f0fc128f62e4889d120628d2349c99d07f207cc3b5823f0d260b6c51dc6af02921472349cb530ab20384056869302da17f21fcc99d16a620340a3860705b60f642ac80e107f214a251cc0e10a5123d65a98631051903e65ab80f90d5218c4146415b82b610945ac45638ac606c20adca230b920e94179849f16ae056c3028a230b920e9424f83f3058e23c422289f1160e28d4481889c82b72d4c4f98a87058e23c42228b0711de22720a4c14902b61eca1d4c18111e90e7e1d4839f097908de2428236856712041594a378952140c4db4a35907a077a0e9c0b903a528ce545852e94631dbc30885d6945f1b741634a27893e1ddc50e82c6874b0e942128b58874b0e942fb8b23093e0b1c019876e874b0e942128b58874b0bcc24f82c70a5e23c42438a270cca207c24f82c70dba23c44a783a51079289e5a6893d08060cec5a9855b076d19e620a867894432d5c04c80a10d5e211428e4a1d831a06ba207c40f0649017602e862483a7064416481aa83a30b740e881d3036524e66f5824487fb1f0c1fe4347943a0d1c49c4a1d868e0f6249ac7c512691ac604786b113ad286e2e487b68937126c5ad48f7983623da436ceb70bb10e6648784eb092504ee1cc813b0479099e249826710d9285e26b8e8090db13ac487452590da149250ac87d11c527964f289e3049d23be5a988ab11de14ea491ce9509ae15fa205c71106a2102a244c9230911284e5fb851e91330fcc49e455196a6282c2a883b68cff084c44c867e8feb17244ce46ed8dda1fd23a5c2db0e960b32376c8770a85144e376851282ab18440b5852702aa0cd2508c7fd000609ca503c5890c2124464ce8c1513351d1617b89108e1720ec3ab87448a73247c38580ab0a71113e0f4844e825b04b46884a0195e62632083c575020d19462b9865093ff1924238498d8b622632386c70d03c204e24fdc0bb0d0d09ee781827a93f3077422c49f1817603324f6c7d31d412786782827a922315b448847458d761f043a2469193561a42362c2f70d8a15b4385453d899614f24edcbef0f75276628480cc853322dc67c414b8306052a0eccb51030e07645c982988403080417649d78eae1a743c6423f899e2b7c25e41c9839208fa4e8cb510ec6206c28549cf96a21d5c41d84f683b73a045a985b90a823aa475581db09fd16a62d4819c8baf2c8c56f85d68e8b1eec5f7851482b3056428e46ab8d5608e23a1c7430e8a2da23d3cc150f4d0d8e3398bcf06c527365e784bc932303bc25349359d4224c675b8968900f0e141f5893c87970b7c1734363870a0f2a14dcf551eca3dec255829b03920d8c11f453d89921f52235c4d913210f561ea853c87832d342ba8847100d05f60be83c086c70d8c2358f771e9e161a26ecdb71b7e137449846899dea3c1a249cdb7086e243c49a849289eb0fbc27a453d8d1214f2407c4cd101d271e4d5899e86f3136426484c0854b23141bc82a4913f026404487f488db17bc44f426f9bc2378c236826e8817102c6c848dd91ba3dd24e2cf710fba3dca4b0c5690e5d1c1e1c787068daf2d440f883588b9702143b986d6817f004400780be84d3172c1344209841209a22e7c5cb0b9d094610485ce8393072412845d992c217624b4c9611dbd08a61148968817b02f44b442459c0e09124b2cd9d12c90b4624382d0809b01345a9494f8c0e253a3a6c74d16a9184e3098b548b2325042c842778bee09da366c6cd16b50c262428b53090e) (ReplayFast.packedGroup 6 0x259e2ad872c8faf250c3eb8b54852f07c414b494f836222342b2494d9116227249dc50d00060732194c21310760ca2497c487093611da491c2db111624fc1aa4789890a1e2247acb07160211a2477c5cb036105f62f4817d169913ee3af84fa87bb10441f283dc8acf152c2b380a48f4f17044d58b0112861e9c43044bf939a12fa472ca0b0ab62a1c50a487790ee238a44fc6370df1220e41d833891032d6c24c842508ed10a65ad8429058d16de47882d48b230e142c845a38b4616dc28b4777884a2d62114c2291b2202f41018d6d175a364a245cb530ebe122a171c2e316a9033e0678b568ddb2d5450586ec8c03109430044fd89fa2d420f0c1e116a91d1604787448d63028435845d78ede175a1ddc8e5077514e629c8b528a47287c3bb41ad835a148a278c1f709e114962928b5288af24fc22b485b946a2d32328c6e50ca10ea61d48b5a909b26345aa484394022d5240ac09b113d1d464978b54894b126c252446988d212ea383c75116a116864ed87b886cf2a341b3420184022d520f3c84316a102d60f380b4885b10b4383446d928a11b2144c403051107360e68efa8a131684284480996b60b1c5d3852e880b07cc2678aaf09790aa6583840480bb0aa402e47fb903e1b9a3adc75b16a91fe61d082d48383070428647f58d5e07ea3f1c75504291f2e3de82c68f8f20bc40f851a8f3b2d642288ba308991e6e48f853e8eef28b451580c307b91806271844e839b3bf41e381cc86c32d342b7860106c103d607a80ea8eb70bbc1d7475188aa301412746ff903e1b640bc46e78db2225a370cb570d662b840c246c796b60634219846e8a4f22040d74335902a0cd4293467d95162d5a33ccb5b090e11c233ac6dd08e119966bf8d6d0a061d6a1bec491092a1f52138cb07160212ea133c26713f2243a069c2710b0a034c2738ed285d70bac185437596aa2d4c4f98b5715be2a1c4978613019d0d5650f817e859f287c1aa42a59e0a214a10dc9f70435096e12f8261054a0dd41be81b282cb0594167825a8caf2b843088ad485c70b3417146419b7e376c38b45ed8bda0f5a315ca2d14460f721faca0d07e913f632784fc8b771b6436845af8ab62a1c381459187de27c208cc6e7058d04060808119031513ee5ad8499084a13ea296c7910b21109e5ad84270525149648f88828a471f2c30745199cfe248a284c5bb0a2d141e5aa894d0c5513c60068281011614d2110ca230fe9082e110820b0b6913765a882a703c61e7226dc5590f7d128e0a386c6868b18141a2449f9416156c32044579156270a221c63103611076201893c87f30b7c33c4345907a13c20e5ca230159017626981ca806711d42ed402f87f200bc2128b58805f00bc02e849f068a302401982c6868b127c517802f103e01743328454805f127c30385e90bee2d344a7841511e20e441ed82c7062a00bc1a2847286bb0fcc16f89f085af0b5c11d40ad815a0d721fccb5716a62a1c43e8a0b0ab60eda1d2c05b035d0d9e410852286a7197c1ec425990321acc37f42378b62275a100c93f15ce26a449741e18e4e25c43cf41378e7a1bf2081cae50221033e5a9887d15be14940f085530c22205202ec05d084a2d6203bc67d16a5017602e8b2317ee279c4ee89d313c6127c0ba8103145e207c1638181026e08dc478818d0a5e01dc02f84150a12276419b83e706ce224422280cf11221114583889d0b91033e583889d0b9a2d6408682bf05e901de24f8a2f16ae0b1c0ba8b2300ee033c1008b58846f01dc3838b58826f2d4c22b855b0ff616bc20e86fb0e121f1a081c05d164627744e9849f02ea0b1c0818137144e23c44f883f301762d5c5a9887d11de11144c1807e826f01dc3838b5881ff26a407f410396ae017424f82c711e205d451789e313ba2c8c03b80cf04022d62067cb4d03022fdc5908b1b164620f42e48519015a1114583899d101a0d744d487e30d5e1bfc3a8813680bb01745a68415093e040c218843316ae142433c83db11e20b7c37080cf0aba249411b834508e508de5ab8b5310fa0eda081c103071e0e44513417b96a6282c42d8b528207040c5ac4175890e14ba081c05d169a10541eb80cb00ee1c1c513405d80ba10945ac405d8bd2207c02e8c0d093e28bc33284f71079017602e842516b1017602e817b02ea127c16388f1093e2d5c5198237103e17a44c38a2f088a096458384cf099a224c081889703690c4642587e08207040c38f8a2d07c1017602e838f0722289a186c30d036501760bd8077088a2c1c02e849f058e063447a85c882f7127c5a9840d02ea28bc5ab887d02f6127c18888f1058d05ee40f85e91416156c2218529058e0604478841d04b20d2426784cd02f50c4624f840d02ea1a8c26a8445145a2c1c41e85c9113a22442518b5316ae21f41fc81f30ff208fc056852d06b908063cd8201074107b6192835282eb0e4c404859b017a002c42682371ada28dc6e2859f088a2c1c4a084e71dce127c5ab8f4f145e3eb47878077107a17247c086650eee0b1c6fb818d11ea339440f85e90cea05d44c384f7074a19cc4258db71da2153c283866d0f3e18c47408f611b7e09446ed84db13761f140f6823909ba094c67c86790cae0c4247ac4d505c228b4188865e909b127c5ab8b5310fa28cc505855b076d2026077824319f21a8c67247f19416))) (q (ReplayFast.packedGroup 6 0x1d5439a478f8f1e2d322d4cb5512a216a24b2c6b316ad22ee54389da8af71b8c2bd4243848626dc4b288bb094d25a651683da918717244614963943e163a4afc90f0a0613824a7c0fb11c208e4491c0f11025214e429893b1e05073e4db81cf01dd1e765ac84970f39242e2df89c68d8f2d6c24c86c680bf017c395474b903e0ce23a1c9a90e861d2a47bc4e303d2261a461ca2b113921fe41489668913122434e453b804e14ea437ca1f14a50d3e1c787bd069d204e6e584e0900b20145ad47b190761ec2402c48513fd1f5e3b7824e8a5b14b40d840ef81de26dc4b288bb132119c6142898c8b3b2d5443e8af311ee19c20fcc59d03f11f4e75c89688bb33ae42ec45d18fa617423e6c7d31d451f163e285d0848b37b412242399bda08e2114c2291b851ee61148dc4801708a400540bd817a370a3a2c0bd1b8912a605e800a84a7094c6e04243848612a22cdc2430b3503be07784a88d27121c24d852e8acb15940d84195832a1a4a239c47316b514c63ac853089a728b42694717916a253a332c7b916a11946591887e8c2b242c5aa45d383061f320b0c1610ba517fe4a9886e8b4717fc2d1460f8142248a2e7c9550fad151e0448744875b251446140e981d22d321d5c5c10a8d0ea6456865085571b643aa89f8853b22ac1d542998bd233ea0fcc59f03f1082615583ac83f3258c104417d82fa02f411482031afe35b45ad81810c1e2d620bec00b05320ea46db861504a2173c6fc817d1b6e18541288df90b9e0ea45ad863f03f105f66e5871702fa2d6a14ccdc30b3e09442e78df91bee19045ad829903a626341018d6d0ece2d6214ccb4d0bd21a1a142c0ef0b3505f614281d319f203bc0be88050d0d0a164c682031ada1d9c5ac417d903228dc6b686d902fa204a0fcc29d0532371436a8dc112f6031c36c883b0d9e0a9c45b81f90a2219940cc80ef19f61e3c2ba85e90ea60a1448b8a2d16aa257c58086b10cde1b224bdccf901de2d643b38664853b078c153829d1b8a1b546e08a5703f214440cc82df12f5295e67c80ef16b21d9c33246158752296452b829916b50a760f182a70c7e18544c680ef040633e414e8d6c8c2b166c51b898d0c2a35b214cc63f131a29742cd8d6d053203ba1d4cdb716a237dc1288a590eae0ea40778cfb107a17a43b243a98b3628dc4c68d6d07522d6252ec2031319296e6e584eb147d29660058dc50b3d1c5e6e28dd90e2d07ae0f583da94af372c00585ad0b3e13ac6db8dc2886f126c24c872a8467132413c8232873310dc1cc45198a322d4a239c48508e513c600984f08a8b23442a249df945a277c3a9c3f307b5163e0588752845b024c26681f5045913ce5a9852109e60bcc2c744e995be2d5a11dc4e9047525fe1408676800f209c00344ad969a17f4256490b95e625fa3b0c2f310fa09521d4cb5b09320ea237cc047008a1be228fc5c91446265a27bc51f17ee13da05ccb5101721d8222dcb4d0ade20fc22d40b18162242a529c8ab0d89151e2d887c31356151a4ccc55b0bc91f663ec85b88d4f1a04386464d903616cc326453183621a9c29847cb8f962d6a4c3c4cd0a83109426244ff8b72150449684fe8fd70fcc4f8440188022d522afcb550802170a29acb5b03320cb211ec8470d7a08f20efcb4d1446077a065c0cb0fd614d2269c5c913310fb64c386fc8563134c15883ed0abd1f3621987cc90a32d442fb88508e63232c5fe873094a320bc40c851a8d0b1054068838507c504966888d0f024a1a14280469f890e12145ab88290d3d0a760f482c3030e1f9c14e440188021d6a14bc29716a119ae2ba866a94372c0450d466796aa1d3456f866694970fcc47e48c78236231a333c667033926865a98045090a0fcc03043ad830e0eb2239c64908e526366bf85031489258e32089ba8cfb19f41b640a9814e02a437e491d88060f620ffc1ff05cd0a8615c82a0923725cc1cb4495892212545b345a392c6168a2e9c6bf10761caa0e0c1c103990d4e1f783528ba317442e9892d1d41220635e8310894f090c25346b18b9219ae515866a8c1f2d6c242888085770aec22241ad903616cc57986b0804f247448d81ad004e183a072c0e516a507765a981dd0e220392126cb070499039617b89a101c91496292891f0aae2632524cdb703e207a46df8df71b96375411c81e51bd5291e0f88b50948b361c4db43f9926e0e3c1fc46539076194a444c49b09321b643974449869211221a7c34f16a121be50f888d132d1596444886f0ac928fe6ec8dee947b29bc53a8b68947704ac0f24a3983e20d8a460c6bb118128d65a887e6937f3a5426b89be944f287c36449f583fa28020efcb4d108e077a4f7c9f513de0f0a4acc93f16aa25544ac8676849b1afc12687e0922b10fc30d40b1816224520e5cb4d107a17240e54a1d96b6125c1634a158b92288c0bb4a13907a17240a34a0d899e2762500c4e308d116be35785ae923324645a9475b96aa024c266875a93f31acc381445b88b62d324edc55b0df127665838b0109812736543851c8f1310943c44513969a20fc3028512938706c43c88650936b1b74163498d982213ca298c6990a61261e60086f6930722cc167484f969a28ac42d47b99076213a218c5c308621112084c7b902121ec24bdc97b16b51fc63f88b528ccf0bcc12a449f8cce20a42d98bf1093d) (q (ReplayFast.packedGroup 6 0x2d5c4fe852516a22a1c2ad85f50b9619a438482d9036206d435780b70d760d6c36e882f05fa0344194406d87822d4403681e316aa183c0cc819705062d6447b406d878207641e08b570b962d4c2ad8a8716a22d54068806d0332065c14181dd16022d64456879107fe1c6c1bd81bb0b8e0edc4cb87bd110e1ba20eecf0f1da633942cd8db7017a14c43208df9137624d46df8d7f1ada129c281894f09f63b6c6e584e116ae01b436e81dd121e14642c1864d10d62d4c2ad8a87016e18bc7a781f90e5a11d4773850d0bbe0a942c0842b1ea616143508f811ec20a6a1f2cf61053501b646f8b5101a20a5416582b916aa2ecc1f28b59084a0e144c384d900d90e6e04d808916020dec2e086f5182a0e6a16cc5cb05b118be2b6862e87cb0f941e0833188220cc2317cb530ab614940bc873d123e18ba0eecb530ab62a1c05b871103ba1ae417b856d02f21cf4317c62f0a7d24ee33a873085b30b640d84919921e23743fe8a1519f523766db890f14760e62468c0270b41102e6e58dd511c2102c4a745318b362632209c5f50a6108ee209823a9107165c2dc486d912221665808a808537182414d48438a0629123fcc3f307b11da625a8768838314cc0e088dc8fa7013414b47698b321da23bfcee706e21b7c435827d1db61f4a2b1c77f0ac51fde448851e8bb326a45b444d790da176426b88588fa73d3c3a1cee71ec23bbc326886b122618243d4874284d73d845ac89e1122618242ca81c904ea12ac7bc8f7b1ee23dcc3938f6508c63d4c49d826a8f57160413547a99ec22d647bc8f7b1ee23dcc3938f6508c61f4a152ced3054a16044af85188f2b1ea43d589968dd30bcc374404d809a2d5a3a1c5950e851da613a81c88e9f3bbc47989b284ff176c36f842b04fd1d0e0e484ab04e91a467a986908e5b3a542ea8a170f8917ee446874e84d73c0c13545878b0e3dda229c4530bf51a862298f6a8d231fdc7b5464d9dea3c222efcef30bbd16b67798f08895312a42d6459f8952167a005c00b0b3d16567d685948b333eb42cc42759f5a09d20cac19516a918ce04c88d0855720641554237811208da316c9a50e8518a63fc8b5a868b0d145ab462791062d42292c52516a5186e3508b548c2b27fc5aa460f93122d422dbc5b716b50e0e1c1861a89ef13dc5a845d38f2a2d6a158c483056116c60fa85d28b471da42d145498122183a1b8c37114d9094e12182528a4720f42f489bc809b01345ad44fb96a639fc4df434590f629e428e41ad8ab61cb20cac9ab0b62210c30a8947123901365ac804d169a0d142f4862682f71afc223404d809a2d640bd88390b3a2d4a0bdc04d0b3a1acc40c8b590932109405d819515e62d4c1f986d91466096435b823702f620643598af3046e183c0d681b482f722644b4894711ae1d52026cb59084a12640ca83ef070a01341d582930a9101360ca8b5902f620e40c08b5309f601320bdc19502f61acc40c84990a9221f41f783850a462bcc49f89f30d2218a20bdc80702f518a6543887d13991526359881907de0e14291842515e62d4c44c86d9146624fc35b88d7046e06d44eb897514410eae455893c832b06545ac8b55068b10945a68499075620643ab8a2f068a152445c419596aa02ec0ca88b880132a4c004419596b21d5c40c883b032a0b521d5ca7b169a18a453d8b59075518a62f4862796aa2bcc5a6883d0b9228ac05780e90c5218b431981ad0c9a0b6c53743ab969a20f43138a6b0c0e22e2026c04d123218b41d54a7b94f62d64212829294f729ec5a9881912cd08de04d823694f72d6431388990b6d27362128499136a273446b88448c4f27ac3ab8b590c4e20ea4bdc57714f50c0e4fe80e483870c0c4bd81c307892a062e3899694f72d34302885a937b15ac33786b080ef19e403b47d98b7226f43ec49359cfe2d4c74a84d7126926fe74489be809b06b40264a7588060fac33488a916a529be43d83968d1734443458d0e937b33ec4de4a6d9d2a27b445249bd824a12724bbce8b1d3a1f623e7cde30f9e37821cac02300420e52479c089011e165a476c09b0142165a00dc01900360e52452c931142e26da3dfc4f90d5607c46fb455f96aa07d4140855e8a0326f4280427f90d63eb413f40af914a2d32055c0af01561efa41cc499084a060441c48d59d56235447688f312ed29ae3ab862796b6189c2114a69821206d227fc4ff1db5073e6c381ce879710941e5429d8bee0a72081cb551286040a14ecb2305390b5e26f841905ad0dc64f68370936f3a244db4a6789f203ea258c4b109fd28a64ca8584936f1f344db442396b6109421145939152164a14ec9550539214e514800889cb1cf427247d390a63d4a249ccfb09250dc649883710fa503c607888e094cb36dc4a74a63927e0442530c4df09b22d9a26dca87112e1d5426d81b48d43024c350410382062d5252dca5b1b6e190202fc57700bd297e2e18362939b27345ab4a5d91d21e52499c6d9126516ee40c85ba94b328ac3a7422b894e13844878e950afe04941154a5788060f6a07ecb53133203f214ec9fd0539294e74584b091a302244688286946f13642648540914b20f4452459390e6164a4ffca0b0e991d2e3a58b5092f73dc453b8f729073121423d4395872a20e22ecc86d12f617624e3c503132213824dbc9310fa625ee4968e9c92a3) (ReplayFast.packedGroup 6 0x2d640698b5b084a0f040ed80e31da2201c46d832881c7076c02e8b5b16b210941088f0f0ece070c49f827101c50846672859b1b6e02f42988641137629b474a89ed03f21cb426b8b5b16b2034c02e84e71f0210940e18ee7101211147b08f4f08763dc413f41db80ba034c5ad8245090a2d64212883b03e607c40fb81f5176a19d440485d3100a20c424d818903b620ec2f4874a83b7076c46c84251e1e070c50f893f13ce1df437a821083b7076c7688617050224520edce951f0233942cd8db7017a14c432089bb16ae01740698b5b16b210940fa81f71012121433a824509ce27b40fc872d09ae174c0c48ee70bb607c40f98dcb078220ec0ed881f038613dc222893d087e0cfc293424596b210940f481c305cd08ae6db850309c20dcc3888351138907566db8ce50a6236fc6e58dd51afe07520edce951d023a2474e859b1b6e02f429886411376076c3bf41c3890a29720aac71314d1028e05184b8824b3a544dd88f9114a24c447087cf0701034e02e80d301fa2d5a07bc93912460912069c0d300ba250c1e080f71266194440387a716ae2b7c37f810b912606d207bcb590ece2d6c02e80d30ede250c5ab8b59084a202424d84850ba623a436c8adf078220ec4188b23100e24f44498403102a24cc39881b481af25dc76d40d396b601745a880d301ae2d640c3876716a6282c2ab83090ba5035e02e838316ae034c5a8818715be250c5ac87670ba62d4c2438a0b10fa184c2d4855102aa150a069c3c1070601745ab89430b96034c42380d7137a0f4c4468a5881af211c2ba8b51128603445808a2b05fa2494364810b0dde1b7414a40d380ba2d5c5a880fd05622d6406889791e1e0e0c7688ce50b3636dc05e85310c8237e44dd8dbf1afe35b42538503129e29b40fc872d08ea3a5467d84e70bba034c345839912ee3b6c344886b04fa3b9c77788551ec20ddc30480d705720b2c7a78f530f523d9407b8f0f10aa3d3c7a98f6506ee1ea430486dd0332065c0bc8731104e20b45498f8106de0b7c7ba83d907e2070a07bcf810ba60dbc24083c481af2d4414a86dd02f21f1c0f840d399ca166c6db80bd0a6237e40fc864113761cb41c18ed108ea36fc6bf8d6d094e140c4a78a6d00ba139c2ee8b5715be03f45a88943112633ec1588f0f01a23a543fe8f6105fa282c49289731d023b9c74486df1d3a21ac092827d1db63bbc42a837701ae0b0c07b8dcb0456343c2c08f8101a60f9206bcb5101ae0a540cb82de878b0f147ba42fd95be2d444a1889316022d642e580d1102a1d1c3aa86bb0d5e0f1c36e86db052a174c10982c3090e0bf438243c78d5e1aec36781fb109220dc5428a7f059a244449387970a6d0ac602e8b57056107960cb842881af2d440cc80d7052907560ea840a83b733ec6db85b903b6006c47981e483ab0754470868b14750e6e1158580824b3a54092438985ee21dc0da426785b61bb2092c9770b7204941cc425b8572146a0f6c25b03d904ae0958398845733942538dcb1b6e138474a822b0f9e1c442cb857f04ce024446e4383878201741c1880716ae0ac21c1c05d01fa2d5a158c3230b96060e15288b5113503f65a9887d150e1fc202ecb5b07822d6402e8b5501fa201c2fb82b1030607cc41d874a83072d540c180fd100e01741588329884a133425e846907122c1c071c83b143e17dc36c85f512661d2c42b884b111a17fc1de86f30f421dec07140fd80ba2d4c5ab83290bee27f445580fc865301745aa8385127a1b645aa8b5700ba0ac40c18b5906c607cc1c288f7099a10942618b07080620ec5a983a9103e189c2ad8a8714ea17bc1db87c9064e21e435e870302121d52158cb55030607c42668385097e2d620c1c18316b50a862f4883f0505060e02e8651030503f65a9881f0db2156c543899901fa1c243aa85ae853736dc28189b9138a04ac388849c8307060c5ac41db9d2a3a042988dbf1baa23847448e9d1afe16e40ed812503a90a0e2df866d0cd507be6db85030f3e1384388890e83c72d4c1d485930762207c36c855b150e22ec35487c913860dec28484db10f20edc20183ff127a1f9c0168b4c830701745ab8b5503de078c3b7818316a6164c14d4183890a0fac1e085d3127a06240c18282853720ec40f85cb0f920ce20f1c1ef00ba2d5c5aa881f0db200b45a68601100e20ec3b785e103c5085e1e1821483df01745ab8b550fce07c41c28601084a085c4c384df09b20f040f1818705620a841ee8313092a11da0f1c5cb16021dbc41d86d9103e2d4c1d4859307360dec0d884db0b8e09b40bb405d80ba2d545a881f106c62d62065c76716a1022e4bb85b9121e23cc47687fc80db35fc6728d6d094e140c6db84e1123202441338cfb0bd6211c4de405d8782078c0368b5516a22d5c5ad8955143e17d45ac85cb160201740cc819705060ca40dd808b054a22340f780ca80bb2d440f8806d16aa2d445ad8b590ba6034414a82b908fa01741c28b5907d60f8c208829a865306643de888700020e0c43681b0853729844c340d39d2a16140698efb1dfa0f1c28041e3878201b45aa880680db01b45ad41dd9ec21822036c3c116a2077445b81dd16a2078c0368b570bea2d4c2ad8a8716a20b0c45589fd01a2183c28d87c70dba207444b829a854b17d4477429b864e17c407e41dd878207645a9806d1156))))) (q (q (q (ReplayFast.packedGroup 6 0x14a2136c1f100d503965ac842505fa2d4c16c883b078202dc3858385103601ac0f98b5705020aec5a980e50ebe19e4349864b051e09b436242bb8f86170415d40e585ce039217ec06b16a207c2173cb5311560c0a16ccb53016e0b6443f8b5685b3233c5ac42b182b219ea14ece891d3a16e43bf8b5684ef21f456f8560816f01ac0f9829d016e07c42fb883b0e9502de5ab80b701fa2d5200ccb5b084a233c1498018816f2d645ad842500d60e1414e883b05622d5c0f98b5307820ea449e840304ee0064149855b103e1d2c2f780b684ef09dc3a542b180d607c214ec06b16a207c214dcb5515be13b2141c01b11e614ca09dc95b02760dea095ccfb169a140c095406d92c20b6a035c28300d601b45a98b570503164c1d4857b06f61a0c4e1406d96b201ac5a9829b00da138c5a9806b120a2d345ad8425089e0a0214dc87f16ad0a0624f8b5480db01b45ac41598b821f0c411406d96b60a0c035875d16a62d5c43f82810cfe0e140368515160e261a036cb5b16a601ac5ab887f05362d4c035828316ae21fc33f815900d90a6e0ec8b4c852b131c26c854080db15d43ae8b01073a28ac2c9868f00da1e441e989bd060908ae2ab822a85032d542d9828083ab061c0ea428396ae01ac5ac8b5306c616720eac6dd106105665ab806b16a605644678b5882b320a44b3406b96b207540358b5b119e10941498018829b05340ac40e5883a0392140cb5512861852135c64f13c9078e39c85ae83ab01ac5ab8b5903aa03f45aa41d596b610945a881871472287416a8382816f2d4c54383b7064e21cc44f406b96ae01ac07e8b5480d701ac1b18b5880d72d5c03580fd16a901ae0358b5316ae0a741c281e280d72d5c05b806b16b502de07e8b5480d70f041358b570c8a01745a88b5303aa1e1c2f58385099a2a1c2ad88470b962d640358425092e15045838a15136a02dc2ba83490d6109ae5ab828104d62d6a140c0fd16a909ae5ab8b4d0c8a2d4402e8685070a24dc5a98a870ab62d6419686dd016e22ac2fa8a7505b20c0a12dc29f04b509161c687ca847b28ac4ad85fa845719bc2b5879a842f06c442586bd0b4108462bb873483df20b42ec41db83e20d8a0eac0d1082a117207dc1f303d21f8207bc391071e1f2a071c391069d034e0cb819907f1022e40f83ce80db1dcc11e405d878201742738e9519ca166c6db80bd0a62190400c8df9137636fc6bf80d316b607646b684a70a06253c4f681f90e5a135c77385db01ee152449f89f71f022d5c5ac8b5103e20d8c0718ed11b9629b427086df03aa01742738ee719ca166c6db80bd0a62190400c8df9137636fc6bf80d316b607646b684a70a06253c5a881f116ae2d641b18ed114da1b7c0718dcb09c203f43f38e9513da07e439684d70bb603dc2a489f71f02023c2aa80fb1d023a2474e808b1db63bbc13d827d00da0e441c787bd065e3d3c224826b19f60e6a036c05d09ce3b9c672859b1b6e02f42988641003237e44dd8dbf1afe034c5ad81d91ada129c281894f16a207c45ab8b5906c63b4453686df1d2a27b40fc872d09ae176c0718dcb09c203dc07d8e811d123a740458edb1dde09ec13e88f3127e3e0421282711e9e01b44ca826a83ab07843fe890f12ee3b6c777827b04fa3d842f38595039209d42558f791e9e244a07dc089011e22ac17b88e481ef3e045ab8b5919ca00646fc80d316b607646b6850300ba03f42738b5103e23c3c40380e31da2372c07b801901a62d6c0ec85031afe33946b684a71b6e2d440f88b5716b2038c6e584e100ba139c74a859b017a14c43208df9137636fc4a789ed03f21cb426b80fd1dce176c4038ed11e1e3e0404780890ada1a2c39e85550efe25dc04583991d3a33ec744866f03aa3a0207bcf611d2a166c6db80bd0a6219044dd8dbf1afe129c4a789ed03f21cb426b8ee70bb629b43bf8e9512ee36dc2cd80bd0a6219046bf84a71b7e03ec07b89ed0b3e09a439684d703de3d3c13f41d585ee14fa0e0c9710369038e5a882ed0c1e0e441c787bc803301745ab80fd19ca166c6db80bd0a6219042cf80e30a0635fc6b684a71b7e03ec07b82690e5a24cc02e8b570dfe0b6c36c881f16b20f04236883b09ce034c74a8b5b1f0210940e08dcb09c23b9c7b0801905b617dc4fb8a1f127e15241e786c9042206d200ccf0f100e3b440ea847500323a041b9822b11f21c442cb89311e9e09fa00cc05d09ce3a546db8ce50b3602f4298864101c6140c6bf8d6d094e36fc07d80f713da167c134872d09ae034c5ab883b07822d6437f86d912662d6c2128ee70bb607047c082db08da3c3c403877f03aa3a0400c8e890bd20a0c0ed421191ea25ba0edce9d1105075636c881f0752282c45d86a90a5a0a34527842083832d640f48a0103a900667b08dcb1dce201c7688cfb1e1e139c74a8db719ca29b436f886b04fa3a2474e81db04223b6c777885506ee18247a788550f523d4c3b48f6503823dd400c829a83b73d8477384e712ee3b6c777885506ee18247a781da842316e43ec87110b2d076e42a87a91ea61da47b281c10b0e006c51441d585b62d640f482410bc6224c3a381b5140a283c2e0891115f62c143d7821681c72d641e0883b01a601746db8ce50a6236fc5ad82451b9637543b38df701c607544708cfb1bc617a429187fd0e96222c3c988c281c7) (q (ReplayFast.packedGroup 6 0x94e475836884872d4c2838242826f156409b425193e6298a124c8470d9d066e3e2819a848b0b0c1248247169a1fdc3c2424396a62d544a587b5006a0dd2018c03109a508ee6b6820314da23844218696833700cc4db819a84730bbc1dc42238a0603c210cc81f0bee17d442586268147212c05181b0842317d41d8850a83371b7c0cd400b8f72002a0bcc1790f7101961c0806481e3299c07888130471082e6e5869683cb294c27f40d79d2a035a0eccaf316ad073e3a4862c800f001c1e041c58eaa1fd40da419b90d609f42f380c90336072207bcf7501ed066e48980cd04e9064625082c5047505e63388285039d04b67bd833281ef3dec25a40e39ef21662066cf790665032e74587cc81933e042ca40b189f21b5204dc213038a0842045c27716ad01ae3198b5480bb07945ad4019937607e4396400796ae001c0358b5b16b2026c212849701160064580805d0bf20cb43e580c9037617342ff82a4813701ac00c800700ba022c5a8876f16461b6441d883080bb1054433400796ae00640358b5b100e026c02e85a7143e022c58089550bea19444b288290eba27445ac842515c2172c0c186570c220a941fe8717116a2c5c58e8565000222341798755077a07c406580cd06aa0e340cd87bd08de126c058858f091223043c68a3d14aa20dc00386230ded03365ad82950002201c21284cd130e17fc26f85cd019211bc2da849104460a7c1fd83ae8193065c3de80c909e1026e00c806b16b6201c0458b5908461b740c88b5116462142045c01900d62d6c4038b59084a022c0668b51146a038c414896501ee066419688db077e19e41ad855d0aaa20042bb81f116a227d42fa846905222c1c10985a706d21af435d809a81ef006404580cd16a2038c5ac8b5b025a03da04dc80b116a026a096cb51084a07c430b897f0882065c105814481ef2d6400c8b5b019a2d44212846f032e25fa071cb5916b61094035805d0cee17e424b824481bf22d415d40cd803201ac403881f0bee20ec36c8b59079e0d8a045cb5916b6126400c806b100e109423786c70322064c36e8b51114220ec2fb808a8137287c3658963036a22343ac8158803724fc3d2401996ae2d6c0358ce50b36037c2988745003207642818d7f1ada129c27c86d50b3e37e44dd826916a22d642128ed116aa139c00d801916b6076406f8b5516b201ac4fb893f0306026c02e882915e60c1415a85a708261a6452682aa80373c3c00d8e9500ba1cb4071882915e6259c35584751d0203344a187a70432224c3aa81b50aaa05e434f8674819b3e047a7828281372d6c5a881f106760344212849706da03dc23e8445019a137c1f3825b111d00665ab801901be2d645aa806b0ece034437f881f12660c8c16d801b00ba16cc57986b313ae224c43d83931235006e5ad80d3065900665ab80df10762d645ad842516aa1b6400c89430f4e2b7c449881f126606d40bc812d1195006606f8b5b0db237dc41d8b55103e24cc00c85b30eae2bcc4e786b30bc217cc11b801b16aa0e4c60d828d12e61af41cb821510f61d5200dc893036a1d542b682d1016d006606f85031266207c5ac8b5b084a1b645aa84e71dce33942cd85310e8a35fc7c08ed11ec236dc02e80191b7e19040fc832d082a0db433e8d6d02f226ec7a784a70646299478785d108ea176c215801b01be24cc1918f0f103e01ac36c8b5509ce3b9c41d8f811da23d841c989410f4a17b449e8347051e0fd4740884b136e153c13f85e50f3d006e04d8a0b1d0226dc744827f0e861e7c2998edb0542006a04dc3231e1e2d5418181c11d02026c46b855b11f60e22096c49b1011037e5aa8b5b16b2108c0c88b510302064c36e84990d8e109406f82df0a5e2d5c49e848707ea04b44a18adf065104b67738b5509ce3b445ad8b5900d6108c0c88b51030200bc74a8df719ca166c6b682430e8a167c06f8425093214bc0c986c705be0d1c7408251127a0cdc75485d508ea176c23e82d709020f9c1378f0f1f02111427184d91b96296c09689bb053a23846ea8dbf04a636dc67d875705b10ca640f81790dce1d1a06fcb5516b62d64211818103222d4440f86dd093210944fb85f7127e15240ba8b5701be1fec0e04327920e1caa191cb5513ee152449f81c183822d52182cb5515e6252436943039dce2d542738ed119ca090c2cd87451b6e07e432089bb0f8a11d42ed842b16ae3d8474489b704fe1d0c7b88f730a063b6c53c84b116ae339439381e108b2148c24942839dce26dc2ee8f61053a0a0c13f4267934a286450283d4844b15b448640e396a207f416184e301a2038c28d82250a81078e5aa86ff103e1b640f1826685fb164c22142e796b6121432485d285b317a441f874a85770b3c0d842198eba1f0410c40b7905202da155cb550b66083c4be82868307172c1918182825722cc44d40e58e6223040da40b78e7a15544fc401b803604ac41a406b816e01ac0f440b796a602dc072859d16ad09b65a98547058103965ad8b53016e039443f8b5681cb2d4c05b80e505fa2d64212806b10120f041c283ab0806305c454883b0e16206c0f98b5705020aec13682ab0dba273c3e486bd086e15b454382d885572d4c17e80b70e160f0441d80e516b201ac2128b57050207cc1c282bb0756100c60b867905b202442ab82aa85b32d4c0da88790ab6) (ReplayFast.packedGroup 6 0x654033814316ad019e1c78391070a2d6c5a983f3008a121412a89a10316056c239834d043a197c03383010ea6119c03884a48287034c1c28b5515e60e4c5ad8b5300162d4402686d910321acc41d893301ca273c30389df11ae06d43aa829f0d6d042e36c8d6d1afe264467d81430dfe0a8408540c79d2a3a045a9872914da019636f886b1ec201944898f71018d0656005858a818f0774063419184f63b9c777413790aa04da0c5c1c316b5061612b8eef0267179c13d813282e3222434d40659ec22d6436f886b1226182406481c904ea03340968f730e4e1c74231806482b72d6c2198320826f09f41bb8453018d04ce48980c78192031a069c00b16a220ec3ab8b5301a60fcc1ec86070ec9034e005858a818f033405fc275039102de372886281672d5416d863b031502c65a68605039502a62a480c707e6245c1ed8393145a235a03eca2d143e1d4a005c00b16b602dc5ac86cd065a233c24386dd1052083a005cb5b016e2d6424b805d001601f40058b5b016e2d6424b805d065a14d42c8835d0486034a03ec6cd065a233c212853505be16441ae84870dba034c0548b5516a624fc4f9827704a210145f482a90561002e5ac80b7065a3d3c5ab87d31afe33e4338800b02f22d342e488471dce2d6c05b8b59092e01747b084eb018e1b740c381991ada140c3598991016201f4366842505be121c0548dcb0d4a24e413480bf15e6139c0598ed102660b7c5a685c907e60b84315893f02b60b6c1108b07088904ce5a98e7f026e09440ca8f0f07ae06d43cf8a2d02e6066c44e87bf04e102fe5ad8b59016e125c02e819900fa0b7c212867716a902ce05b8b5b092e01740cc82df084a19da054c1fd079501f65ab8b5b030e1acc0cc86dd169a172442380b716b2125c02e80c70b9e1b3424380bf015206445ad8b57018e02dc2e78ae1054e02cc3e986dd16b6061c5ab86b3017e02dc5ac86cd090e031c5a689c10412061403e40b3816605c40d68b52816707f45ac8b5b084a2c0406380b70b9e066436e849700ba146c12280b30265064615a82bb05c209dc5a9413385c22d4a05fcb5b016e2d643668487169a17240638b551382082415a8191052902de05f8b5716b202dc3b3859d16a502fe5ac8b5b16ae0e142128677016e2d643b38b53050202fa081c2f116a503963598819046d02fe5ad80b7018e083452340b796b62d6421280b7017e040c5aa80e501fa2d5a072c8190fa61b645ad80c7122e1d4c1c98391071e28b45ab87bd11ae1acc57983bf0cf208dc42280e4820702fc06383850d8102fe05f8b53020602da05fc7d3016e24cc40c86d910762d6c5ac8425017e04cc05b883b0eae2c8c32a860d04b62d5a099c1db16b102fe5aa848f0a9202fc099893f0a9224cc36c82b716b6287c41d8757084a065c14583cb05be09c437a829d0eaa15b45ab82d104b104ce1df8b570e621acc5798237036902de5ad82c516aa04cc05b86dd0dad04ce099891707220e3c3de86d6826703f45ab40b7858a1f4c5ad813316a62d6421280c7051e2d6c0cc819705be02dc5ac84250492133c0f884bc851f0a3c5238b5505220a745068250849304cc5ad8b59084a1f4c50f82c516aa2d4c4f988ab0d2a031c12881f1052104ce16280b716b204cc36e86d682671b5c5ad842505460fcc06387d30332065c16f83e302661064208842503e20be423582b30af904ce5ad8b550a9224fc50f8425169a1a1c42385c9049227544f4813315e62d5a099c133058606d43aa82d70d26035435a42d7969a15d43218755036a1a4c06a86fc831f063c29742c5816e076c5ac42918da20a443674133969a15d408389d5026502de36b8b5b0332031c0cb80b705c22d4c43f8b56816f02dc5aa86dd16b21f4c06382b70d9e084c17c42b796b61e9c2a48755143e2c04212829d0e622d5c5498a910d26172c359812b0d6e1bf441588250a960b340d885c710c102de06388b90fa61b7406380b70d9e084c17c40b78fa62d6c5ac842516ae172c11882b7036a1cc434980b6856f2c043ae860102b10a3e398892f04ed082606383ef0d0a1e3c4e041ad8332065c16f80c70fd61e3c170417190321b645aa887d109a061c26d89a70a85040e5ab8819035902ce5ad8497018e25b45aa8ae50b9e08240fe877705be138c2a0840d123a0adc13b8103158e1b441478a510aa6084c05988bf02e206742d587b503610b0e5a68575144a04cc32142a396b611f4248852e852b2d6c063820916a621fc5ab419183222d6c06381fd070a1b341518295081e1e0215ac75d160205645a688471446056c1d1415d96b21c843ce815d061908c65808a1f12aa222c1188859116908c644587ec831f126c39841858b461acc2e5870509ba180c2b781de81531acc572887b0dc205cc28e8ab9031d01f63598ae50462211c2e581850e0a1d5403e856f01521bbc15a42bb8eba1a7450d4185929606140b98ab90a3d0ad62b181b4855735b44e3429f81560b4214eca1f125109461288b548523084c52840bf83320efc05f406d908e204403640df84ea04b47b0871c817f06e405f857706d21af406f428f8d5a1baa141c7410e6509fe484832682833b444db87291da22d5436f85ad0e9e050213bc5590e7a1ad409b424384862d5a078c99101e1096e40c876312aa2c04329860b0cad041e5a68a25020d))) (q (ReplayFast.packedGroup 6 0x26b40bf412985b615140da4063899e133429581290ea10186031861a80772d4c1f981af0076018209ac1f303e2189a013c007002200540de8315004a2d444048b211636009c09a849716b104d61c78011002a0c543b884850c96202424d8001088a2c1c200893f026a0c6c05bc93f143e20ec05b884b0e261a342b681550e5e073c48841559076171c1c3872a826b2c1c4d585c11221009e0de8011002a0c540128b511012126c00b800116a6009c5aa89f3127e04d40088015062a202424b8b58826b287c45582df088a2c1c5ab887d0a722d6421384e30d9620ec36480990d7602dc42584a30fb60552013c011002a06f418a8809002e185c4508b5703e62ee40e980010022005418a802516a220245a98b0703b6126c5a88b211636121c53e861f0c9620ec46c84f703a621bc50f85c110461bd43e88131004e057c09a89cb0e49076e1c5849b002e20ec5ac8427087e149c17981db10762d4c4558a1f16422c6c2e086f51046272c29d41db90de1c4c3ed814683a7125c5ac41bd96462d4401241718db206d43aa856d02e208520d5cb4d0b9212b442584a2832f0214440418f911a230a0c1c943053505865a685c902c20d841c34161969a17241b08310828b1aec3dd81570e69045618485d281b72d5440f86af0e721fec38187610c7a18d40ce40258782009400340d1899e0ca2012cb5b004a2d5c06d80fc804b036c5a98b57150e00940688b55033622e4179843881b705840e9802501a22d5c5ac8425113207c413888bd01b604540498b55053a051424387670ada022404b823f0e62191c549897d1242099c41381ee822b00945ac889903e2063c01281d301a222f406d83f307c62d5c5ac84110832226415981f1054e11f40cb811510be060c1a0819a832f12140f8802501a20fcc1f18b5716b210941388411113212ec0ed82f516aa0ae414e86ff05f1063e0c784dd0ca20bb20c7c1f1004a03440e98b59084a09c444c88bd01b619d40c780d1004a0fcc1f18b5703a62d64212867503e209c444c89590fd622f406d8a2d0b9614bc118849b0e6206d42e086f50bfe1dd4152418f83b62d540c7829c82c31b7436c86d6828b19d40c74115823e14f4530854082270b040488b530f1606d43af86931275036e36789330dba1b5a012c38f072200943de8b5a8167205c26d40a98b9a170408a8112814f20ec3678b010d91017600186cf144d00960128391001e2d6421781f10152051418e82a701a206ac16580a70cf20b2436b86d907e6084c1c28b5507260174151849b0d9e1cc403e86c913b2089c29e881f0df2217a054c0d103560b2436b80a70db2084c35f821500fa0e44012800f16b210bc06881ab0dae029c36c83f3037a0b2c15c838516aa0e4c0f8873d0e720b6c0bf822101521b2444681610eaa2c044ec857308d6132c0d8884b09722d6c3f78331092a0c940cb40a7872200940078b59085e19e41c28b5516a602cc50580a6816721f45ab40a781a206ac1648391004a003c5ac842f0442083c5a982130dae0e141c981f1076e08140f881bd03560b2428882131152029c5ad83bf0db202cc2b680da840b1b6406e8391001e10bc1c28b5507261b3c1028a0d0e19088624d82c6841f0cb45ac4105960a214a059c1b11096171c38a8b5505b6171c48889d9099e02cc09c402596b203440d582c916b610941df802505be084c36b838516aa0e4c36c88cb0d9e088420480a916ae04141074221870a2d5406881ab04260b2436b86d9065a1b3c5ad8425077e232c16d8391071e1f2c15c839303e22d4c1028b0113b20cec26784cb16ae125427787510661083e49281c0840b2d4c16d86c9122228b460a85c10a0a09b2012c2df16ae2d645ad80d103560b2410986d7070a2d541c88393071e07c419684250f960efc2488221004a0acc26583f716a6276445586d911961b3c112402581a200940dc851103560b2c15c82c904261b5c1c28b55072607c45308b6709920de44ec8adf0ede1e9c10285c7146218443f4880311b2083c2bc83db145a1cc43464205801613240f882a712221edc119827910ba0c7c046804b040908964c283da84430fa419889e713d2215c331420f934e0b6c4c5898f07760892106c6410031065e0cb800f00260e7a105c24d08990136026800681e303bc6bf850301e1082605e86410a062912100c40307de08045aa40b9964602e2100cb5716a621f435341fd8952167c2758db7017907765a88b19104220ca0e3c991045633ea0e1c20b11c106b62ac833483372d541f7861a809b002c0268b50817f244c05f4185936606120ccc3c116ae019c2ce815b017622e206fcf4f1d2a29b436f886b0e5226cc77788550d22077406480df039106560c5889882b7002c2c541438b262d5a09bc40d04ed04ce1b8892d126103de12b813281cb35fc15540bf81c61c7405f40d390fa24fc4558a1f040222c41b282e3134a18b45488a7d038e28f436240bf81ee02fa028cb5b16a62014028865c80cf019c072800b01a6162c09b40e580162d4441d875716a62d6c03380d30db2206419c860713be0e4c1c28b5516b2125c212817516ae050c57980e482872d5c3598af3041e1adc16d81b502e605fa09bcb5316b6056c242804507e60e441c7865f069a11cc1ab875280e326dc39486df136621ac777813680cf034c0058b51009a) (q (ReplayFast.packedGroup 6 0x2d5414b80130376021c1c8809f169a2d5c3da82fc80270e8416a400d800e003400980c105c1013e2718425089e126427184250fe6014c02780f9043d023e012802d1699015602a8b4c80ff126c23740778b6206dc35f828280df2d542af8672802b2d6404c8b53052e109424c8a1f16ae04345198115002a2d5c02382970db20284047401581ba2d5c2128445160e011c14b86d9004a01ac49f829d016202ec03f80dd084a11145838297127e02c404c8b5307e602ec1f1841101e63b442a48b57008e009400a801705d6284403b804d052e139c77380dd084a1114583829d11e603cc7688047005e3a5404c8e81004a36dc2a48b5305d6284400b8015127e02c41f980bb07c610440be85d5006601645ab84df09b21b64159806b176a3d3c07a85270c3e0a8c1a082f50faa0ab446380eb103e21442aa846d00de02ac4f380a480ef08fc7a78b531d0205f40268425088a2c1c14e88f3005e3a542ea84e71dce00cc6db893f0162016407a852709be136421282b30c3e0a8c1a082f50faa0ab403b407f8c5206ec03f85cd103e17fc0f386b713ce1aa4083411596aa157c1b1410d8c4a01644bd41078ace06c207ac4e71dce138c583829d11e63a546fb8d6d040602f46e58a3f137623e449886df127e22447b0843d0a3e3dc467d80ef0d2e238439489b31dde03da079c297127e0374212844509c62c1c04c8b5307e601ac266809306c607cc0fb81f5020a016452f81070471026614b80dd11562d6424c80f3084a11145838a1f008e1b64206809916b2109424c840d052e037407983ef099a024c1b181f703ea03d416a861f0326041c1dc82f306861fc207ac0dd03362d641f782f3084a1264206836303ee03d421c409996aa27cc2a48b5710fa0264094891f11c90266357881f13b5023e04c808f0389041e1d389ad0a4e22441aa4105969a284c0e540f583361d6c1a183a108f503ce012806b13c6255c4a98637103e079a06ec5b716b102de3d087a30bfd02d65aa89a70869027626683850ef9002641d86d912661b24004873115220b32037c2bf084a01bc00a82eb110a081c0e8406f8b8628c425e4055823a0152035c0250bee2d4202dcb551da2139c3d54047800e009c5a8818706b207c2013c09d004e2d3441f860500d60094023810700b610945ac405b8b8a016c2ba8a25107e181403785750dc6193c45a82ce80df18e443489e7116a04f4127405b89362022023c8cf16b1009e03585cd000e02ec079802502b60abc05a86d901e6009c00383cd037a0e3c1e880b7008e133c03585cd013a17245ac842500de15dc06e81b900b608844c1815481bb03cc02384cf004e0e3c5ac842505be170c2d884c10882202205acb5507de0e141168781099a024c27885c7007222140d781f302be000427e4039831200e407a877880df109405d81ef00e604342e1811f024213041bc849500de0c4c23d4027804e10945ac4027800e03cc03585cd017601fc5ab8047099e08fc4ae82a9080a009c00381f5016e02ec00085c3074a1de42bb82211305009e01385c70c9d009e04e883b000e02dc5ab8761004a037404e883b000e07d405b802501761af40848027013a20ec084804716ae2bb44f580b4804f093c4ee89e7004e057c40483a50ef2126c2bb886481bb1fbc12789d313ce009c0af88090cf220140dc849b01ba028c20b40b7808e2d5c5768007099e03cc01280bb00d6173404e86dd031223a403f8649062a0004013895d0552101441d88a30fde1af408480b596b22024467849b020a02da023cb57000e02ec03585cd028e009c02388e900fe1922023cb5901e6051c21288090922001c03585cd016a274c01381570ec2025415780bb022a174c2418047023e04845308445070a18d42c64047808e03ac31a84f482af02ec5a98b59031601fc1734147800e0abc05d80b5028e17dc22b414796a60fcc0a3811f02422d6400380f3056610940c582a3041d05463f588e90f11051e0038b5304aa011403b40f380d600940798b2316ae1dbc2eb85c7140d03ce591800700d62d54012838503360bcc3b785c70b1203cc3088b5681e71dbc59185890e2e021427e40b592aa02d40f9893f16aa0d8c5ac40b580d603cc01289530c9e20ec4f24077843603aa035c09d000e01dc36e8189174e23a40a3815113c6274c4ee8b1b1642009c0af86490a26060405a8b59084a12fc1b188cf08f2133c5aa806b0bfe02da0a8c077004a074c36e883b103e11520a4c83b0d76052418b815702a21ccc349851c83a7051c03b88e9031218340c081d30bfe212a0e9c14700ee23a40e987b10d7a17fc3f74181960e10c40c0414780ee20ec591876f03a901de5ab807716b212142e94077840a001c28980bb107600945a98077070a13342c88781145a2d6421288f704421df42ff814710de1bd44ab826a80ef2d4c5aa89f3000e1d84102883b16b222ac21280770cf20454457863516b2287c5aa89f3127e14ac1328aed0bc60b6c25186bb160a2342107ca6108890816003820503e61dac3b68b59084a0d8c5aa893f041e10942428470841f2d4c4f981150c6a14ac26789d90bfe270a102c0250ede2c8c41d85f70a9907be0c480c50ef1076e40f821083a707a41768b58839f29044d741bd890619820c0c87104e1057e01385c2813b06045ac82d4811b09840468b4d013a) (ReplayFast.packedGroup 6 0x243c787806309c1021e6b68df716a203c41508cfa80fb3aac47982db0d921b0c0bf87af11aa094a034cb5513ee1bfc0f0405b84ae2d542738ed11d2a035c0c88eef122603dc3048f711ee603240e48275025a118c38e83810afe016a031cb5502161a4c4fb832880732d640128b5107e600e40138195010d00e6034802516a21b6401c806316b2014c3398b55011625144a089470482226403e84ba811701a401c8b570ce600945a884cf03c5021e0128b51004e1a1c303818b07b101f6583816080c7133c0128b5100d619cc5aa8b57127e27cc22b8063016a2c6c59080b301a501a62128b58807300945a884c1097a2c1c1c9838f070a0e445aa80530072126c110847307422d5c49986ff0d9100e60128b510db200e45ac40618c0e1a1a029ca2b018601f201cc38516aa0e4c583802516a216dc39889330d9100264d980088053181c06c8b5080272d342de80290f6d00060008b5a80133b9c27389b08003004c01c8061010e00e45a680610002014c0348b55001a06ec4a1823d1456022a000c009011a001c0c68039169a01840348b551456004c41e819312861dbc580809500d22d54030800900722d34318808d074200045158943002620f458087b5035502565a982e10c0e023e5a688a6811b00245ac8499084a0b1a029c00900a62d62034c069000d021e3b78b0112aa00f2034c06900722d340098061107a1dbc58080250b9228ac427880d0ae22b0409d824e80d300e45a680610c0e181445c4061804a2d42028c061076500e60038051017622e45ac8b55004a001c0348b530eee050c043894301762d440048039001223c416a40398526022c144803881172d4c5ab887d15be2c0454387b50f2206c408185530d921abc0a683ec80d3001c028800900d22d62043cb55004a11b45a840698176016436382e080a71094149404f96a62a1c02740518012009400380b916a21dbc035883b0a9900f65a68605020900260048b56802f28b450f84d48013001c0048b55002e00945a8803d002e00945a8883b000e00245aa876f070a172c44c8b5302861f243a5403d8d0e181c4e04017804a2d4436c8b2300d600f2004c009004a2d42004c0250ede002431388171076153455f8b1f164624cc4a185cb16021a1c00b8b5310fa2a1c22f852d0b8e145c48882db12d6013e2ac83b6802f001c05d87a712661dbc5ac802503ba109436c883b12862c0403e8899014e235c25988cb02e22a4444886f080132d640128425000e1b6441d876f1286181c00484f7002e172c2c987c8802f2d4c1f9800d13be0f6405380510dfd00263d385cb12862c043b787e5039e1fbc5ac80250db22b7c56a8017169a205c303893303ba1094003883b1172013c49e83db096628b446b80090ffe05c2027c5cb07e6100c5a9874d0226039c3c8401380262d62007c00f00220d4a01ecb510ede20ec127402d82b6001a009c4e3084a004c2278b54802700940168012802f290c5a88017148217f2009c02516a2004c5ab86d915be250c003803d169a164452588fd16a6100c05a861316a600945a8881f119e136a01ec02516a21b640358b511646013a014c13101d1004e0128007002602ec0168b4c802f2afc56384d08027004c5a680250059004e00b8007002610441f483da8027001c00986210c022d545ab8adf0052098c12e82d31286001c01e802900260b4c3008007084a039c01c82b30546231201ec74d033a2d4c17983f3056607b201ccb5716aa250c5a987b5150e060c3098791019d00a63008b5516ae2b7c0098943000e00a430c812e805318045aa802516a2004c01481430f6a1f22014c60116aa26ac4d38755000e06645ab8013004a2d4436c894303d2005c5a98899095e075c40f86190c3a18843338700802718040128b5100a600e4009800716aa066400b8abf0db20b4c4a181e9084a00f4159800d11320a8c03e897911a612bc46288c9022e01a401481fb0e7a029a01ec60116aa014c5558abf16ae2b0c5a9845f0f6a21f4543852d02d61a041d6803d0026001c00b860116aa06640128b5100722ad436c894303d2138c21284030a0a24f451684af0d1a075c04880030e7a15b40b384db0fbe0854444817a807b060c0d683b68053138c21284870cf200f40d7803b00520d2c10e8301060e0bfc0a9821f01da053a034cb57150e0caa01cc007033218045aa8017000e06545a98b5710fa2b7c157814b05a6250c0f484e3084a01a42088039098a28dc265880907b2124424a837d080e231415e82dd012a08d40d081a708e101a64a181e909aa12bc474847107b6141423f848307d202541174039855e2d544a182df079200e404b861480a700945a886d9009f2d4441d87d6802f00943008b5516a22d5c09581da8027004c50f8007052e2c8c03589550c7e109427187f311221dbc3ca854c8027001c00988d3002e226404740178026005c00388d309aa28b40088b57084a07a4271844b0996013c1748891146e18045aa84e9061612645198809084a138c00382970c022d544a1861f0db22d4c5ab81e90f6601a4245848d0632021c55c89970b9a014c232825f0b9205945a64087800e0a5c5aa836716ae21f44a1808b0d0229c453b8053067a265c4d28afd119a03fa029cb5502021f742e4808c8027004c00686288027004c0c682d48027001c32f8b530c02)))) (q (q (ReplayFast.packedGroup 6 0x2d5c00980fd16a9002601286d916a100060008b56800b00a45c780e6800300640128b51000e00e400089a3014e1a1a000c039002e00945a886d9000a004401f8025002e00e40088b59084a3d840038019001a004c7688b55004200744dc8f0f11320e3c00488051dce022c6bf8db704523a54010801d1372008c0e68df701d208343208033137600046db8d6d1afe001400e8df70446021c5248755038d00061b886df10d609f42f38f4f1226033400040098032001c05d8753083222641c789791dce004404581e91b96005c6bf8db704520acc0fa8e95001a3c3c00e8023039a0e5400280251bee3a044d0803b02fa35b423e85d504063d3c1378033131a00ac21586970bce238409280eb001100fe0128b5103d220ec0f98b4d0b9215d40a2835e80131ca443580088073004c07e8b54806326ac0bf402b9b9635fc52d8a3f0e32291200bcb59084a126400b82fb00ae12da00bcb5716b216dc5ac8499084a001c0288019004a2d440228b070056005c5198005107a063c01888c31122063c41e85c9004200741f983f516a621f4318804f10960c4425180b3051a1184354813f076900c61ec893d005202bc01c885a80572d3402c80fc8033001c00a8019004a2d4441f8b59084a1b6402d803109c6018c2238b570d7e1394367832280332d64212805b000e00c40f484e30112006422383d10496091c163802b021d00c601f8be3006100fe0128b5110762d6421286d900b6001c028893f00d6001403b8b07160a027457d8045088e0e441c786bf0e561cd43aa89ef135600fc0128b5100f6020404280d1024e09945ab403f80f206e40d7803f00fd01e603c8083014501e65f7800700a224fc0d8888d06fd01de5a8883b0db2001403b876b0d7a04244a8407796a21b6441d86ef127e01dc03c80830b8e19944f38b2113ba02dc4ce407796a21b6441d86ef00ee1b6414e88b50a9624aa03bc1b116a21b6449f8a1f053a22d4446873102fe2a4c05b405b8936001c00a8031804a2d4436c800700a224fc398893305b60d5444680d680272d6c007c00f0026003c0128b51000e03b45a988ab0126133400a86d9070a0fbc0638b5911ee109403b809d03e624cc41d83df13ca156c37a886f05ee1a4c2794013969a15d403581de801f0e1400383ef127a2d341c28007001e0fbc0128b51099a024c02d8b0716b223dc03b81f3107a0f7c2e48a1309aa22e401480af002606d44a6888b006103b65ac84cd070a009403b81f310761b64076881f09ed03b60038807117200a434340eb9dce1b7a074cd6d0406140c52240e7813207aa071cb4d0b920d8441d80cf113a0a340b781aa81bf0a644c840d19076085a028cb55012613341c283ef00a1027e37f81c081132d640448b5909c6058c223402796ae2d6c5aa89f7127e181436c881f026a05d440480d1004d00c601883b280b3001c02c88991346027c008408b8332001a000c00101150236000808c81bb27cc52b40d987e6080206bc21916a1028e3f780a281a7044403340cf80f6065a064c02913bd00460088006818f164400340c584ee019a061c84d00cd002e0058764818316ec03340bf80161c1a05ec90112061caa05bc54916a220ec36c89a5135226ac16d87e30e62159c54888cd09ee02dc42540b9822623ec36440b38416114204cc007017600a4343400980120262000c001039102ae00380bb0d0d027e0fa82de80db17241c9809f005e1b6438f8177113a26743aa890100d9029e1f9806b11fa17a45a640a5814a0fcc03588fd0bd22d32052c02510761d2a050ca2d13ba0f6a04fcb550709002e005800680cf019c0034001800209d2008c0010021005600080148133000405f40658002019204ac00101ed01c60008070811b0004064408b8002038a044c001079501f600081fe80ef000425f406f80020d8a031c001101d018600088e680b7000430b404580021112013c0010981006600082ec80230fcc0128b510032009c242804516b2109441c86d91076016c0128b51084a009c00680111009016e02d82af11d20b7c110807680b7226403083d8807315c44258013142606d200cc03900ce36dc6b68203017a0fcc0128df716a2016c5ab8f4f00c60054787800d11320f641f08b4d19f2181c0628a2d01de0c540378641003219cc25d89bb1da22c1c77384e7006610ac2e480af16b2031c4a687fd05da070a031c03900ce36dc6b68203017a263432080251bee00645a8805b1e9e2d5c7408e951dce014c5ac842506c60bb425d8b551da22c1c273893300663d84031888d111601f404486c9053a251444c816080fb00945a889330dfe06d2031c02516a224cc5aa84e71da2014c7738df71ada080c05e898d0c8226ec44e88c30b822d3467d8597113203c449f80690e5205040c2405b870a2d5427380531dce3b441c9803900ce36dc6b68203017a3a0474a80251bee2d445ab8f4f16b23d8421286d90b6e35fc4c685030c8200644dd80331266235c02d802516a22d642db883b070a2d54029839311ae24cc36c842509c601f4031808902e21f8c44887af0f5a2272031cf4f1dce0e147688b5509ce35b410180bd131a19040128df7003200cc74a89bb11f224c436f825716a20e4c46b893316ae06d404380df06463c3a02dcdcb0d2e1bfc3fe86c9047623844ec86df0e52016c267825700ca) (q (ReplayFast.packedGroup 5 0x26ec134803d004a00545a8893316ae001c0048019092e00345a680bb082a006c01280151afe001467d867101ba00742128b51023210340158df71ada36dc0788035000600bc2738ed11dce05e452d89bb1b960a140fe82690ba200cc7b08023003e046c37f887d0b2e00945a88497084a2d3420a80070176037400d81191da2139c16d81b50f3e04e45738aed11ae00945a88b4d082a001c05d8ee7107623fc4cd85cd0f4202a4039805f013621041728f0f149600ea011c0250002002400a8019000a125c0068007169a02ec20a80dd003a10945a8811900361034015803510fa00bc0f9883b0366008c5a889a7013d008e1328139012e133c024882f09b6024405c89a3006e00e43bd8022807b2d4c740806702a2268c3e28db71ada017401980e501e209cc48789b703ca1b7c7778007134605447b0802516a22d5c7a78069012900ee73f80708007000c02a82db036a17340bb88ff133500e61f980c90142115201ac01b13561704488402f803200240068b4d082a001c05d801b005e26ac2e08910805f0094006801d16a2002424b842502322d34206802f0ab21cf440f86fa805f002424b84250032105400380bb01ba006c0128b510232005441d80b9000e00945a889a3103e13da015c757018a05644c940238ab6238a00ec009092e1094404400d801200945a8800d0039008624b842508190076515806c801b00945a880cf0b92002424b84250232006400a883b000e260444e800d004a2d4406785c90012125c2128119000a006400a80070eda10145ab801d0d4627c43f5893f08062d4c01a887d081a0524386401d803217240048007130222740128b51019e125c2128119002a20ec071836102c20a340b4816d133a052416d80ad016215a4287860705a203641ec400d801a00945a88a130032172400480071302227424b8425023220ec35189f10fd624fc27b841b08062d4c38f899d0946205c0d1817513ce2c843c1841e801b0d8414681ab094600f4047816902da15a428780e101aa181c16887f90a41001600c8009004a2d4441d8007070a031c5a685c913020d840028569001a033c14684a303e601bc5ac4019801e2d5200ac009004a2d440038015001200940178b50802b2d541c280c7169a17244c080050e46003407d806f16b10036438809c800b00945a8883b000e0dac00288b88013001c0048015078201640098b5501fa2d5a004c00700322d6400683f30012011c0c583d88013003400881f3000e014c1f980090032004c5aa802516a220ec499881f0e9613dc31083d90726235c04f8b56803300a44fd40179b6e35b45a8883b1bee088c06f874a801b) (ReplayFast.packedGroup 4 0x29cc390807507861afc0cf81a9034a1cac4cf8659017d0026001842d00f9001600181e916ae003c5aa8005065a2d62002c01101f9000e0018b59084a2c1c0228393001200945a884970232006400a883b000a1e8c13f80bd003a00c43f140058032009400a80010012000c5ac8425160e01141c98b51092e046441d80051bc628443cc801c800b00945a8883b000a3c3c035874a800b00642738ee71b96002400a800500062c1c5ac8425092e00346db80251bee35fc4678d6d040608244dd898d002e006c36f8ed1045207e42e88033008a0e4c5a88f61000e2d5c435827d003e00640048b5916ae1b34243887d0fe200940048b51000e029200fcb531d023d3c48980650c12294c046890f019a039467c80691345007613f88d68037233c76880251bee2d440038133136e032c73f890f01ca33ec67c8027134500360048b59084a00945a884970232001400c800700ce00b4385800d09aa0e4c04c802101ba233c06281d901a500360018b59084a2c1c0068393008900360128015001228b45a8870b00062d64212849702322c1c00c883b0d9a233c24380c505b605fc44887850d7e02f2001cb590012125c0128b51084a04640028ed10032139c00a8d7f1dce20ec6e580011bee001c0068b4d19f602ec20a82850ce205e400d81fd14b6))) (q (q (ReplayFast.packedGroup 3 0x5fa006c8951215002e5aa82db09de2d4409c8287016a0bcc43a887d012e06d40208b53037e1694387812302ce05740d98043009620ec4488235133e20bc01c80c90176197c22d87368013000c5ac8061005a00945a880070012031c45c8757169a00a441f800a80130024267806716b2125c21280050dba00340698137119e2d62004c4cf00ce2d640018425000a00945a880c111d2062403e8009061e0bcc3ce865b150e2d5a006cb59119e01340128b51000e00b45aa83f511fa2d3441f8067181e282450184cf01862d6424b800309c6109400286dd0182103406282db036a2d5c35982590a3a0d140b9873b0e7e) (ReplayFast.packedGroup 2 0x109400184e316ae125c0028a3300c2133c22786dd004a2d4406d80068003000c5ac84e3084a113c03084cf16aa0b6c2a18007004a000400180050dba2d6421284e3001207a42278b5700c2133c022838f00162d5416d84ef05e6303c43d8041036a06fc0d980431122003401480aa801b00345a688fd1392)) (q (ReplayFast.packedGroup 1 0x445a9801316aa2d5c543887d0fe100060018b59084a138c0008393008900060018007000200145ac84e3084a0114474802516a21bfc5ab400796b2) (ReplayFast.packedGroup 0 0x2d6c000800303d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x440008080000080a0002000000004080010084004000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x440008080000080a0002000000004080010084004000020000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x440008080000080a0002000000004080010084004000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 74, 86, 91, 100, 115, 122, 157, 173, 175, 183, 207, 215, 230, 234] 0x440008080000080a0002000000004080010084004000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j9.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j12.mp hpred)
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
