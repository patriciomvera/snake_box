import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14b8e6)) (leaf 0x1e62ec59893)) (.fork (leaf 0xe61ac33863) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f636c6985b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x15787e)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xf21a432849) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422744a81d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021fc3b85f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1706d929e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xde1a433827) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023846e8d1)) (.fork (leaf 0x1722644a889) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x19e32c6384f)) (.fork (leaf 0x108177) (leaf 0xce595242))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1da1b42682d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee35c63897)) (.fork (leaf 0x13a2344580d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 50 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 54 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x165ec4586)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1ca1b434865) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16e27c4c897) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1d432855) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21b43584d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ba35462855)) (.fork (leaf 0x15224444809) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1de2bc5388f) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1538f6)) (leaf 0x1f22e45a839)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d639c718a3)) (.fork (leaf 0x17627c4d88b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c234467851)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1de1bc3382f) (leaf 0xb6565234))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1822844e891) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23646b899)) (.fork (leaf 0x16224447889) (leaf 0x12b826))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2023e460881)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 51 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14c868)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xd219431845) (leaf 0x12222408809))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2744c895) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d232463889)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1e23bc758af)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2b9)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e636c69893)) (.fork (leaf 0x20220430841) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1de2c45788f) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x176ee65ca)) (leaf 0x1722dc4c839)) (.fork (leaf 0xee1bc33827) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d62ec568ab) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1de1bc35867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1822844f89d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12a824))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10ea1b)) (.fork (leaf 0x1622bc48831) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(start h 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x14e86c)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c658c7)) (.fork (leaf 0xfe1dc39837) (leaf 0xca58d240))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d22a453889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1da1b43584d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23a472869)) (.fork (leaf 0x17e27c4d897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13623c45883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1558fa)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe21a433849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ba2744d895) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da2c45682d) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x10e1c5)) (.fork (leaf 0x1021c436851) (leaf 0xba56d236))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be3746d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x5602c)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x161ebc296)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xe619c31843) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16a2744a893) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ae33c63847)) (.fork (leaf 0xe618c29833) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x18ff1862e)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1d61b435863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ba2f45089d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e635c698c3)) (.fork (leaf 0x2022043f879) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1736df2a0)) (leaf 0x1722dc5a899)) (.fork (leaf 0xde19c31827) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x10613d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de33c6388f)) (.fork (leaf 0x1021e43a859) (leaf 0x122894))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63dc79873)) (.fork (leaf 0x15e2b45582b) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023045f8b1)) (.fork (leaf 0xe21bc3382f) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63b47586b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x15e2444788b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622bc54831) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 50 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x168eca29a)) (leaf 0x17e2dc59897)) (.fork (leaf 0xea1b432825) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d633c6588b)) (.fork (leaf 0xf21dc39867) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1131a7) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822fc5b89f)) (.fork (leaf 0xda1ac3282d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x101147) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1be2844f88f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1922a444809) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1de2fc5782f) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1548f8)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xf21a433865) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1f61ec3985b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ca354648c5)) (.fork (leaf 0x10a16f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1c22844e821) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1a224446889) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x85)) (.fork (leaf 0x16e2d459833) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 52 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x164ec2582)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1ca1d432863) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2d44a815) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b234464889)) (.fork (leaf 0xfa1d439855) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x63e)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b235462895)) (.fork (leaf 0x14624c41803) (leaf 0x12781e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e2bc5582f) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1528f4)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b62744d88b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1e638c698b3)) (.fork (leaf 0x1762bc5588b) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c631461883)) (.fork (leaf 0xfe1bc3384f) (leaf 0xb4561234))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1c22844f899) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b454831) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 51 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(finish h)⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16ced229c)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c6584f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x121812))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722c454889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfa1b43282d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1be27c4d81f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c63897)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x15687c)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xf21a433829) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da394628a5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021f43a83d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1da2f45682d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ce324638c3)) (.fork (leaf 0xea1cc31833) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be36c6585b)) (.fork (leaf 0x13625c49883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd619431843) (leaf 0x6a054)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 53 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1616bb296)) (leaf 0x1ea2d459895)) (.fork (leaf 0xd619c31823) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f636c6585b)) (.fork (leaf 0x16a2644a893) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2b452825) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x18bf102ae)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d21a432829) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b635c69893)) (.fork (leaf 0x1021fc3783f) (leaf 0x12681c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1508f0)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b22844c889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021e43b839) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f63dc798d3)) (.fork (leaf 0x15e2b45588b) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x10d1bf)) (.fork (leaf 0xe21bc3582f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x15a2744680d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1822c4578a9) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 50 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1686c929a)) (leaf 0x1722dc4b837)) (.fork (leaf 0xea1a432825) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1d636c678cb)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de33c5786f)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfa1b435865) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4d897) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15226444809) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e6f52a6)) (leaf 0x10e1b9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x20238440861))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e234467851)) (.fork (leaf 0xf61cc3583b) (leaf 0x124818))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1da2b45582d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ca324628c3)) (.fork (leaf 0x10116f) (leaf 0x11b806))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14227448821) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1b235c4c859)) (.fork (leaf 0x14224446889) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x20238460881)) (.fork (leaf 0x16e2d459893) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 52 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 58 7 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1646c1298)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x1ca1b432863) (leaf 0x15222414809))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b232462889)) (.fork (leaf 0xf21d439855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2bd)) (leaf 0x1822f45689d)) (.fork (leaf 0x1d61ec35863) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3646a855)) (.fork (leaf 0x14622c41803) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2ac5388f) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1776e75cc)) (leaf 0x1822e45a899)) (.fork (leaf 0xde19c23827) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b62744d893) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1ec3983b) (leaf 0x123816))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1f63cc69873)) (.fork (leaf 0x1762bc558a3) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x19631461883)) (.fork (leaf 0xfe1bc3582f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63bc758ab)) (.fork (leaf 0x14227c4e821) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e27c4788b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023f4768dd)) (.fork (leaf 0x1822c4568a9) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 51 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(start h 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16bed029c)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10d197) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de344678cb)) (.fork (leaf 0x1ee1dc39837) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1722a452889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21b42682d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1d239454869)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19626c45883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1857032aa)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1d21c434867) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1d239462865)) (.fork (leaf 0x1ba2744d88d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ae35469853)) (.fork (leaf 0x1021f43d875) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15a2944682d) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19e324638c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2a4528a3) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba36c6585b)) (.fork (leaf 0x13625449883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xce19431823) (leaf 0x5b036)) (.fork (leaf 0x1762dc598a3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 53 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1626bd296)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xe61ac31843) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1a232463889)) (.fork (leaf 0x1e61cc31833) (leaf 0x11e88c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1131a5) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x2b5)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1d61bc35863) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c63867)) (.fork (leaf 0x13a2544681d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c69853)) (.fork (leaf 0x2022043c861) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2c45788f) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x151872)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ce1dc33863) (leaf 0xba15426845))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e2744d88b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021e434859) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d62b4558a3) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x2023045c8a1)) (.fork (leaf 0xde1ac3384f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x14227c4e899) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15e27c4888f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822c457831) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 50 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1696cb29a)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d636c658c3)) (.fork (leaf 0xf21dc33837) (leaf 0x120890))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023c4748d1)) (.fork (leaf 0x1622a453889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfa1b43582d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x107147) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17e2844f81f) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13623445883) (leaf 0x128820))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x181efc2a8)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xd219c32829) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da39471865)) (.fork (leaf 0x17a2844e89b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1f61ec3585b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1021c437851) (leaf 0xb956b236))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16629c51883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23646a899)) (.fork (leaf 0x1a228448889) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x87)) (.fork (leaf 0x1762d459893) (leaf 0x15b6af55c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 52 7 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1656c3584)) (leaf 0x17e2e45b897)) (.fork (leaf 0xea1b434865) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16e2644b893) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d236464889)) (.fork (leaf 0x1ea1d439855) (leaf 0x11f88e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3646a895)) (.fork (leaf 0x18628c41803) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17aeee2a4)) (leaf 0x1f22e45a899)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x17627c4d893) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1ec3985b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1e638c59873)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c631c61883)) (.fork (leaf 0xde19c2782f) (leaf 0xb5563234))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1c22844f891) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1c23646b859)) (.fork (leaf 0x12223c46889) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x10615f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c456891) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 51 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x16f6d729e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xee1bc34867) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x116a2b)) (.fork (leaf 0x1b22644b889) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de37c688cf)) (.fork (leaf 0x105177) (leaf 0xcd593242))) (.fork (.fork (leaf 0x102151) (leaf 0x1f63d479873)) (.fork (leaf 0x1d22e454889) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1da1b43284d) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63b4758e3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ae34c63897)) (.fork (leaf 0x15a2444688b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1822c4578ad) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1887092ac)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1d21a433849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744a88d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e6354698c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1e61d439833) (leaf 0x11d80a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1a625c49883) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62dc59893) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 54 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x160eba296)) (leaf 0x1722d4598a5)) (.fork (leaf 0xd619c31843) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13a2644a893) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1578fe)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d21a432849) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17a2844e88d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021fc3785f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x150870)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ce1bc34867) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023846e8a1)) (.fork (leaf 0x1722844c889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be33c6584f)) (.fork (leaf 0x10a177) (leaf 0xced96242))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762bc568ab) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x37c3f8600bf1742d84f03e)) (.fork (leaf 0xe21bc35867) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15a2744888d) (leaf 0x129822))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1622bc56831) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 50 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14d86a)) (leaf 0x1722dc53837)) (.fork (leaf 0xea1a432845) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae27c4c897) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xc758723e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16e2bc53827) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe21b43582d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea3746a855)) (.fork (leaf 0x19224444809) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15e29c4782f) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17def42a6)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e234467891)) (.fork (leaf 0xf61cc3585b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d62ec5588b) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1aa324628c3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1c22844e891) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23646b859)) (.fork (leaf 0x1a224447889) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x2023c460881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 58 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14c8e8)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xea1b432863) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1a232462889)) (.fork (leaf 0xf21d439865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2bb)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d61bc3582b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2744681d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x12622c41803) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622bc4782f) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1776e72a2)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1762744d893) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1ec3985b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x108153) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1d62b45588b) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x18e31461883)) (.fork (leaf 0xfe1bc3584f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1c22844f89d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1e22c457831) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(start h 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14e8ec)) (leaf 0x16e29c4b837)) (.fork (leaf 0x390360680ca18822024) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1be35c6785f)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be344678cb)) (.fork (leaf 0xee1cc33837) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1622a452889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe21b43284d) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d239464869)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c698c7)) (.fork (leaf 0x15623c45883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x184f022aa)) (leaf 0x1762cc5583b)) (.fork (leaf 0xe21a433829) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1d2394628a5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae35469893)) (.fork (leaf 0x102a03) (leaf 0x12581a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1da2b45288d) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1151c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15a2a4528a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba36c6985b)) (.fork (leaf 0x12e25449883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce19431843) (leaf 0x5a034)) (.fork (leaf 0x1e62d459893) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x161ebc576)) (leaf 0x1722d452895)) (.fork (leaf 0xe619c31823) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x102139) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2744a893) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x19231c62889)) (.fork (leaf 0x1e61cc31853) (leaf 0x11e80c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1161ed)) (.fork (leaf 0x10e1a5) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x2b3)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d61b43582b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2844e81d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e635c69893)) (.fork (leaf 0x2022043e879) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622bc5382f) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x173ee02a0)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x20230440841))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d639c728e3)) (.fork (leaf 0x13e2744d893) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021e43a839) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1762b4558a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x2023045c8b1)) (.fork (leaf 0xfe1bc35867) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19e2444788b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1822c457891) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 50 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x168eca592)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0x1ca1d432845) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d633c6584b)) (.fork (leaf 0xf21dc39837) (leaf 0x120810))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023c4768d1)) (.fork (leaf 0x15229c52889) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1822fc5789f)) (.fork (leaf 0xfa1b43584d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x105147) (leaf 0x1e23a472869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x11e23445883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1816fb2a8)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd219c32849) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e63ac71863)) (.fork (leaf 0x1422744d895) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x10e1d1)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622b45282d) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca35462845)) (.fork (leaf 0x1021c437869) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14e29451883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b235464859)) (.fork (leaf 0x16228448889) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x7)) (.fork (leaf 0x1762d4598a3) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 52 6 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1656c3298)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ca19431845) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13e2644b893) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1d234464889)) (.fork (leaf 0xea1cc32855) (leaf 0x11f80e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x17a2d45683d)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1b235462855)) (.fork (leaf 0x18624c41803) (leaf 0x12789e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17a6ed2a4)) (leaf 0x1722d454839)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1e638c69873)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a631c61883)) (.fork (leaf 0xfe1bc3382f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1822844f891) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2bc4780f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822c456891) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 51 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14f8ee)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xee1a433863) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1722644b889) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de344678c7)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x121892))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1d22c454889) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xda1942682d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de3b47586b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3646b897)) (.fork (leaf 0x13a2444688b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1622bc568a9) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1568fc)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1d21e434867) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da39462865)) (.fork (leaf 0x1ba2744d81d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b635469893)) (.fork (leaf 0x1021f43685d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1e61d439853) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16625c49883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd619431823) (leaf 0x72064)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1616bb574)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1c61ac33863) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1aa2644a893) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1e61ec39853) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1da3945686d)) (.fork (leaf 0x1ca2d452825) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18c7112ae)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422744681d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1b635c69853)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x172ede2a0)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xd219c23827) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x202384688a1)) (.fork (leaf 0x1b22e44c889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021e43a869) (leaf 0x122814))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1d62bc568ab) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023045f8b9)) (.fork (leaf 0xe21bc3384f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x13e2444788b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1f63cc758db)) (.fork (leaf 0x1e22c4578a9) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 50 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1686c9590)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x1ca1a432845) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16e27c4b893) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b633c6588b)) (.fork (leaf 0x102175) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x114a27)) (.fork (leaf 0x10d1a7) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822fc5b8af)) (.fork (leaf 0xda1ac3284d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19226444809) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x154878)) (leaf 0x1141b9)) (.fork (leaf 0xe21a433865) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a233c48851)) (.fork (leaf 0xf61cc2d83b) (leaf 0x124898))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622b45288d) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ca354628c3)) (.fork (leaf 0x108a0f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1822844e821) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1c23646a899)) (.fork (leaf 0x16224446889) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 52 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 59 0 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x164ec2298)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xea19431845) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1c23746a89d)) (.fork (leaf 0x16a2744a815) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d232462889)) (.fork (leaf 0xfa1d439865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x2bf)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x18622c41803) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2bc5588f) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x152874)) (leaf 0x1822e45a839)) (.fork (leaf 0x1ce1bc33827) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d6394718a3)) (.fork (leaf 0x1762744d88b) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1ec3585b) (leaf 0x123896))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1f63cc59873)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1a631461883)) (.fork (leaf 0xde1ac2782f) (leaf 0x11a804))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1822844f899) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x2023f4768bd)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 51 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(start h 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16c6d129c)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13225c4a889) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c6588f)) (.fork (leaf 0xfe1dc33837) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1d22a452889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0xfa1b43284d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17e27c4d81f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1962ac45883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x185703604)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xf21a433849) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3b472865)) (.fork (leaf 0x13a26c4681d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021f43a85d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1da2b45282d) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2b4528a3) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1a625449883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x6604c)) (.fork (leaf 0x1762dc59893) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1626bd578)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xe61ac31823) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1c23746d89d)) (.fork (leaf 0x16a2744c895) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b232463889)) (.fork (leaf 0x1e61cc29833) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2b7)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ba2744a81d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e636c698c3)) (.fork (leaf 0x20220438841) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1ea3945a875)) (.fork (leaf 0x17e2c45782f) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x176ee62a2)) (leaf 0x1722dc54839)) (.fork (leaf 0x1ce19c31827) (leaf 0xda19426845))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ce394718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021e42c839) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762b45588b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x202304588a1)) (.fork (leaf 0xde1ac3382f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x14227c4e891) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e27c4888f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e22c457891) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 50 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1696cb594)) (leaf 0x17e2dc53837)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1dc39867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722a453889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1ac2682d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19623445883) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15587a)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1d21a433865) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1f61ec3583b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1622b44682d) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1021c437831) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c629c51883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b23544c859)) (.fork (leaf 0x1a22c448889) (leaf 0x12c828))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x4f01e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 52 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x165ec4298)) (leaf 0x17e2e45b837)) (.fork (leaf 0xda1a432825) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21d432855) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe21b435865) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b23544a855)) (.fork (leaf 0x13224444809) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x153876)) (leaf 0x1722d44c839)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b627c4d893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c234467891)) (.fork (leaf 0xfe1ec3585b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a632c61883)) (.fork (leaf 0x1de1bc3384f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d638c6586b)) (.fork (leaf 0x1422744c821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1b235c64859)) (.fork (leaf 0x14224447889) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x10915f) (leaf 0x2023fc60881)) (.fork (leaf 0x1622b448831) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x16fed829e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xde1a433847) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023846e8d9)) (.fork (leaf 0x1422644a889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3446788f)) (.fork (leaf 0x106a0b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfa1b42682d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee37c6b897)) (.fork (leaf 0x15a2744688b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1622bc56891) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x188f0a2ac)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1d21a433829) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2844e895) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e635469893)) (.fork (leaf 0x1021fc3d85f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11d88a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1b634c6585b)) (.fork (leaf 0x1a626c49883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe619431823) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 54 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdd65ca8b9f180d0dce480894a86d710cc628843486cf272c65d89c486cb3a0c0fe8e8486c704e426781aa85cb0b945fc43618ad62c642b88a5d15e50d7e0dc8550812f025c5fa435d85920b0c0c442cd85aa0b321abc13908b10d563f8835396fa2d821a8c71d0f590cf648289c28677272c65789c8866b2e8c4b889c286632df45c083688657298c5328194863b24ac58b894a862b0d145d189c2862328745138c06861b14d45fa42e393a60b8a185ca11141a301a17ec3b9073e0ba61a5834d03110b9615b89ab05c7275c0cd42cd859a062216fcbf50a660b6604a81ea85831c7453286f0857f03a40758198857b25bc4b9819483eb2fd40fa8c3703e10aee04a8bf4857304ec04a853903d50ade5fc89a7029626aa15ac2b105670d0c19f818885630b3c11042af86920d1c0c442ad86420c9c0cc42aba112426210bc2171dc90aa610b8ee2854f085c77042a5842e3b7a150c2171db907560ea8dfa853307546fc428383aa37da140c1d51be909fe0ea8df283b7076c6f6427d83b637aa13dc1db1bd109e60ed8de684ef076c6f241e183c2373a13ac1e11b9909ce0f08dca84e307846e4426f83c2371a136c00b1b7d083e1078d6e84d7083c6b64267841e35aa131c20f1ad1078e0f18d4e83d307a469f426183d234f20fbc1f71a6107760fb8d2e83af34840eb81dd1a25094e0eb8d0e84a32fa4477424d97d223b2124cbed0e49091e5f4870884872fb43194241853223ac5fd423f96fa185440d422187620e7a10ec6db0dba301a10cc0df17dd085e76c80011db50856041807c8423299c534819484132f1c575402997ee0bb401482f483cf351c6a481e58c2e2fca0f0cdc3034637120edcde11bc604ee09d8bf482c337f46ff816117e107566f781af1be1074e6d78dad18563612005cd730016082c1078da903a6357c6b78d7f0016083c0f18da903a636ac6c88d931b0a35ec6b682111ab9074e6cd8d991aaa30a46ab400b842a085c1078d710416358c1048d5303d235140f381d503b607840f281d30016425c84a8cd48017002c67141d383a633c20f2c1e519f507860f08d0883b7076c68c41d583aa34a20f3c1e71a6d085e6b98d82842b083c10581e31b2a365c6c28d731afe35bc6b082119a9e351c6128d4883af075c67e819d19fd075e0eb8d00841f35940d48d668417078c1048d5083c7082c10781e303ba075c6918d251a3a34446898d0d1a0202e467f420f83ee34ca105c1e91a81082610481f703ce34d2104c1e91a8507de69580031a5907a669c81a11a75079e0ea81e31a4d07560ed81d51a2d076e0f081db1a0d07860f281e119f107960f281e7212a424c66941e7801633820f2c1d319dd078e0ea81dd1a2907560ed81d51a09076e0f081db19ed07860f081e32126424466841e38016337a0f0c1d319d907760ea81d71a0507560ed81d519e9076e0ed81dd2122423c66741dd801633720edc1d319d5075e0ea8cf303ae076c846908b1995076e0058cd883af074c67341d583aa075c847908d1999075e0058cda83ab33a40e9cbeb19c9002e5f38cd680130024639800a83a30024638800a83730024637800a836f0024636800a83670024632800a800f0024625800a800b001460b8006835f001460a8006835300146098006800700146088006800300046078002834700046068002834300046058002833b0004604800283372fb45f48c0283332fac5f38c00832b2fa45f68bfe83132f9c5f58bfc830f2f540054185976a002a0c1cb2f001505ee596800a82f32cac005416f9652002a0b6ca410015059e48d800682b72464003414d922e001a0a5c915000d05264898006828f24440034145921e001a0a1c90d000d05064858006827f235c001413d91aa000a096c8d3000504a6466800a824f23240054125918e002a091c73d000d048639d800682371ce400341198e6e001a08ac735000d043e3998006821b1cc4003410b8e5e001a084c72d000d041e3958006820b1bbc00141038dda000a080c6eb000503fe322800681fb190c00340fb8c7e001a07cc63d000d03de31d800681e718e400340dd8c6e001a06cc5fb000503562f7800681a717b400340d18bd6001a067c5e9000d032e2f28006818f178c00340c58bc2001a061c5df000d02fe2ee8006817b16cc00140bb8b62000a05cc5ab000502de00385a9000902c600385a7000902be00385a5000902b600385a3000902ae00385a1000902a6003859f0009029e001859d00010296001859b0001028e00185990001028600185970001027e00185950001027600185930001026e2c280088133160c004408f8a960022046c5470011022e2778008811313b4004408589d6002203dc3e5001101e615e800480ef0aec0024075856e0012039c2b5000901be141800080db09e4000406b84da0022034c1470009019e0a1800480cb04fc0024063820e0002030c0af0009017e056800480bb02ac002405b8152001202cc0a30009014e0508004808f027c002404180e60002016c06f000900ae0368004805301a4002402780c60012012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x101e2038bee8b5706841ec45a997462ea41ab8bf48b4f096c46142c183460b022becdaf0daa36b22abc69b18fe1a82255c22b187a08ba0e8cbf31032320440b414f876e074425585570af9038e0d7846d025e06b408e814e81bf037c071436b86d62fea059c1a90165169640a8bf286d30da45fc45a3800223820dbc1b7166516865418bfa8b3f06e45dc459d83a215f22cdc9ad17f116664d48bf88487025c121428580020a122cbc9ab17f106ce0d98a48885f10bc5fd4595834604421b8c37117f1164e0d7873e8b23068403e42ed85da2fda2c7c19d005d0bae1758bf68b1b10dc5fd442d885a2fea219c43317f510c62188bfa8b1706bc0a7418f831e2fc2038c00300e1062e0c58bf0832306445f8419383262fc2124c13b049116260d186f083df07bc5fa41f183e22fd20f6c1ed17e907ce0f98bf485eb0bd45fb42f385e62fda177c2ef17ed161e5438bfa8b0b2a245fd458383a22f622c0c81117e515fe53f8bfa81b7036c5f7457b8d8a2fba2bcc1a10c0115de3648bee8aeb1afc5f745738d8e2fba23bc6c117dd11c63618bee84e700242c3410797e22fec08f81070202091a133c47108ee30120fbc27304ce36dc0e98dad1b5e36e436a8d9b1b3e36246b981f684cf099c2b982671ae607dc6c58d7504c613fc0f3826103ba14641298d0b183634322b9cd851b1235cc0fb456d84ae08d220fcf9b083e3e720c6c18d17e10fee44386150d390cd6483833486c70fec0c4402d805a009c1b140e181c22fba28cc5191a3d0f161e2905c8ad30f1482d426784ce36920f3c1e71a9513fe27f8d588abb0b3c1698b1f15d5156626c84c7180915567a683291e9d15467cd89d91f3901d65fb82ed00ea0bba2a7c7d1037e066c2a6c0050331152e75f825b1d7915267498e771cdd0bc61788bf68a8f2fdc17a8c1905e1151614a83688a870ba42884541852a2fe229fc567046914f65bb8b71180d14ee5fd8b7d17022fe414a842e8a6b0e8c62b839c8a5f2c7c23c8aea8a4f27544e88c068a4b2fec148846b0865096e12d8bf48a3b08ec11541cf847608ac0e781cd03110df61be89d917f109b63b087630329082e0ce85b883c71d743ab819483c32fcc40c8c911029076e5f98b7b03ab1bec408400b8a3a14940ea81db03d2377c0f0800b1ae6078c6bd826d03a63632005c26d03a6082c6c88da700163702292c1611c11147670d8e0c84eb058470341e984ea14741338da703d2082c6c9451d9b7a099c6d18d991b3636ec6d78c2d1b59099e0f48d8f1ae607de0eb8d7683d3075c0f18d7c83af099c28e852503d207dc28c81d68a4b079c6a6451d89fe356a28ccd1b0bb6347228acecb000e3b32286cf07000a3c22284cbf71e2a0b4c78b43d78a122fbc7e483d71f9514267e48a371f95140e5fb8bf12062130481943c5878a416424b9056878b0f145fd426ba0f2074483d420fa1020024841420b83c6360410784ff0416357a0f1c26b0a06079c0f1450389fe3572280cef912123bea0f5c1eb17e913fe6aa80971aad13e66d68daf0dca1b7c0cd44f59e8e3d6c7ae8f4d1e9e3d0462f8f3889e7066c0d4819889e325e424444ef92aa253c0a385cf033513b64ac84e889d72bcc6588aec89d3257c0cd449f893e1312273c97f0c161802272cbfb11d22a240a381671299138e09d809703d513865f7849509af192c3268194866f0cdc5fb44d586a20652262c92512560e7a23ad01108ea404a087c1450282131206acbf301aa066c087811b102513263d8810901aa066a262cbf9098a32dc4d640ff97de03e407f86c0898b26945fc44bd901e2fca084c7ad02121ec225ac339065e0662259ce831d0a21845f944b18f5a1ec409d8109049112b644e818706ed12965768c9d15e9128e5d18a5d16bd128652a8a570329127e1dc8bf68937041c08787ae892f2e3c5f9449597de1b0c079848b8d9e066a03cc3d1074101a65fb82f500522fec21b842f00f201a2244cb79149a2da2034c0690331121625084ab1809120e0e081710ad6095c1144481826e07aa23cc92312520652239c46b08da066222acbf9135632a44d640f397de1b0c07986be88a308ac11a8c4910f9111e4d38bf8888b2a045fd443fa0222a6c809443d93d627bc0cd443b8f96301a21ac11d06d510a65fd846d023a10ca212c1911876062a211ce83040e3a12210c6e70dd2301a1e2d05720b20f145bf8bf8883f27944ef819a883b0dec5af441b94c2297c0ca44199c6e3932018c03117ed1056482840f939a32144e340e381c62fba206c9af17f1101e338867f0d850fb682181b720890fae621822a81cb2fbc12b80e487a7241c5d183d287d32fbc13280e487cf03945f740df97de309c06f43e5874231841ce4097812e18bc5f743e39ee23e121f0cfd503663f5a1efcb1f15ed0f7683183dc87330e6483643dd873241aa1b6c36d17f10f6e3628c770d8d0eae5d183aa87b3192c30043d386f6270a1b7c7eb0de10db61b68c5106dd0f365788cc915dd0f1e808846f20250f1682b852320b10ebe4aa8c7b12a50eae48389c28733419c0dc9068872f318c1d24391931608421c4c38917dd0e165f785d907090e3640087ff03290dee4c5837a87172f045ee43898d7e3224360438597de22cc32786be870324040ca437f838a08a21bdc98903290de607e811503350dde34c8c890d2d)) (q (ReplayFast.packedGroup 6 0x9d414c47059c621f447194703969a2d24575443d9f3610f47ce46ff9636002237ec1c103860622127c24f045902ce04980b28df3253c65589508def08ec0a9822c8deb3dd47be46f39c621f2471946c188d21b02378c9cd01f2270a377cb6519922d8a26dc5d917dd097e12f84db04e51bb60ca86f50b111bae7c98fa48dd301fc2c846e7815a02a406384c88dc33b9c14b8ee88dbb05ac114464380aa190a365c8fb139a056c4aa437f84ae0dfa364c08518091b1e47d89548d8b0ed41cf46c39ff2402480d437d86fa0662360c46718091afe09d84588d77095c5f746b58746316c1cf46ad9cc239da352c6a519561a9e2e88b1f12a11a962e88b1f129d1a8e30685788d3f0b8c0cd88fb13991a6e30485788d1f08a461d822e8d1b15dc64284708d0f2fbc36686230af51a0e31485788d031b3c1bc467f8ebe14745f842398472092c11744979722125c5fc467d92ca2584603429784820a5c5fc44e989d2216c42f867c89d3215c42f886110b613a4603467d92c6066a33bcb0f15f22bd233acbf7095e00fc176416d82da05bc6034673838a148a0b7c16f02f22bba338c4d1099a252a337c8e511ea168a336c94b129e050c264466b87ea0fcc0c446698eb62c7c575466785de313c1794663949e29440ca4649892e146c5b24647952e2a640cd461d96f62d821b1c3f906c509365fc8bf7052e2c24126861d1615191614482848c8700cc0aa858e8c83072c0e481888c7f2fdc01b8638826704cc2ca463d881610240c4463b835a06c40cc463997ee0a5425d82ec8c6f146c288454597f2125c5bd8bfb17f20acc1d885448a47095411d81530469125e24b852317f518ce5bc8a5316c118c632e85788c5f296452d81948c5b2964315c9010b4509061208bf68c4f3fcc80142a59fca3f0415246259f3e3eba310cf791f21170e7bc8f8a8b833d4c7b445bf9e523cf228acf291e85142628a85088b7b3a2474e45b99d123a8a157c2af1ce516de72e8e728b6b397473c427f84fe39320b0c1611c51152e7088e288a1b058471145019c22388a150c2a10b863dea150c2790b823daa13cc2610a963d52130c2610a1a3cfa130c50104c209e41508eee8a03140479542618b6a09842df8eb48b6b16cc2de8e9e8b6716cc2dc8e8a8b670abc2db8e74855f0abc2da8e5e855f09fc2d98e4e84ff09dc13f8e3884ef058413b8e24842b068400982af0429058613781611c2500be007800d033a01441ae802e80fb068404181c300f913ce19c895d12ce0cbc279454f8f9206f42a7436f8eaa29440d1871d0df60dba1ecc98b0c1206843f9862907b1187651e88f28c372c9c3864619964e1ca22f0cbd111e1140e5e8886487db2f4438542ab97a225aa0ebc1d70bc1079e0eb8d9f03ce140c6da426f83ae09bc1558da0878b0fb41e245c58b8a0f122eec3ed0bb9185e2e285dc8c27403c8104607a01a4082302d00f203d1806806901e8bff3fac7ff45fd9fd63ff22fdcfb9055117e67cb8faa8bef3e647d445f59f2e3ea22f9cf711f0d17c67a48f5e8bdf3d2c7af45ed9e963d822f5c2831e69085e75482168bd33aac10b45e79d023a5a2f2ce551cd1002e0058e448bc7002c72145e19b3e09ba0ebc5e103ae35e22f0cd751b15083e838820e853341bc107427da0e241d213ad06f20e907a60f48e2c84a707a4715400b83d2002c71741f784a638520f4c5e104ea0a6413e81f703d237722f0c2531c31177e1298e16841f41cc1074399a0ca0e621e2d0550789177682983c48ad341442b445c9a09e15a21f6d02f07d9171681683ec8a3340ac28c44ffa05214621f0d02509fd0aa67e382a8854f3f1415343d79f860f841eb8fce87c30f847ed45c39ece17067a8854b9e7614362808f2685073bd414142819de60a0213dcef104f5142677682788a030a84284850d1dd6140477e450d8a1a3c2a284c5091e31085e75d821684e33ae413842639d6e098a28aceb304c10a862df82a10a2a3ac42a58ec08a2b145476745bf9d3616f674385b99ce216de72d85b59c9616ce71a827f9c4209de0b08e0e84df36cc0f341618a06058413f82771baa36c4137416182c23802281cd9d055735d46c341dd9a1a0772135cd0b03b9083e155820f04d641fa107c20f210d0aae155850304d641f2281c20f21090fb61f690410a0640e21f6c3ed2095146628c903f0a0640da28cc3ed209113fe27f903d0a0640d227fc3ed208d0aa615483d71fa50aa61f08fde854f0a9c1eb8fd0854f0f847ee42a5854a0f5c7e642a587c23f62141c283054a140478242a58a1a3c4a141c5091e410a0614082830a023c0a141c50d1e210a062848f1e84f709ec14085011e010a062868f0e84f7142478e427984f209ec2808efe84f7143478642798a123c6a10bc21704f2152c76442798a2a3b5a138c2a904e2152c76342718a2a3b52131c2a704c6152c76242638a2a3b4a130c2a504c2152c76142618a2a3b42129c253050607dc6ec827a84a7058470241e783ce0a0413c82711bad079e0b08e0283bb098c27f81e704c2077412985188b631c1c5f945af94b61bec3f88588887727544e8843b05c515065fc861113ce26aa21bcb7b17f62e045be8541086d04460d183f5022e04422d6c1a1012a01f229dcb7b0a75139e0d084e6886b070412b856b02e208d21c5cbfb08da10d2004c0090715) (q (ReplayFast.packedGroup 6 0x19ca318c9890c5911ee3f6860d0c610856006821485871024161447592ba12d44b38750881b4044809847508f50efe51786fe82b705245fc815b081a1cea0f3c3bf03cd199e3338bf684a30a5c128454b8bbe152a070cbef01260382412c82517e9210e12b8bf4908324bc4968194907f2e8c5b4483d946628941d1483b96fa2d9241cc403080a062241bc7ef16c120d64b88ba30e5920ce7da82a686ab29a41aa48318bb21eb2417cb190211191e3238bfa905b01542c7482b94a62de45b446478c8e1c042d045898df616220b9c5d302e520a6050896f120a1282413c76305e91ce639c870e8b57182c2d5473992021ce2412c25703e9034606880c30f6d1cae12d868e87ff071439543fd87fa0ffc0c448238b76082a410c3d10751207e0ca825b04ae09542e981e3021213822f5c5eb0bf920767928f2c84ff09dc13f8419036a387a1c1c3830aa22fe240ccbef01c230841f347939f420f5e3c98fb107ad205e555901287073e6c1c18f9c902b36bc6d680f10ee22fba3b4c76909fd204e5c38582866f3d3419b8f4e8cc7198c47285a2901f284429344a18942239c2d143339e9e3d341998bf68c4b3d3462f8f4e854b18941524809945620162ec894e8ffb289436347fb94561fe65098a0a863b241c18e47f787622fe224bc49717e51fd623681310e211fa60ac815d03111f9e58c87e583c62baa351c2bd0d450b4e1698bf680ef01dc0cc47e39cee3a32361c4ff0f221b0a3f0cbfb16f61612004c8bf001111662118365180902ce15f80b280e711640398460868f2c4458e852685870d1c14482c30e6100d601a82ec87b70f6c5f747df9746122223dc47b18091f7674187831d091f6e5fb82f1189a0bba3ecc9d906bd047e08f8bf08faf1e447fc4611826e1c422d8c611033515fe5fd85b10afd1f5630588e703290a5e14b8bf68f87012c06f47bb97e212bc3dd47c18e86000c0cc47bf8fde2df45b547bd8fde2fca3ddc03f03191ee65be85808f5f042c3d947ab920a168a3d4cbf503e6309c0f747a5949a2e8c5b547a38f022fd23d0c11d08da10e23cfc21900a6036a08fc11f0b622fea3cec56305611e5e79c8f591e4a16fa341c3b5068a1ad232fc65f0d05071e0e38bf4837f38c471981bd037e0662245c6cd09150cc65bd8331052a2fea0c7cbf7052a129c1764067831a019c0c7475397ee0a3c17a40ef8bb211c2076c0ed01de30122bdc25b04ae15ea362c2b30d891d460d7819a8e9f2fe45be82408bf70a5c5fb45c597f210342cc426b84d617122f5c74f0bf50a963a9874f05490f8613583e087af1d3c1eb45df8ea2177a284c6e10a1109ee370827a85031b8414041f78dc217aa0eec75103ed05860ee875102c107a63a881e885430774370875105423e2a130c7510dc2077413042af8ea20774157427983ba1d4437082791ed114360ee87510a1916ce0ee87510b663a7213fc75103ba09fa13bc75103ba09da137c75103ba09ba0e9c75103ba074a2f2c00b0bc9185e1358616878b09ac1e245dd84d6177228cc26b0a3113fe13584fe8bff1d4c2ff45fd8ea617f2153c74f054d0aa63a78fbb05511e4e3a98fe68f231d4c7f4455f8ca6195c0ca42698a6e132c1ea82690abe09ca3c7c6530cae08423c0c1370b2905a6443878082cb05940b481888f1b04e40f941738c9a1d74105417182e205cc0c4478b8ebe14ba3c4c5491cae39823c3caf915fa301a3c2cbef015a173424a478390be216c0cd478191661d6c43e477f92fa25fc0ca472d96f21cb23becf4d09e63d3a3bdc5d91642252a3bcc2cb05a206223bbc1590a391dd65e486688ee72fe41da836c8ee336bc36a8dac8edf15ac158476d949a191c2c3476b84aa08c23b4d01b203a10fc80090048ecf40443a190128ecb095c117476386460c946024761944a282a3a6c7ef17ea071c12a82328bc709b45754253946628941f2400b8ea2178c1298e1f0eb21d34005425384a6002a3acc1b51c151d4e7f08a6b1fc51d466e887511ba2374c08f8bf08ea32fec2d88dd284d72c7c81d41dd97e22fdc135804303b91b863708bf68e9f3efc1e18fbc8e9b07dc0f4405182ba01423a5c15f0e93133424e4747899a11623a2c15d00651d0e55a8ab303351d060278a2b17dd0146028803285470a1439882a3163e252a019c0330b1d031606280d108ed1cfe2bd80c30ae91cf636886d3180d09065fc82410c2a111a206cc7f08191cee0ad81490b31173e5f7819b0b9e125239ccb1f0bb2078c3364737899e127239ac90715210a3614687308e1f2c7c2ec894a8ddb06540f1870f0dd91cce44f822d02a62fc208ac581022a1692398c29f05090f0e39883c317ed1cc650d8bf88e5f00dc2c740cf81a6033c34b46d982161eba288c5130a211b5e36c86d7180d1cb65268b6289a313444a7472b8a661442394c09500f91ba604886e88dbb095436e40f781ee03f423b46ff973e1bfa07cc9c30d96273407c819a8e4b025c0f5472385a20b2c37e472191c6168a07dc33905d5037607d80dd08ed12de802901683cf12dc0ebc5210b39074e0eb81d303cd1c7e7968f408e372b9c5708b608e33404455a9012836b38c40da8e3286770b8c207833b11fe188c0cd47158c520652376c2110dd91c4e29c85330ddd1c4622e8c5308c11c362ec8a310cda1c2e4eb862313911c267fa90048e0f) (ReplayFast.packedGroup 6 0xf8a0b0cd7302c10a864ba8d7312fa1b8415042af9ae625f4157450d9ae614322d9cd7312fa16ca13bcd7304ed074e6b981d2883325f420c45e592fa1792005c97d00163954735439993320e621eec99907b9280e4ba8f6c940325f472949ff92fa39424fec9751edd27ee5e487ff100211e41368af693d32fdc4f482f493f30bd41e18bf704f224f41784761924a1d824edc615110e175406586988bab2fdc44383fb13b6155a2cdca310baa252a0e8c1e103a1052606782e3033605242cd49f797ee00dc17884f30e5e176c37c4045808a163a4f9c11505c91a9e06786a693e32fcc30a8b8d10a226124f6c2b7130927ae2e9885a93d30f0c49e4379856e0de24f3c3d10739278e5f9811f16fa1602413c84f104d22162e8888493c300dc176402f806e00ba4edc04311630f0c17641d18b4a074424b88b0809f00dc02749c5823e16024e1ca310e1d1d865098bcf0cb61d824decbcf0cb621f24d9cbef0c9e28c434385ce8d9310cc3648675885e0234219427997ee0ee433a426192fa25d46b982610b82266c13c45238dfa148a3a1c8c303521d0a2bfc11f0b4233042bf49af92f218ca3c8c6fb0f2126b62ec80f30cd926ae2ec8b1f0f6116e62dc826293472fc401f89a293532dec41b49a798aa0baa4d2cbf703320ab414382f293472fc408b899f8976063226fcbef145603ba030c061005601da232c2ad0ccd117607988ce825711742328a4b09be2bd2089c12b022616524cecbf709760baa4cdc6251e71266682f882920c125d67b189991ec625d47b2499997f20d147b249979cfa15224cacbef08e61e7c1e583d50d81263e5e48a5d16cd261e1028bf486f3202c1fd869901960de24c2c58106f21692099c117026526065fc896d1426165a4bece47038e39223c4ce6f1cf61e224bdc3b9073d25de04f85d7123923768028fa111b925ae17f82f492a700f419387da929315c42b38b688d873e9436149478fae4022493c921124e06524a2c04305d900d61e0803492872fec54b8584928316fc49fc5bd0a11010e0218bf083cf08f40f3493d80861a6249dc29505e924de14a842c92673a0c1008e848e9b054c11d874c9263081472b8e851cc21f8a495c2570d1d1ef60af8257038e15ac3de8228832318ec08e8190923f0f441d0491d88f21be248dc34f07391fde4c6898312e21fdc1d249199ae62fbc6cc877104ed09be6b9826e922f398c73b88ba922b17645188956922721147a246c390661b0a488c7eb0fda0652137c26f03a61dc46cd473f85c626d44dd873e921f2bcc6598af08fab2fe42e287d508a9243658c8a4b15e1242e1c688d117e9213e1d6884e85f32fdc14a863905f20baa47ccf4d096a3d3a47bcf5b09ea3d347a788bd1e5a25743ee88f584c63a3475048f39e9a11d47a748dd87ae3fd2187c8dd16bd0c1e187830705e123ae50988ea8613176c184894a91e32fec08e846d085923be1d8863891db045c217405d86d201741b848eb8c2a26c2472cbf90c2a237a09bc1370221098e37082628a131b8428442718dc209c22f4c6e10bd1085e370821684c31b8413042798dc209e2470cbfb0a360fc42c648df97f22df422348dd99462da23fdc6510ff5236e19482f4849b05e40a4824c898313045fb44d1899a134246ccb1f03c62bda46bc363094e127246aca09073d234e5fb834107621312468c2550451013e027858e919f28ac33647e5963e1f9236ec1c70fde1b745fa48cd96fa25c45b1435392f20d4a465c64f1193221c43e48c7814e028c2ec885a918711f423f81988f071e0c5f948c18bb222cc08448bd9e9a259c7a748bb9d1e395c2db41f188fe07c245cc4db17e922de2e88967129922c6217811e915f1c2c34f47c1926e13222d8c5b117f107c623e87c080cb2fd412b81f100ca07aa456c4cd08c922a631485748b6316c4172485197f2274c42848a797de2fd4049825701ca228e02f81f09143024c40c489f96fa22645b5489b9d06081474248998fe21fcc0ca46a58dce1a921abc4dd06ad225e4c68b5e912b125c28d8b66898313045f846e19d5e18b475641e98dc207a44488e2683d307a471f48919c6238cc6208e1e911b2fcc5bd858091172fcc3f78b7d0c2a047c44385808537294c5fd428585360a121abc53306ad221658989631299220632e8661032921fe529838d16d5182e305857890ef2814169839e90e728cc1ce486997ee0ec414a802890073a4474288031c9239443c448659c1a152c5f88e3b1c7a06d470f850090c308ec1f544db84b6095c26d87b087d70fac116485d8b2e0eec5fb43a7858a0e9a42dc1e30f59212e425820a90a323a42e2484f876e30121d3c3b1074d21363bf84a09097010c5fb48499706167a2f3c5e71cf639ba3c8cbfb16f611122ffcb8d17e517f632e866104210aa615485fe84f70aa42fe426384c609ea370c1e91c8117fe3c885fe85071e447fd428185021b841418f36908f0a04799484585023cc2153cfb7054d20a629c8bf48c5b227c5f9412d825a18b2323c0ab0c8d198e47c866289430294250476d8142027449787e68d47028c35145fb814e299c23c85fb0b4502ce01080b28cbf1db45fd41698c9e05a22a2cb7d0a8918364b6860d0cbd0a3616b833f05191e16052882880132c74004475181561e12399c8870e6519fe3ad867e8dff12ec5f846738ace)))) (q (q (ReplayFast.packedGroup 6 0x284c1cf46d18bae082a364c3c314260e82315c8e70c5516165748acd0b0a059c0a389508d57261c0cc46a99c1a09fa2e7c96d0ec113d605685ce83273ce479784f51e8227f43cb8f81032519d612d8bef032a207c2e9835a8cbf2fec05580af0e02197a2eacbfb11d2250a2e4c8e71206168a2c5c8510b6115de0a388728aeb1f243e8819a8237046c3d740d997de036408188c68aaf239c31844cd8a7214cc5b4449b97de22cc06c443997de22cc4d9442f8aae2fda1f6c48b0ea217341adcc850aed0c36420820d9452282a0fec5cb04da208c0ca41939f26280c7d28f7d032503665f78a310bb215d406c817d88f21aa2042ce831d1901ae24684870922124c2478736808b123c0fe8493008a18b41f58bf4808b2fd40fe806b03820114243848d021e071c0428bef0922123c4b88bf701362fcc30a81d107da08f42c0811f022a09e40a28493049e2c9426184cb02fa1244247808517de25c403581c7008a121c246810f03fa2fdc5f9861507da083411e8581023e0454249824f0bb6174439782e3061a2f1c4d78981086621a44ca430d856a21742e2802914fa10e20bec6f902fa284c5e389af019e10bc33a82e506b617220bec49b14fa13341e183a105ea0bb403d830d09e605f436082070b15133606784cc8b1704c42c544cd85c626c224dc6750d92213c1e583a08873265421943ed8926123c1f58bf4828b2b7c5728b60821f2df45f9409b8926123c2468491090e1d22042c97103fa124c24780850c5a0fac5fa40858996130c0428bf701122fcc5be806b038e011430a81fd091a121c2488493091e160408f809b047a08dc0a2864b0c9a08445b08ae5021e06540ed8675109e0b9c17a414583fa2c94247849317e62df403581c7008a0214243848d0c2a026c11b823d0b02047c265849104f22fdc04489f90aae1b3c366898509f60c3433a84690c6629f421c8ae50a3e21cc0a285c4821f022424684870922123c087409b87d62fd2044cbc7124a1fea042c48d090e1244249848f0e9101ae0fe848f0d1e126c2ea81fd0926123c115823d0d1e01ac04d825b008a022432586510c9a0fb459281fd091e1a3c12d8493045618b45f98b7d0c2a1b742ea85d9020e022432587f108f219343bf88990ca201ac04d848d090e12445fb890110e6021408e817f09990fb65fb8493091e08ac3168bf316fa18542c0811f091a121c24886ab131a1dfc1cf81db07d91aae08f821116fa12342438491091e2c9438d87a116c22b942ec87ad0202043c0ca449b97de095c5fa43ed875a1b22087c9010109041e24d86ab0979021638784a1146610cc33a83a1010a213a044c49303fa123c115862d17e62df430a86d90b02047c08a8487091a07442ea823d0d1e01ac04d851d008a12445928bf7011227e42ab86d10d9e1b344c284fb020e26344bc897f0b920e7c15886750786043c0ed882e820f124c247822b17e62df411e868f00d6026c12d8491164a1c6c37781850f4217643d6810117ea1e8c25887270a060fb44318107040e18cc5e382e6905f11e443947a394ba23f45b08ae510e51e8624684870922124c24787368db317540fe848f17e61a3c12d87f10dba1fcc23c8bf504ae1aa2355c11b0db1155e2ab80430a511aa62ec8a3101e61ce22eac493091e123424384910e9114a6458869c8a23224c60344fb97ee04544fc84f3003e11d2266c4f305e1053e2958510808b053c0e28bf4806300c4022414f8996130c26784cd03fa123424384910926123c5928bf7029e1a3c115806b17e614a427d87a10d56123c2488487091a130c26581fd17ee053c249822b0d1e01ac29484fb17e618545be862d1252248c44c8bf513c616041bf842f0d521752355cbf50d1e096c1bf81370f462fbc1748cab07b227dc05787388d530f645f745298b9214a42884231846e092c11846978d52122c355882e8187030c34b487392a231e44aa47bb944a21ca3d1c25713862fba383c8ab180d1b864ae819a8b932fdc4278c0505ea01ec1d4414f847a053a127c237049d13f65fb80370b1e0c1417844418bae212a0a7c517029d064e7c788331f421f5c1eb90091fea406c80285dd202e0e6428c8707011717241ee40898c2a022c04489f90c5a064a186c08905cf213c602807b0741084e2898517180907f6243848d11160b9c2488213091e193c5f789710cb61e3c64586530cae2f245fb8bf30fde18543df8b61061a2fd426184cb03a216042ea8433085e19d422084fd09f61ea41cf81fd109d17560ed8a7d032a10d623c863085cf125c5bc842e84272fcc30a88870fde2df4445848d090e0b9c1098bf30c2a221c3f78b7d091a121c2488a1312f2074421a8580842707442c089710133124424388870c2a27e45fb8b7d17921234249848f086a0f0c1768037042608f411b83a1073e026403d86c914a626a43d182e8886b2fdc13c869906f2010c1d882ec85cf2fdc5f98615110e1fbc445848d090e12440e882e70c2a221c5fb84870926284c37042e793f209e42ea812912e2124c243888b17e6221c30a86e11432285c0c682e7006e064c5f988870fde2df45e4888b091a121c248848f164a1d6c43e8169116a2fbc5fa8435073e0ba43198b6116ca10cc5618b9506ea11bc33e87d3036d1b860c687bb127909fe4be8d7304fd17064ba85c08be725d42f943e392ea) (q (ReplayFast.packedGroup 6 0x73e1a6834b0fd2073a475cb8d11d5250612b81c50d1d24f672b85b292630d041d348ff91322332461c567118523f62e68476916311e4458430d9426194418648cf924a22c2462c2d31161230e0e2892a9163241c4e145899496241c4e1892308f2078c38e858890cb21944ff48af9eb2280a454c211100521fe53583f11005215e72b8bf30b8209847a68f4f117a25743ee48438fd215b241bcbf1047605644d1483587760ec4472482f87620e922cac7790e5d16365f88bf7097608ec3a389a30ef1001620c8005126206fa2bfcdaf01ea36b20dece311c661bcc0de877c8a2f224c33e44a1823e161a218cbfb0b1a30bc21843bd822216545fd8b8d11ce1284546857e848b12e428b83bd048a1672099c1510265209e01f84bb07721de417b48238a121f7438285b28c17182c0ca480397920c4a3ffc5710ace2df45b047fd8fd208aa3fdce8309d23a12355ce831d0a080610086aa8fc336147068bf117de36643b8827e890f0544243479784ca036a2dece6f1d1a22ec3cb87dc8a9b14242de82059d063a143ee8205040215323e4ce831d0a081410082ac8f7b0a0c80447af9e9a25847a7432f92ba0cbc28484e70ad216f2370cf4d1e9e22f437047a392061dea3cbc705083101ae03586988aef2fc411d85768c4b280c31287968f4313041e6457797e200fc4cf416782ce15da3cec2dd00a11d8675282708ea7404446190128e8f2fdc01f83528e8738ec4ff471b95de33045754425837a109214dc4c109760a6c57946dd82b204da369c3210ea51b3e12b82328d8f153c71941bb83761d8a340cf57140513f65be87f316c10b265fb82c909f9186620c8e628b4f29ec53b84468b0b22cc4184569883216da29cc3e107bb15a41ee45039282170226ac1e309a913ee7ab8a031ef9139e7188e33037e06a42ba44d196f22daa131cea104c5126e5fb803d064e0bc2157cd8517de36643b882ae892312445fb449397ee0b14413449185ea3074179448fa0221d0c809448d92ba1ff2243c1c902650c5e5c58b85180d00ce1cf83a105d20c5c019447b832a1146314847a82fb2fbc0be85d9146222a2217ca5d17922e8c3df438d8b7e17021a9cbf707720bb21a7cbc706a50c4e5be883685cf0e841f2885c84f311e42cd42499d06261c7424207878625ac36441d1838e210c11441b997de17646448a310372192c39c41b98c4611da022c04517e1064e0498198828f3d3433e8f4e828b28c4457412d980e22944de40fd8b1a10cc24b89c4819723fc207409b90ae301a04cc65b0ca20dfc5f7406b81961a72022c971008a2fec5bc8bf50132123c249886107d618b4096806b17de0dfc3198bc701362fcc30a888d090e03f426584c320023ce47d6904d0906366c74c8e570bca361413785df03d2280473285e7042e39bc73d886510063a94138828113fe398473b8e0d022a08dc11e8fef092215445fb8f25108a3d142f688f713fa17cc0a38f7310a23e0427c827f122e3a8413181850bee103422c8f890bd618047b98851028a064a0c2c3cb075a0e820a3cbf70762278415a414589f2142413f85b70b7903f641a8bfa80d701ac04c848f09262fd41f5862d008a2fec096877f0c96135c326847912022132068c6c907ca2392035c971008a2fd404c812d091e124c1f58bf30c2a18b45fd8487091a07442488861085e09e45bc877f046e08f45298b2500d601145fa8099025a123c24983eb17e618543168bfb111a121c24681d1092221842178279025203f411b823d16f2294c59286d30d02022447484c3099617640688b25159628c427240d197ee27e427d82e709a225440dc8a39028e1e1c3f0406b97de0dfc5b186330e3605145e38bc100d60c4c26184cb030a04a407e8bf30c2a04545fa8bf713f213ec173820710c6219c2818619118a09242d380d113e2066c12986c6862720d45fd4279891a121c2488493091e1d22096cbf517e601145fd87bd0fe21fcc5f7812d09ae193423c8901109904b604c848f038e1a3c12d849317ea0fac5f986dd0f7a2fbc3f987f10c2a18b4430804517f62de4529848709222c9421786cd0d9e04b42438491091e124c2468748825b11e42ec8107033623a42c2866d119e28cc1f2839d0d92263415b4099808a2fec5298bc9013204b432b865312e218cc3ff838d08f218aa096c099008a2fec5e4812d12e218ca096c97117ea1ef45e4804517f6294c5bc809916d204b45fa8539164a1d6c5f788b30bb21eb409d87ff091a126c5d183130e8d04b624684870922124c2478736813301145fd8a5308a2026432b8c8b12e204b43bf876081332f240228bfb091a121c249848f09ce09e41a7850f0eb6173c04c412d8ffe0e34096884c84f3123c24886d909ce01145fd8b79090e25c42e78bf704f21e745f98615110e276c4f944e78fde2fca228c04517f6294c5928acb124627ec2288c8b0efe157a228c4e70a1e0d3c592804517f6294c565892313f624945748bc9091a121c249848f01332fcc30a8887111a0744228811f0131139e592804517f6294c565892313f6139c645877f0abd139e592848f12e2234c0228bfb16f212442438a531596248c4fd8bc9125221fc36c827909ce028c5f986150dda276c172477f97e618540ed44e792e224a45bc84790faa26ec27341d5971a07523b0c6570abe0af431546d98786) (ReplayFast.packedGroup 6 0x3fdc802901d09fe0f1413a844b053100ce0198bf10ace115c095843917ea14cc2ff8851034900ce5f8856708ae10e40f08033011e2fd42998bef16ae16ac5e08b7916a22fdc16284c709b22c943478207133e096c125885117e61854068845511ce27444ea81e3091218b4449822b0f0e05640ae8af105d2150c43b8535109e28cc046881f090e1c42244cbf30c2a2de45f7877f13e6045426b83ec82572fdc1628931076204aa243c13b0b5d115e5e381e0887307845e4856717e224ac5fa430582a61daa0decf2517ee38345f885c1037a215a0e7cbf707720b1424882ff060a0ea43a281ce83c32c945298439070a2fcc44386150fde1efc446877f03c2157c3ad8b9f14a62de4579887d15fa2be453c8125090e0dd2219c4ed086510e62b38bf1070a2fcc5fa81c512562fbc1ec8b2503c628c45f9861514a62fdc38d8af305a6248c494898515fa2be444f8893172a2e7c1ba85270e7a285c22a81b3076219f424843859246155a0d3cbf30fd607520d2cbef14622c943ad83850872025c46081a7034a07aa229c681115e22f42df87dd127d112e1ee83e1202e40641e38fef0c4d11267ca8fa48777072c1dd44338dc606ca1dec9d713950eee5fa826505bd00167378bf50b7a001445d407b97ee0eb41d2807b09210e7605780a90b610c663638e30860f40440f89012859338c42ba8e32811f2fdc164844917ee2fc45f985050d1e096c5e383f117f629ac259808f169e2fbc3068a290ca20c343438751013e029c376873f033623a447542c9858a159c28583190739081e5fb83bb02561b220f7c7010b25073621d85cd0f61023e5fa8257005e0b7c31e403397e2112c22181cd1746297439681c717e613745f8844b09e200cc0e68ba303de2fd44958a5d088623343f887f30d1e081c5fb8b2517e203440478b7d17de297425d84c117f6197c2ea848b0ce9023e1648bef11d2023a164c43302ee0c1a103c4f1039a29745f88bf700662e8c0f78bf5119a1fc43f9892b17de0b14115851d0c5a1854164820706ee010c18340d197ee0b1406842c997ee11e440341ef94ba043c4a441cd89e224345f9844b17ee0b1439885670066114c26384d9164a2fc45be899f0d1e2fd4461824b17de18540e6815d02b21fa4174854303420e7436c8a330792111c15b821317f6239c4b0881e839b2fdc2b382c517e22fd44618bef118a1854115862d039a2fdc2b382c5133e2fc45fa88c317de1a3c5be8033164a12ec2608bfb1332197c245867501a10736103837700860c1a068c83501a204ae17f8490811f239c33a8697103d00ce221844b17e200cc5638ae30ae22b64047890d0ebe14745f9875d0eae1d7c5fb82c508ae112c30a8bf5038a230c5be8bef07d6267c316884d0592081c15b837700860bc417f853505d204dc1de84a117f6135c54c848b0a51023e5d1808f038e1cb2047c75d0ebe2fc45f98ba317ee0b1422984570886112c26384d911fe2fd40008785077a08c45fd843109760fac1648429086608f40c4817f09260bc404782ad012207ba019c44308962fc4244875f17ee0b145f8856702560ee428e81cd006504ae5f985670ebe2fdc1628bf10c2a2fd44618bef02560fac103862d06ee010c183448997462974244472d8e5a26545b1490d838a2fd2398c34b0e6121365f78bf709762fec3c283d903c51226244899516d104ae5fb8bf10896115c22985670eba0b142218c53097630742608bfb149604ac5d1889f027a20d406882ff05e513c65e384f0900f12ec260890d17f50de65fc880706f107f632b809d03f90e5e50983968cc70284053884c8bd302840528662850317a41404217842e0a020fbc5e903ed0e6610b81f684fb0e6413e4275873209d22f9c9fd0be525de4fe8f8292a727f47c041e983d22802138cea704e122b671e89fe825722b4095414982922fe2485c1c712151bb644c86ec811325e404441d18fde07422e4ca4f0b9118ae4b7862a91ab254c5fb4035806a2fda3a0c09d12ed1a8e2b888d48c8f02bc32345fb813a1a8a26dc25509b5154e05285fa8167007c05942458aa60912012ca33004a1d041f2428d87e60a32123c11f048d13c65f98bf10896110c2788a1317ea230c5f786511452282c496892f1746297444f42c982ba0b22278cba314ba2f1c5b484f1132900be0ae802e894304dc2508780927b00e407581b1009201c2284c93d0a111b0e7c986c29087071442147c397de03ac3e142198476210a07ac341076a1ad2025c04b01ea08624edcfa51f123e4a1fec3fd009f0b4402741d583aa2fca2d9c1c903961de207dc03d01f505562d98508809f055402749b186521242243c527142e26c21fec34d07f901660f5805903e50e5e1dd83970d910ff617483fd090d27164f482f08b733a342dc49b39f123e3a4d7cbef116605f24d1c1af05c50fb65f780ad07d9267e1a0822093332e34428453f838a095c29f4995892e10c24c3ca33074909e64838278930b24a44918bf307b222640ed847892fb195432c819492eb0ed415986b48b5718a42d5496b8f9e10ea33acbef07b2258447384d70ce9258638e85ae86b72fbc245835b092912ce5be8bc716d62fd43f987f111860c345f7409b9d063a14259809a883310642da49518b6e139c20c4943858a01e2462c3b90ace0714430877702ba0ba417e86b51189))) (q (ReplayFast.packedGroup 6 0x2c5c2f148bd974620fc6518b5e91771a04229895d1e99040e1eb81031f45073e49181ce89a325c452984d0900f2fec0cc8473100d20d62ed872e87f72fe432d8a13110e185441a83fa86a317645908350804b176c012894a91432fdc16788688d8f2fdc16786c68d431a84021c04317ed227e5fb82d50c7d1cde0ab873684ff09fc5f8489b90ba223614b82ec90272fe405480af05c625c42cc480d97de194451483da8fd72fdc16389448d77176c2ec86bb01b51e1604b8784845718b4443822a8f8307a40ee8e0c89d31fac2744485858e12121bcc80d06f1173616285cc861b25b4186432b814a0caa3a2c9350f81069663181a483fb02840fe46438fde204a13cc09d04f1112e3a28bee873b02c41ce429b895e0a6a217c971085d102e20581c90f010d265b38cbb16c1072e1a481ca85bb0b7432144098812112a228c97308a10df61be8f9a90f32fdc1d8863e90af158c167808e883b02840538ba3083906fe00e8019037d2136011801f037d067e09d819f0f6520ee4c8869a8a77125c5be853b17f2319c49b482397ee00f4411460394a626a22bcc6030af120d603589ec905b129c0144823864e199a40fc1af083d1aa63548bf0902f2e8c4e64813979205a2231cbef0712188c264445f88c630dc22f405b916a0efa023c05b008e07b2403c29308610df67ce838306f91ff647d894d12ba0bd23f1cbef0916066c31185728fc3010c177408797f6079404387df88e603f23e3c6fd0ad91f16376819a8f3f2fbc1e880570f3d1efe5fd83ef0d820daa315c3ef0ad60b6c31547b997f20ed4041836884f32c5c13c47a5895e1f6a076c2bf03fe03b23cbcbf1007e2fda0e5c08303951e365fb84a71275184e31e829d06ad18462998610850f184c0cc4285850e0a123c2ca2507551dae51283728ecf3e8c1eb474584ca03a2398c7b917e51cb62a389c4840723b45fd406980ba01a20fdcb7b0e5902ce05981fb04063012396c9830f490d7645288b50a4d05960c4835d02ca20b2371c13b03d51b2e30a8a130d39055673781548d9328c431189ce8c3f2fbc04a87968af3187c2bc41bf837e2fc2363cbf70762063a25cc6fd11a1075e25c81d68d2f0d0444b459f84ae1bf4347453d8a7a167a343ca11102519d6257874a8c5712a43a5462994660f44343461388e60a7423145ff87860e7a106c96d0419175615d81ea8ba30f8c2fa45cd87720ba4410431f853a0c8418f45c78c7606aa13aca4f04e9032e17180cb033512163b1848505e913c65be84f082d705ac2b5849c85b3099416c444594a611122e0c7ef107516f64b887de83f307e43b144b7a0020f1c25b459f8b3e301a23dc2bd08f516c65fa82650b1104be09781aa8b57205c808459d979e21045054593879e0e822c4cbf50a6604e40f5457597ea14cc3c645499cc21f8c131432b86561eaa074cbef01d222822a1c12f08da1c42278cb65198e2d82274cb8d0df618544438810898f2fbc07480e089673a3413840e381c60662255ca6b15d50f9e2ed83e6894321e443d8aea89272d6c5aa8aea89133d6c2f94487847a167222ec90113850236159808c88af0b8c3e7852688970b5c398443988de238213ecaf5079a1d74108420f84fa083a210c9c91956271a1f6c88713790cbe1978bf28067011401943e1920e28c43bd43dd81560fb2153cfa1054d0f165f788b3145611721c2c8471e890dbe7d182a68397072c2d6432f8c2a221c08a430586de0652150cdaf084236b214cc5d112ce1be213ac8e70f55081e13a8298810b3c945fb8681115e3d347a7832f0b7d0016002808483e31f143e38c0683c30b1441041cf94aa18aa019c1e1179200ca0dec1d30a0100ce0198bf1164a159c0e781bd17e2230c5fa41bd837a07145fa41bd97de28c411d851d0d1e12ac0d2875f04b6127c2ec866d037203ca095cf5b12a500ce01981c517e9040e7c485c2811f0d04046c3b1073d00ce0f08bc917e618545c68bf5006604ac5f78a3103c22c942b38bf1011a29ac1f8868f04b609542ec83890c52188c39c8ac515c6234c23c84e502121eb437d835b0992040c408894d0cf226e422a408d806604ac5f98615171a2fd42998bef14620784592856717e22d5c5e08bbb16920e141ec808d186a0c1412a862d03e61dfc4c285a5032a1b2c3c184e90b8e1be2046c1e10ace408c019812b17de36645fa8e6f0fc2395c2db8e0d1b0a09bc2a58919115a398c73b8f391e4a07740f48e671cfa152448b8271108a3d145f98e9911ee002c2f381f70bda17cc1318f2d1e822f1c7d683d916922d5c2998a310ee2154470f8589200206f41a086371fde3e2438585f50bd6023405b80ad0289023672b8bf31e723c947068453011e25dc7bf8f931f1e3e947d0883307ae1f5c7fa9009200a184c80e808d09fe0a941e2827505320f741f090172022404c38c876703e21b84382889b054106f65f78bf31b321f8472b85b71c1a3614137854b123222b47318e771e723c940ee81e91cce39f42a4891704e221147a28e9911ee002c2f381f70bda17cc1318f2d1e820f642c490011c3e3eb43b885511ee626644a98453011e17dc7be86211f2a3e9c7d0883307ae0aa414190090c2602341528f890b8506961a5834d0ff904ae0f08bf117ea2f2446140d1812a1642047ce5717e63ce47928e0d037a16fc411893e811b) (q (ReplayFast.packedGroup 6 0x1fbc46540d597de072c2d6809517f207944b88b7d0b622c7c334871b053629a453382110bae1d0439d814304b60b7c09d81310f6612d406a82eb052e204a0a1c4c90962204c39385e104a103965f885b30596159c33f82c5163e0b4417483b9107a0b4c29188c30d1e2fbc12d89c30bb220140a18462816b1de416882e9058a16cc1dc80b5059e03945fd8a4b0ef2068416882e9058a0b4c1dc86690b9615c41d18a3307c20c745f785d703962fe45f981cf060902d62b380b481cb14c42b3877905a20ba416285b3077202d6169883d07c20c745f785db0eca16b404a80b501c914c63bc82d105d214c42178bf292df289407c453197f20a5428d87b88a5714ac2988762807700ec33343d787ae0b847d0495397de36643b8850c915f1d0c3ac81d28d930dec45e43bd8c460ef2320cbf9171a16622d8cbf50c8216c222bc9d503e2115a332c5b50f110d7e0ff835e878b2fbc33283c483a7074c3a188ad112206f22f2c6d51c4e22b470681bc89ef17943644217801616d42f38789042d0e4627b839082c31b540b048839eba254a429cf5d12ed17ce7ae85f2908f3d6c4bb45ed908e17b2422c8471e8d202e42285ec84e33a3c13842639d1e098a3e0c7c11cc91ae63e08e6683d307a473245b583d2399a005c1e9001509fe13f85b48b6f09fc2db454b84fe398a137c26f0a95177e13785de83a7074c2a54485890a2fda35bc6b70bb21ae4336437990160de2034c06917ed04de3f4813681a30034068483585a220d21fdc3fb17e5009602a80248a7714ec5fd40c394be030a410c2c510410276052809c8da715ac42940db81b62fba341c6d317ed0cae4c1868283fb027c0fe411182a20442050c0a1065509e604f827884eb25bc13a42038156080a1e2c3c517dd219614b88e88eab3c943aa46039792180a364c5e70d911f4611d8882842f1d8410b46c98d92085a3b6ca6b14a614923aacbf30eaa0e6474c81f71c1a07740f48e571cca1e2443281d30c86366a3aace0d03ba07a400585e71cae3992398c1a104211b560e985de8a8f0a442a34625812e1b5440641978976065a30fc907102d0d4652e876c826b1d544598350822304d4088459197e61854398450b9e723d0401543e997de0f441f440c392461eaa05fc0bf018503e606380f88a0f0e9428383a08a0b1414285839e87d32fbc02b861e809301241f44537810202441a181c30b2109ce29b827281d32fbc12b80e8882b25bc20a432b814e0dec19540c7818e252a1a7c211069d037e7188e33037e1f44247402b8c4a1a02013c0270056037a110c013001a0acc11045bf8d0222bc4cd85be90430ee4410499189b209ca221c443086d26165fc89710e9d0d5e14f835682cb062401b816492e70b3c2b1849c92d319f43ed420b8b76082a09bc6fd026e06224b3c2070ade083a479cdaf1b5a205436f88f2840702dc3c1406997f612ec5fc829504060ec443c82b300d1034637e80d0889f25c42e041eb889e07aa240cbf50a6612024aecbf9123e011222ec47908b92516317859e923f0a5c22345d590521752470c3b9058a247a447cbf9021e165a275ca5309d505d60a981751c3e38c449b488382be0faa364c7890ec10e4624b88e107221bba086c121021a1eca265c9d70d91130e26184cb1809207e5fd83ef08511aa635485b68f23220c4478c0688d71e445fd445f903e0df214ec29d08d6117a2f7ce6f1ced17b62f685ef13363d12077c0ef17dd1406137850086e7114423c837281b7015c1e880da800b001413147f992da1fe249bce270e8522fe4b884cc90b32e8c4b88b6a90a7057c0e88bf2905b092c12c8c0488f720b45fb437394620dcc23d44538a2a114a3c3cbfb0e02048c42c88530f0e161a45dce7b1d2120c645588bf180d114e45d84528f2f38c471987cd0fa6301a04ec09d17e6221c48886090e02160227acb1f106106c605480ab09e906ae3cb84c1126e2fda026c04d036206aa063c0c712a924ee01f89a4926f269c49a46f58aa21bd21d3cbf7058a0ec415982890c8a0e9c17d8490926b13043cb82ec8b072f3457e888f142a2dcc2c1490f96222be448745cb924a172a498c4c105d91a363468bee851f0a3c248492792660b8248bc11d085924365b88b950ddd0f162ec83c491ef23ac5f988ed87b20842475c4970a360d22350cbf7078200fc31c45298d4214a2474c4a7008a12722a7ca5d107d11c64938a25129503ce7198e311d063a14124885f0a9d034e079847101a6066a45dc99b0d0121ee7a088078d0222ec7a742d58492201a0b1c16305aa1cba31bc3410c6d201e3ee8bf5000624cc0cc468392e21a0c5fc41ed94be24b457a405380a6017c0f64593858a164a3c0cb1708f22bc232bc4bb17e118be0ae886081d7294c07542e1883e000c1be42b197e62df430a85a4835b195c0d68bf485272fec149846b01f906b632d8bf310f621d4317865302d62fec2b581ad05c221e20d6cbf705620d0c2b582b1056a0cfc0d6462f8cb6215c5fb41ad822e0d8c0af86fd0f0105ae31780eb96f60d22038c38b100d00e6167816a805b06c402480eb007200b40384197835a04740cb48e1892e13dc5b345cb979e19a21efc92507bd14763f4851c8417172c105484d909a1df2462ca5d162e2baa460c8d117e90aae15589688fc32fdc4a5895704160ca43f045e394ba) (ReplayFast.packedGroup 6 0x3e3a277c4ed09dd02de05b88f4843b08740cd46ffa04613fa0ffc1ff03f108a60168bf504aa0714114815317e108a62b382288d872df452e889910b119ce40e831c8cd3207429842d9a002406c80e901120261c64802847f05b118ee5ca844e825f18ec09781988cab3e242ee45958bee112413d85948a970b742a546538bee112429d46279f1e02ac27d461783a61d640b043d394621c541e944618c0e118222bc2dd08ad112e4a3844a8c271b0c04546058116081a2fcc3c707750e467fa83908bcf3c9440545dd86623e3c2f5831f0b2b180441982dd128e152e107844ba036112a29dc5eb1066128e300894708c30b7480d8457840e112e27f808a886f189c80c4283850618121f4c28320150eee3eb860487231f5c80543399f2a3e9a198cf930bf10c7e7c98fa68017002c2f342dda09a185a15fd04d0bb9022e826808a84ff15c41c8400d801a1652136c9d108ad07f63f6865283bf24841dd40e38caa20ea06dc2c5063d03065bd853a81770cfc3d240b7809209fa043c92903f9018e2b88876809303942a5404782a60132016c6430ce600b43098a5d0fde2f2420e84a3131609b42178bf9076a2e8c44b8bfb11d6263c5fb86ff052a0cc4334805d0f7211cc21b842d00c61de40608352805b2fd45f782650c262fec09c8bf1005a0c141f4844b09ba036c16e84730cd6118414e81df01c500b65f88bef17ea19cc5e487ef008e012449e8b1f012e021c016897106aa221c32988a901762472016c04717de2fc449e808717ea2c7c01687ef0c262fec5fc8197110e02dc5e4875b0eea1e3c43e40b78f4e1be2043c33917ed011e5fb86731792021c227882912e20c4c5f88bf502722fbc132861317f60ee401f84bb11161db40a9823b016e066415f80470191021e5fb86130fde2f245fa8bf1110e2fe41da8bef17f60a5401f84bb009e1ca41c58087099e04cc11d88270566032403087728e532fe4535866b11d60d0c3dc44cf86861ca201cc3ef099e00e2339cbf50ce62fc2471cb1f1229150e26e85428e87185448f416182c21d0a309c81917e219cc5fa42438976090a19ac47d156611fc19a415781561a02016c15704ca00b21ddca2506af24044ab415180ae2fd4132815103932fd409c83ba82a3184c5fa8357027214cc26e81510392171a1abc63d06ae0622099c1c107ea04ca417c2c5105d06465fb8bf1097609bc0c840bb8f4e02ea329c6530bf50a3e5fb83b1051d0cbe5be832e8b7316dc2dc48cb8526066201cc4a7007106460c88198915f15fc456c6e5040907e60fc82ac863b211c18e88528dcb36bc3728dac914f16ac2d88c0690cf1d6c58f871a8f870b2c01f84bb05160d4a07dc0fb17ed186e2b387c28407186c433419785a61a82015cf2f1e8200aa05bc23b007e065a011ce8504063a0a010c0230042151a055c0a901561b8200dc0b1016e1b8200cc0190036151a444cf250e7520663f7881889d72f242754687979e222457e868691473cb417e48a197ee00fc1e082950d4231544ce40bd899e100445040bb817a02ec43e48a182ae16b2448c47d05aa09822e3c0590b8d1f0e1f887c288332e8c46640d588320352431c09301cd114e49f84531ef916fe2df8f7c909b389c4574819979203aa155ce6f055500ee5fb82c5064e00ea40bc7ef179a07ea092cbf5024a080443147c38682146c1ff47bb802e00543bc808c8cd3228433488688f670d0c09b45438a860a1a3d2c2cb0c8901de434807709210cd63be83348f0b2fdc16280688e773cb41d142fd9e4a2fdc7a0887b0d0221342b440b5816a0bf2155c61905551c9e30c84188de314542df46e39e5a21ec7be43a3908a0e8a166c2cd093919a61698b1715d518d62bf82048093007400d8bef057e01222f7c7a517ed1266535875f09322baa2edc4bb17ed072e25881ca8afb12c4281cd850af910e672b8e610bdd07861a083b103c10f5e1c689330492151a19ac2d50a050b661eb8ff4855739dc06a413f97de2fd4049813e84870a5417b414d85b22fd209fc8a3103104f65f987ef0b2103e62808569127e3ce41c688f304c1031e1e183b1088d030e7978514814b030c5f780a5014e22c2061cbf717462fd412b81c50a66030c09f813d1642298c48180f90f0a1b8c548824317ea14cc12b81c5018604fc07c8785027a1b8c51289031642298c548814d014a031a121cbf908722fec54c896e81f32fd40e28533018604fc09e82970802298c48185630002029442b82cf17f2238c4738bfb018e1eec1a6817111d1031e1f08b2112960ebc06380f9066a205c37885db035e1c5c12189d1114e12d4548863502f60aaa21cc2970cae29d421c40c39312030a2f2c0950d7517862db8569102a0c6218fc4dd00ae0f4418f457d97de36642be81ca8b63404455890128b5b12bc4b9454791f22fda298c489063a17ca236cbf703320ab401d445b88da116a291c0e51c1900ee1dc803a88b704c422d4035852a0b4401a44b19c3e17921d1c12b11060c764cd8f40860b2fbc1e887c285bf2fdc190854684df2fdc190829105e1094612d88b30451072e706854a828708443ba40e584de1d0c45688910a01035672b80d4816b03945e480b481ab098c7378568816b03943ad8bf317e200fc07280b50ef216cc16582d105d21ba40d082cf058a0b4c1dc87ef01aa03944598bf301ca))))) (q (q (q (ReplayFast.packedGroup 6 0x674425863905960e6c25c41df8fca24042d1824d03bd0be67d682f91f5a3dd45fc82d310f2124479282b30bba0c0c1d242f984fa0ad45338a6904222b0479284d710960be42ee44079c3e03cc79783a307f2101c6c289191b3213e45f7877101e6408c5fb84bb17f20a541e38b1f146200242ec83d907623dd48008983124a1944792827d056a282c378821115822854425809b05f205e440444079f5a19547be8f250de10ad63f2890113860ad447142cd97de0f645fb83b116f6294c07581c70fe211e42038bef0bb22fd451882550272205429787e50f3224044c48389059a26ec5b444078e922fbc1ec80eb0fe211e40e38bf70ad6057c413815f0ad62fbc1ec80eb0fe211e40e38a5316f628c400489830ca21e945058b9504a228545f78651163e1764518838909be06c420389c10d121cf408388e312b615fa413c16304a220da3a4c7e5120226242a989c311c60ad616289b082c7057c25782cf0ad61d2420282db02c60ad240ac1530ad62302400c2970c611ef64bf84fc8f3f1d5c0f184790cc51d4e74c8bef0ee236646c2887b1cae16da157cf41055e21ea19ad01120261c6419a42af8d021e7c15740078946001c453474b858e19d218dcbfb09760e2a0b1c31b02c506fe7378e7717ea0aac47a8bf3037e1c1410246699e7219a230ccff50c3106ce39e8a2303651bde10581948dcb2a6458b8a4b0e690fa649988f486df20cc15483e90afa0dba307cba316f61c541bd86ee835306a430788ca8c6b366c4818e1f1c1a2fc46c281550dca03ca30cd005050515367d6883285070a0c37b43b3847a0ecc1f588270d4505567068d9b1b0a387c48181550a9912a625483ef0e95152e5e380ea896736145f78d990ee216da13bc331062e14ec2a886ea83a73e2442386b2815b39bc6c28e0d01ca398473b8bf517e223d400281d304ee02b431a42719b0a03947308e77096609c445785b685c33dd47c480192022404c38c875308fe06a417044618c320e321b7c83305521ef423085710a95026e7be83391f1e09ec30082dd041e022c27f901b128e0a9c1b78f9b1f3a170c4ee89df13ca026c1648260863315ac49541559b362fbc0df815481633614058402182561cec010801b09ce0aaa058c0b106320352209cbef04ae13740a98057082604e414e804d025d1d667378d8501ca366448c80490c2d1b867ba8f2d0e763d041fc87590ca90c5e4898f751e5a1cec18b4357963e176451883568b1b40047f8858d0aa2165220fc41f10010b8637082e10d023df43758f8f100320cc154883a8e2b1d5c4b046df851a04da0edc1db0329112e095844a862f3d0400c41d797f2149c18b414b87b2241437641418296050420740f3927e03cc28440b7876608f40eb40b181aa03cc70680b6815302a4058857e8c3300842734317862e165a0e5cd850a46072c30c83199b5e36b440a86df0631185e73b80048afb0f1c7f741038c42040a19cc9b306710fe67c4833086cf2fbc3b88d991b0a398430b857c859b0d9c38a840e802b12ec00a828b07f2011416643a985660ec41d4474d9002262c5af472f87620acc1d242db85b615ac1f246958ae22f1c34a405582a60b1402a872e82af000426b40198dea055c00c41d383a639846c28e7711ea098c011874c905f0f44417495392e220fa411c0c71045184e7d68555108e17dc2f586010c2523e60f4800a864f0c9c47c4951812a04da309c2dd041e3e24309493d85b603861e883e48097038402581988deb0c74359c3310a7615dc37a86ea867b1acc19e84d6924f0f241d046298c520e5a070cbef01e20382490cf250a29247e47d815b11c51da66c287689207387c6c28bf11c1a140427c48f9807a090a468cd8512a5225e010895089f3383427c487791e61aa23cfc0210036139a3b4cbef1b321dc4354472b9e721d844898889025623d4011877c8bc300ac7be457f97de066c311872b07110e0e00187e2860f405c7cd8f9d070627bc18343e99fea0fa43cf82dd040e1da404541558afe055225bcbfb1fe20f1c25b44f99b0a15a437985b70bc202c427c48559c1a16da22bc79308ad20ee3c984570f7a3fbc1e3846088af3fd41f4879f05b2115a21fcf7d0aed0b6680d843f05b120de0dc817c8a970a0c2a54827867e1fa240ecf2504c11f5e4d68bee8f3f0eec303843f2001128e800840d09451d3627c85b68def0afc80b87d68b1b3fc45fd9001078e163222fc2cf133d00661988f750aee14ec7be86eb0d02006422f46959f5a14ea2c6cf750bb915de7c483311f1e0ce429d42298d721e22016c229005a2fec5298b7b0dee2fc43a68348805b00b45fa825517e208ec0a9823303861d345fb858d0aee0a5408f8bf9130a1a542c846f7805a2fd412a8bf10ae21bda209cbef04ba1e7a1e7c8370ef107ae22681ea83f32fdc209851f03f20bd2139c3cf0ac209ca3f6c3e30bb919a61c28668806b00d45fb44b79fea406c25b82bf0faf14640458966889717dc34085eb0c023df416e844908951ee629b8198828f051c42a86e08cb319643fc4009973e00222eecf391f1217723d3c1c111a11e965e38983061d01f604b807c8ee7260c5e38a5d1179177679688891e820cc42ee87598bd63df4300868105ba0064055820f08be184a225c20f1066112a394c08b041d1c9601189268e2b20a4392445388a6) (q (ReplayFast.packedGroup 6 0x154c0028f7302f202544058f2d07c604fc31a8065108a0ab437882f5070e184a0c8ce991b0a177c04d8bef0ee2366429182170cca1d841288f25101625c41aa8a6709ae0f640f18211061a3eb40778bfb0c56408c5fb82c50aaa12ec73783c71fe22df42a884790882082c706826f0eb23cb4422848905fe2fdc2aa8e991b0a177c29182170cca1d84792880b091238340778bfb0c56408c1628e6f17ea0f1c7f8809b0aa2400412a813909ba054c0268e5703220814259801f127e0c9c28a8f7308950bfe70f88ef0ee240046c28f730896145428482f1923e139a128c09b17de25c41aa83d9061a03bc5fd862b17ee12ec5fa8b7d061e0d242668b9f172a071c36e825102f30f645fb82c516fa18544b8852f08f2078c252890111c6154c1948179056a0bc41e1885d008627441bb84ad0a2103be5f8809b12e218cc07786d312e218cc3f9835508f20bfa077c09b12e218cc4158b95173e1fcc0e3835501dd0cb679288a285ff25c431987f314a60cb217ccbf504ae054c17c425187620b14193829510f2124415983a505fe0bec22d40ef97de294c51881cf08f20cb446c84d70ad6057c57c8afd0e7a0944077432d8aae1f920c7cab3070505de17e8f7c82d722641ec816a80a704e402b854300a6218a04dcbf517ee2fe404d8bfb052a0f1c5f98ff1031e0ec47ba8e99200236142ef8bf11c1a039472b85b51cc21e2427b876102ee29ac1f783f307ea408c7378e771e4a202c1f1817f06d63eb419682d30ef2068415a8d9b015a1772196cfad1e4a12ec5fc829507623dd474c886905ea18fc397859f0bba0f2c1ea855b11ea1aac196845886d72c7c1d88925080e18fc166859f034202541c984b70fc905fe12b83b1058a00bc1938547059a1bf409885d50f4905de5fb809b17f62fc425d8bf91c1a2c7c0c78bf504ae0a541d88e9907160efc19380b702ee2fdc5fd84bb17f20a545f983b109be0ea20bbc48d05a60b2c16887230b3e04dc36e838f012a14dc15086bb08e61be41b584b5133a05fc0bb8232891b3eb48118d850bbe03942da8bf917ee395c3c487611e4a3dd427b880b07c62fec25d838b1cc20f1c7f8900110d20df47c485f50bd6180416e820f011613fc80d89471066171c3958e771cdd0ea64928983144a29a4533897d1416285458f8bfb17f20bb417a8069091a0a6424b8517092e249458f8299091a260c5128a0b142a1d741d481e28a2f110410883a99132038c30485790c9227040cd8b9f172a255428b8114816f2fec25d83b10ad60b3c13484830d8e057c44f80b7049e0fac1d4817f07961efa2a3c28d005e1ecc41743bf81362fe45fb8bfb17e212ec1c58e991b0a177c70680e50b6a395c3c4876109ee39845fa8295078e2fcc7f8818f07623dd48008e6f1cee3c9440583e3064e3ce439583f9077e408c2a383bf17f22fec25d838b064e2c7c1d8892515d61d7c3ae84df17f62fe403488eb03a222641c980010ed6179416645479f5a17ac32a86011efa0b74107808b09fe406c4a388330b8e0b4c16582d1026e068429b82b50a8e366c34080ad0e3d171e434837d13b5137e165840785a20e6c2cf43bf97f62fe416786d311d601a2193c4bb07620b141468683064e1ee4166c63f026d05867378d850bbe199445d88ad02c10a8625d8295076203ec43487410e621de213ec11f0181026e5f98bf1059a03ac7378bf50fe21fcc0e38b7b14a6408c0c78f751d3240046c285df12563c941df8e1f0a4608a410b876110160f8c04d8e991b0a0b3407583bf0a46294c70f8bf5031e071c4958b7b17ee0b141e887f712922e7c5ca80eb0fe21fcc5298b1f08f219dc203827d15fa0a8204dcf39163e11e43f286771226383413e8989120218c42808e5708722bf44a489c314f629bc0028021173e2e546cd86351fde404c79683f905421bc47c4809a896f1aec3b5447b8f920a3c35544079b0a294c2528e0d0a022fdc1628bf901d61fcc26088d517ea0ec434186ab15fa2be41e887f71eea177c10b8f2504521d8440583e31cde408c80087e5120218c43378e570872154c53d8a6f09ce15a447a82b51fde404c49f873b1e5a366c37883f91f12026a1dfc2cd14a603ac3f98f25031e2fd412b87f1038e2dec8118e9920022fdc6c285df02a63e2472b88f907320be479c852f163e11e4706875d0f361e640f1827d01ca0dec37c83bf0c6219bc3b58afd0cca10e43fd8a7b14de3eb43b088f51fde404c2f386690dc10be65fa8139058a0f4402b80db09ba1fdc26685c6859b063c5f980eb0da62fc2126c0eb17f5077e4c681de831f063c5f941df93061dba0c7cf891b0a36645f787710a462fe47ba8e992002177c5fa8e6f0cca085c3b08bf11c1a24643ac85ed07c60b345fd8ff1078e395c27c81df1b0a383448c8e6f17e236645fc8bf7059a395c27c8bfb09760a541e38ff11eea3a645f787710a46177c3328761042e1d642f683e31f120ec480082cf0072207c1f7862b1c3e3ce444480f300560fe47be83391f1e09ec300824d17f62c7c2ec83d917f22494328876b031e01a40f18441113223da126cfad1066251c25b879308f60df20efd023080e408c5fb8bf117f612ec5fc8295078e3fc458f85d907b20ec47ba900102660be45f8815317ee2fec25d8b1f0bb228c45fc83b113062494328827d141628540ef82111582) (ReplayFast.packedGroup 6 0x211410b85ed0a621cec2fb85eb17ee2f045dd8e6f17ea15c4800815f0e96100c72b885501f2387c07986f11efa112441989470c0e15447d680e720360afc103808b0a32405c8028ff50f263e247c740f980aa12e2077cbf7003a2f1c74c8d850bbe36645f787710a4619943b08e0d009224640df8f2d108a085c2f68531008e25c47d68bc1177639bc2aa8571200228c42ec80e703a61bc42848e311c661c1437987cd0fa610ec0a287e3172a0dd450b89590365039e5f785d9146240448098719031e02da071c2c508f502de5f785d91462404480985b10b561c642478ab3092a22ac29388a7142e257c0d940ad90721d2a023cbf3003a2f1c5f88e0d17de2fe47ba809b20463a646c285df1b321dc429186650ec2085c0248919037e17b41f18bf7003a15c45fa800f1fde0b147d68e6f200228c42ec8f251e5a1cec4228e570b6e02b428a893f01e61f2449982491c3e0a3c0cc84dd04aa04e402340ad87f23e2400c82e12022404c38c818e8137058c5fb400f858a08841d886df001e057401b800d07ca0c0412140578f260dba00ecbf317e200741ec8d9b01f23dcc04d861516fa03bc5fa805701c6039c58f80b720463c944b8835514ce05fc7d68e991b0a177c72b88f9073204bc3b081610159055644d8598825f36142ef86650a45007607c8f73013618545be80ef17ea015c07180e7163e02dc8118f2512e20d54533817f1f5a39bc74c8d850bbe05546cd812f02aa366c07c809b12e22df402b8b1f01ce08443a0815b06aa18540778bf501c602dc7b990231e4a299c0bf8fad17f60f1c7f88e99200236142ef81b51cae07a447c8399003a1d840bc80ac825f387c2918229042e1d84097816197f60f1c7f8900102f100767378bf51176058400e82d482f3179c3f6415581f2026c4b88b7d00ae2c7c07382110e82056c53381e306aa11e47b9861501de2fd407180b720463c940bf8fad1d3236142ef84d7041638343ee80e50cca085c3b085e707c639bc5fd83c71fe23a648008e570a92177207cc09b0c2a2df40778bf500ae038c0738b1f016e408c4b8835514ce05fc0aa83d91b36395c74c80f9015905560778bf71cae039c535831b013618545be8bf500ae038c58f80b7204625c41aa8a6702fe2fec74c84790422078c0aa8b1f0e8206745fb8295076212ec26b89c30882242417580bb096a14dc09b41559b3602b407c414d85a221e207ccd9b1e4a3ce474c8d850a4608a43b089130bbe03bc5fb8e5711f20e642f38e6f013640043348f2d1e8203e4429868110ee201a07ccfad17f60f1c7f885510bee17ac30082dd041e022c27f901b128e20cc7c486ea816f29ac5fb8bfb097625c42b582cf0da60c6405b815f11d2120c56f80150dde0a5c37e80c70b8a00dc00689b5136e0c2417740e781c6015c79c809b1cde2fd44b8835501de2fec1e38b7d1d322fdc6c285df069213f426681c70da611e44959023163e1f943c580011202383479289c31cae03946cd81e90f1213dc05687610bda19a41c28f2d01ce240c0a6809b1cde2fd40718bf701de25c45be84cd0692071c27e835500ae1b4c72b84790fca24044e18d9b17f600040738e1f1e4a3a640568f2d1b0a177c0f48e0d01ca1e243b08f39070a13dc2f6866904ae1e2c119862d0b461c8481183c71fe218542a8900106d626847d686a70fba0554285831d0b2a3dfc23080f8829b21ec7b9831d1efa16347d6847107261aec41a895081cf2fd409c804f029a04da071c0571e722fdc0778bfb0976026c7378bf512e20d541e38ff10aa23a648008d850bbe2fbc3b883d9061a28c429184791f5a199410b87610bce2c7c2ec870f123a242447d890109ae078c0ca86d10882082c0ce8e0d1e4a1f8c3ac89131e5a02bc3348753063a038c53580e716fa25c45fb856b059e057c36388e9052e26142e28685137215ca073d0230b2a3df47b983b1052a02ec17581370a6e11d2071cb7d0c2a25c45fb830f0a5e15744db856b02be0fbc36388650b31036e3f980e313762602029c3d101b6014a02bc17914ce29ac04d8bf503222fdc01780ef17f618ac8118e6f12e20d541e38ff10aa23a648008d850bbe015c6cd84131c3e148c11482170ec2039c0d086df1f123dcc0bf8fad1e4a202c1f185f50bd6180416e820f011613fc80d894710661bac097873a81cf3a646c2809b17ea03bc5fd817914d6015c20985231c3e08a43b085df042e366c0c8862b20462fdc737897106aa0f1c7f885512002084423c80e71f5a151c7b98f891e4a202c1f185f50bd6180416e820f011613fc80d894710661bac097873a82ff284c512892512fa282a097ce0d0a02072c30b40e7944a196202bc09b17ea06440bc8a6714d60f440778bfb0c56408c5fb82c5097625c41aa83c71fe22df42a88e99200236142ef83d9061a135c10881e308f23eb42a38f25088238347b9826f01ca199410b876110160f8c0298e1f0a023e242fa85eb0c020b74107808b09fe406c4a388330dd61cec17882aa80a72fd412b813909ba054c02b804d025e014c049871301ce071c02f882482f33a646c28bf701362df40c88349038e0be42918e1f04521d842ef821717ea24ac4b8830f172a2e7c26684fd005e095c0778bfb0c56408c16284bb1cde0d541e38ff10aa2400429781e31c1a00044808e57087214040bf81371e4a))) (q (ReplayFast.packedGroup 6 0x251c30385d9163e2f045dd8a310ae22b9c57282cf095e270c40288fb0ff6118c455807320360afc103808b0a32405c8028ff502063c9404d4053a0463c94029409b88c20982039c5b1114e25a44af803d091d01be7f78e991b0a177c6cc8bef0ee2148c2da8e0d0092265c3b080071eea2fc43ac88891cde00745fb8bc71f5a002c14085e707c62fe448c8f390ae2395c00684f920463c943718052804b0b2c16884b8801b2fc40a9801d17ee2f1c66483b117de0f642b88ac915ae2b9416784af0e6e08842028839001a067401b802512020654446846a80a70ce41fc90010aee0dbc19a8102800f00742b88e9920022fdc6c285df17ea001c5fd8ff117e60f1c5e38fad058a395c039894313ce03841e1898d17f23dcc2a8861516fa0adc1ce8bf11c1a00bc2cf862b01ca0b2403790231f12199410b8e6100a61d8470f850101aa17b41f185f50a761bac792873a80e7395c00e800717f62f1c7d683c71fe239bc2b88e99200236142ef85230cca085c73087611cee01cc2a8809b1ee62fc4706862b0966408c13185ed07c63e242fa853b0dd63c9439d409b800e2fdc00e8bfb178e2fd42b8800f17e101ce0038bf7003a2fec5e38bf50ae22fe40078bf080333cb439d83f90d6614ec37886eb0e4a24fa003cbf1003a15c45e38bf7058a001c07089430786279c4c68bf916f20e7442885511ee60edc0778fad199239bc5fa8e99200236142ef892b005e167c1648bf31cae071c0e180ad053e01bc47c88cd0e263e248118f2501c638341cc8e1f0a4608a42808761055615a44058f2d0e760f8c2fb86eb10660aa441d8f8f1efa1bc449f8e8306ca108c16a81d90ab201ca003cbf117e6006405b8f730aa23a646c285df1b322fbc3b885230cca1d8410b8007003a2f1c7d68e6f17ea15c480080551e4a383470f880b0eb20f8c796873b0bee026c7f7862b2046395c42a80f30de23df42248833055220ec7c48f8e813700642a880b71ee63a646c285df1b322fbc3b88523042e19943b08f2510160f8c00e857117ea2f1c0038e0d0eb21cec2fb8f2d00aa387c4b88b7910a23eb473790010bd6395c42a80f30de23df4224883302ae00745e38fad0032154405b8f731d3236142ef8d9917de1dc429182170cca1d84792880b07c615c45fa8bf7058a001c70687590e7617dc2f590011e5a39bc02a8e1f1cae215407986f11efa112441989470c0e03bc6648ae502be12bc3a583eb080618b411b823d01361a3c12c840d20360afc103808b0a32405c8028ff50f263e247c74157a046194c22b90112026037c4488620825f1bcc05482c881df0b141d68926813718545bc897117ee071c37e88cd0efe00dc26b8155136e198a02acbf704aa0154399868f038e026c37e40b780323a646c285df1b322fbc3b885230cca1d8410b800717ee00745e382c51f5a39bc5fa85550ae240041d8822107ca003c351859307660f247f7833f06b2011c3f48e1f0a060fac4688237037e2fcc72b840d0bda215470680f31e5e211429880b72046074c79286f0816f0b14257874b015a101401b800d06020bda04dc77f02ad00665f8801d178e2fe45fb82c5000e0ec4351833f0ae20f941e48f890b2608847ba8e991b0a177c6cc8bef0ee2148c3328761042e3eb47378bf52002003c1d987e91fde0fac11b8bf31cae10341b38e77008e387c3b482630bda0f8c706809b01e6408c79788450746248400c40478fd21e9c0b2400797e2001c00e8571178e2fdc162804701c2250c1e189e7131a2fe45bc8bf507a233245e08bbb125600bc3158bf3038e1bf430a88e5119a000417385a714ea29f44dd85910bf6224c0f1826d068e149c5788939036d001e7f78bf1003a15c45e38bf7058a011c07089430786279c4c68bf916f20e7442885511ee60edc5fa8257030a0f447d68cc917822eec74c90011b0a177c495802f05922fcc72b81c7038602b437e861511f223343898f8920460a7c03782e71e4a264470689d107320394332876110160f8c2fa85eb01c6387c28082ab016e1bac41980070d29038e26e85a8808f011c5f840b79e4a1cea026c7930c31011e023801d178e38340268bf30aa23a646c285df1b322fbc3b885230cca1d8410b8049123206fc2f68bf7003a15c45fa800f1ee60f8c792873b0bee3cb44b88b7910a239bc51885d9016e2fdc00e857117ea003c7928f730c56408c7d68e6f1d3240046c284dd02a6395c7c480f910aa1bac1f98833053a0aa441d82d508a502de70f815b016d01360268bf2816f00742b8862b204615447d69001089220cc154883b1f123e3a026cfef025e3c947f7801d178e2fdc2b880ef003a2f1c7d68fef008e2fdc7c48e991b0a177c6cc8bef0ee2148c33287611c1a012448c81bf1e4a3cb442282170bda14c42b882c504422f045dd8e6f17ea400426e82550272054c02a8e57009a2154056902301c624fc37880b70de903be70f80ef058a08840af84af0e9602b42028037001a0b6c18087da81df408c077412f9ee636146cc8bef0ee2383448c801d178e04bc81180470aa23a642ef85230cca1d8402481bf1e4a3cb442282170bda14c439d85f71f5a2f045dd85712002039c29d8f890dd5056e7be86f10a121c1437987e2825f00745e38fad008e154474c8d850bbe36645f787710a4619943b08e0d009224640df8f251e5a) (q (ReplayFast.packedGroup 6 0x1d842fa89130bd604ac3758833004a408c251804987aa097a012c4af08061cda006cbf7009e1eec2cf8bf480172fcc02985511d3236142ef8d9917de1dc429185b51c1a01244cb8761000e002c14085e7003a2fc43ac8669004a3dcc44485f700de408c00683c72002015c00e8571000e2fbc0298bf10aa23a646c285df1b321dc429185b51c1a01244cb876100160a042f387590cd200947b988890bee01bc8118e6f178e3eb479c90011e4a3cb43a98f7d089220cc154883b1f123e3a02bcff10d2a3e24375402580de408c00683c71d3236142ef8d9917de1dc429185b51c1a01244cb8761000e3ce400e857117e21d641c2800b0502179c3348e6f178e3eb480080251c3e026c0038bef003a15c40298bf117ee003425d83b1052a01cc0128e1f00de408c74c8d850bbe36643b885230b6a383402489970ec23ce43ac838500160a042f38669163e39bc5fa83d9178e3eb46648bc11776154480081cf03c63c9479680ab055e3dfc7c4831d08923e3c2fa805681373fc472b890301e63cbc0158f890de901ce58f85d9146223ec3fe82d30e1d00960038bef003a15c40298bf117ee01bc811800d078e3a646c285df1b321dc429185b51c1a01244cb87611e721d641c2800b0502179c3348e6f17ea0f645e38551123240040a98133004a395c11084b31f1217d40398b1f0bb212ec1d88a31052a1ff44b881cf0c7e0b3417a82b30cd602ec1518909125222dc1de87c480e73fc434a86eb0ce600ac49f8023065901be006800717de00742b8805312e22fc458f85d916fa18546648bc1177628c45fb8ae715ca0b3c0af803907de270c4a7806f11d223ec4808463052e22ac06385c513aa26dc33e88ff0cce1934220400d9d3236142ef8d9917de1dc429185b51c1a01244cb8761000e3ce400e857100a62fc43ac838500160a042f38669163e39bc5fa8b7d07b233245e08bbb20022fec7f781cf03c63c947968753063a003405b800d1c3e00745f7805312e22fc45e38fad1fde154474c8d850bbe36643b885230b6a383402489970ec2001c00582810bce1d643348cc917f6073c7928f2d1e720e147378753063a17dc2f583d903c62c7c2ec8b7d17822eec518900115922b94272894f08c61fec4558e57120603cc04d8f7f089220cc4a380e11fde400400e8bef00a62fc45e38fad1c1a1dc474c87591992001c5fd81cf1e4a3cb46c285df1b32148c2da8049132e1d8479c83851cde1d4c18e8551163e2df451885d9159213941ec81e3001a2b944a784631cae2f045dd87fb1c3e240c079809b1efe1124419894711562fdc25782cf00160a042f386690bee17ac0398f89015903867b986210f260b647fa90050506404c38c88a7142e150427740b7a04603540558f7f178e3eb42a885f70bd615c4224883310763e247c740ab9c3e38345f88bef0ee2366479c8e991b0a02ac0e388cd1cae2e5448180b70f2e03cc3d7838c8157387c5f785d914621dc46cc8e991b0a04bc284838d1e9a3d3c05587af12ca118c2bf88ab021a046c29383750a79035658f85d91462139447d8ac50e1d02b680d804d9f1e0132006cbef003a15c40298bf11c1a1dc474c8759000e2fec0e78f251e5a36142ef8d990a4616d402489970ec23ce41c28e6f17ea1d4c18e8fef00160a042f386690c2a0f645e38fad17822eec2a8900117ee054c12a80ad01ce03545fd801d17de15c40298bf11776001c5e081cf02a62fd412a80ad01ce39bc70687711d321d647928f2d1b0a177c6cc85230b6a01244cb87611e720e143a9831d1fde002c14085e70cd22f1c7d69001001a408c7c486b281ab3dcc7be865320460b3c25788150e6e071c0e188390e6606740ed40b79e7214241eb881c815b185432684d712161ccc0ea400d97ee00e4006405397e636142ef8d9917de1dc429185b51c1a01244cb800b1d321d8414080070bce3dd41f18bf912322fc479c801d0ae240045e38fad0eb239bc444805317f63fc41e38e5709f202b40298bfb078e3fc46c285df1b322fbc3b885230b6a3834024899700163a643b08281000e179c7ba83e317e21d6400e8bf7178e3eb479c8571200200e48118f891e4a0c5a056ce1f00de03cc811802b087d014e6c285df1b322fbc3b885230b6a3834024899700163a643b08281000e179c7ba83e317f22fc43ac888907f239bc00e8bc71f5a2f045dd89191e7215c48008053015a2fdc5fc8053052a36142ef8d9917de1dc429185b51c1a01244cb800b1d321d8414080070bce3dd41f18bf10eb222241fc8e6f17ea176458f801d178e3eb41d883d914623ce42b8900102a600e40999023004a3c940a6849104423e2479682b3097219ac3a980010c8a0a8c7be890912520ce47c788b70dda107a056ce1f00de408c7928f2d0ea63df419c836f0206395c27c80f3071a3d3c00d87fb013501be5fb8bf517de2f1c1d8857115ca0b3c1f789c30442242405d82cc80a73a646c285df1b322fbc3b885230b6a383402489970ec2001c7ba8bf10eb22224737801d17ee2f1c7d6800b0502179c1f189191e7215c47f7806f1c3e395c27c80f300563df4029801d17ee2fc45e38fad1b0a177c6cc8bef0ee2148c2da8e0d0092265c0058e990ec20a0400385e71eea0f8c5fc875911120fe47f785eb20023ce40378e1f1cde246472b84f901e600ac7be83391066) (ReplayFast.packedGroup 6 0x7141cb89910056001c00e8bf70eb60b1401483d117f20e5c5c68615110e196c4b686cb0d0e26040358851073a066c38081a7013a12f44208129003100ae4f38079123606141a6834b05d20edc12088430c7a1fa40898611090208dc205809304ce060424d81988053100433a401d8ace001a00cc3470e35004e3ad8791025900365b68b9516d1001e5f98007001a004c40c8bfb0ae22fe4227882912e20c4c31d8355044a087c00c88870c8629ac5fa8bf916fa18544b887f5027e2fc45fb82ad058a1e3c25d888b0e5a1db414b8823033100665f88b1f110e1fbc3c7875b10fa22943218bef10522fd45fc8b7d0c2a25c45fb84bb0dba222c026876d03421a6c3bc8097137626fc4e08065111e171442e8a1714320a5c01483748027004c5f840158622283c505401397ee001c40c8bfb001a1fbc443875b0c862fbc5fa85710976005458f801914d61e3c534831b10fa089436e814d05420acc0d4801317f60a5416587790a6e007406840138026185431d813d065e0ac4149824704060492009cbf7002a2c7c003881917f600342b8801300322fd411286dd052a12ec53582a1076205341598f7506360df4792802b1f5a15842ad8f391b0a177c72b88f920460f1c3218d9b17de3fc4737900100f63e2470680e50cca39840fb82711cee179c0bc891307c617d42f5860105ba083c04584ff2036251c41986eb02560cdc47984590b7100ae53588190ae2173c1cd83a8803320645fd84bb07620a543ad87ef0aba0d244758b7d018223c4034814d022e19ac1598545010201dc1b84015800e20645fd8bf517ee0054535831b064d0056003881917ee004c3218bef17ea2fec2e58546802715ac006c00d000e221c3f78bf710322f245fd86430eb600ac5fb800710322fc43f7800d17922fec3ad8015003229ac1d88943163e12ec14a888717ea05343dd813700260d0c29b80d105420072015cbf912e218545be8355089e18ec43f880317ea1c4c5cf878f04ae21f4452802b17e212ec445876d00a6095c5fb894307a21fd41e1804b0d39014e58f804d0d36025c4dd89c1137e223c2e2885d142e286414b8c07085200a416982cf02de0eba014c2f5005214a44b28199129a03c41f3404d963e2e7c5fc897117ee084423c85d708821d04024888f02aa2864167816c809326d44db894a80572fe45be861512e2284c4c080db136a167200ec1e50fbd006625d83490aba030408b8024802b001c40c8bf10fde260c48687ef0eb60fb445288b517ea196c4c18bf717f612ec14a8bc90762173c4928a25163e282c0a68a15002a29ac18d832707520b3c165816d026e1d04398401597f623ac2ae85cb07de01a2006c0070c862fba003c00717e5002e50b8374800f2fc40058007003a15c474c900117ee36142ef8cc9178e3eb429185b500320f1c5fa892b03821c8c72b81c709ee1e2473087610bce00945fc8f730aa225c45be88cd07c639bc73b8f890bea00ac6c2800d0a46177c2da8e99000e00742b8800b17ea395c27b87890ec2179c5fb8bc7003224ac0e08723004a3dcc1f18bf90aa22df44b881c71f1217d47308e6f1cee1c4c0c28e1f1f5a3ce48008f251c1a244c280800500423cb43758f4110660aa40248bf916fa24ac0e38bf70e46070425d815f07de093c1f5801511d21274316823d0b3e0a5c148842b084e130c15880310b8a08043ec4049a04620ec7c78f7d05fa008c042402b9fe200ac5fc892b17ee1c8c25d8ae502be0fbc474849d052e0a2c2e2859f136e26d441a86708057408c29d86eb111223d44998f250e55009643c808c803336142ef800d0a4616d470f800b000e00745e38fad1e7215c474c900117ee2fec7f78b7b17ea24ac3918e57030a13dc3c48e610ec2179c00c85510c2a39bc7068e770a02001433480251d3236142ef800d0a4616d4003801d0ae2002c5fb8bf51cae1e243b08f390032387c4958e0d0a0239847378e77000a0e1427b85e70cd22f1c39181850382095c7f78fad20020ec404683e5073e057401b858f1f120f541ac824f045a035c11e8635081a3cbc015831d0d66408c25782ec804b3dcc4448f250bee3cb42f58f890dd620cc0129001128e24ac0e38e5704ae3a64134815f049e08b4316823d022a103417e901b1efa0132012d02304ee20ec38c81771f1d00666c2800d0a46177c2da8e99000e00742b8800b17ee2fec5fa8e5709ee1e243b085e71cc22f1c4958723030a071c0e0825716f63fbc70f8fad163e33248008bf91eea0ec4046825307ca0f8c1cf815d106a00dc2c78f8907aa2634127822d01ae03345b1823d1b3636b4737840d0a1a02c4354888907f217ac00c8bc71f5a2f045dd8f3915ca1be44a588fb136e1fec7ce893f0dd600ac4198f7d128e02b200cd0231e4a0062006c00b000e00745e38cc90ae22fdc12e8153009e08b43478733049e074411e800d09762fd42cf87230f760a2c1f9818517f2043c4b886150b2223343898115004a2fe430a8971163e2fdc53e8851018e171440982f5033626dc4da88b6804b03f402486c0801b36142ef8007003a15c40058e5711f207a40a9825d045a08f40e8824f0e661a3c5fb804f178e3eb46648bc117763ce474c8bfb1fde2dec0068bf91ee6154430a82b1119a3c9408a8bf510522e5470683990b3e1c8c0a380e5030a17c43c48f8907c6)))) (q (q (ReplayFast.packedGroup 6 0x65f9800717ea00743ad81c50ace00a45fd861b17f22df43ae8757057a18545f8800317de28c42ec80330ebe2c7c5fb83d903c6025423c800106ae24042a982c501f20ca4035822b0922041c1e18148803b001c2b38bf1000e000c5f78bf517e600a45fd861b17f207144b88b7d0c2a2c7c51885d917ee190c1ec8009011200cc00e806b0d1e095426d84f50cda0b4c491892908f2226408085910c5a227444981a504da1b642cb401d89760fc4299808500d61a3c0778255049613d409d871108ce11a436082130039024e5fa8bef038a2c7c51885d911a6270c40288fb00d60e242318097013101ae12d88b30d1d00a65f88b1f00062fbc51885d917e6001c5fa864307b22dec0e28567005200cc04a809317f218544b881cf10a2026c0498bf9039e001c4b88bf30c2a000c5f783d90052025452980090c862c7c2ec87010dda027c32689290da214bc1e68bbb16ae01ac57c8109023622ac11f85270d22115204dc19b013a096c12a83890362138437387f10df625344dc88110cf21152049c00317de2fcc1ec8029012a17645188bf10c862fd400381c50ace00cc58f80930712025c04d88d30cd902765f78bf50c860714347409b97ea071404cc2550b1102563ab845d03c5024e0018bef000e2fcc321856717ea2fc40e2825b0d1d015658f8929088224c41e64033815e02a2014c00700062fbc5f986430ace2fd40e28b7b00120f645f88b1f01262fe430a8971039e022442881e300660254326805509ae1bb444c868f0df622e40cd87cf0f9600a4408889d0cf2075a04ac00317de2fcc1ec809317f2073c0f18b7b000e25c44288bf5038a28c42ec85330132000c5f78bf307b2024c5fc81cf03c625c430a8bf7058a294c5bd80090c862fc458f85d90dda027c49484410a5e0f345dd806b15f21304084809502a902663f1835b0916096c1ed84e30b5e11e437b40959156149a049ca5300062fbc5f983d917e22fdc1d88093178e249415a88010fc900ce0018bef17e6024c0038bf912e22fc430a8b7b07b22fdc1628bf50a66275c1ce8813012a217414b88e709ae124401981e30a0a0e5c2d782fb0d7d02560038bf912e22fdc162800317de188c36689d707b6217451985068127001c2b38bf7058a267a039cbf50ace071412d868e80d72fd400381c504aa159c3478bf080b301cc03d8059040e01ac80b857d086d023e5fc89d302821712043c05900d6081a042c4d904b209ca040c4b10daa213203dd01d0dfd01e680d86fe80e73fdc802406f9e5e2112035d0230a7101a681182dc80b3408c13540578be60cc2029c4890be9005e357833c8023004400b83a6805f1594017404f8ace0782026c14d17ed012e0e086dc801328d4004403d8f862fda00ac0110f75004e3b084f70bcd000e0038003009a10045fa85330096004c5fd81c50c6d004e0038bf5009607145f8892b0096001c0018bf7009a215c5fa8bf102be02645e38bf314a624942c1875b110e1fbc1ef89bd15f222d44528983007a0054009404d800e2fd4001804f17ea012c001800717ee294c0298a53038a172c0264053811e0b4c2d987750099013e30d8bfa809b24ac5f8404b8ace001a01ecb6d172a2daa018c0df0ad20cd2017c4010e9500ae11580ce8053274450f8a170865007642784868033057c2d64003800e159c5fa8007000607144958bf08007000c5f9400b857a157c305400397ea001c0e2800717ea002c132857517f2162404b81fd00062fe40e78b8d110e25c43f7885109d2065404387830561000e5fb8bf100162fec5fa800707fa0724088877907e2013c0c48285027214cc132805909760a2c2148199007a000c5fc861512e21fbc5be832f05c60552005cbf5000e07145f88bf3110e2fe4017800b000e2fd42998bfb07e22df400c82b117ee007416784bb111614944b8825702be00c4474828b005500765f98bf90c2a1d6c017800b000e2fd42998bfb07e22df400c8bc917ee12ec4458525110e25c458f85910562095c01480a3014e29a4080855d006200ac1a5801d0db221c44f980bf10b500c65fc861517ea02541a681f50db2080400189f280532fd40058bfb0dba2fe42e78bf7000e095c5f9888700320ac419783f10976222c2928533005e2df44b8802917921d6c5fa800717ee068404a834d08f214bc0fa853502862d3442f8a33010e1a7a014c02b0ef200041a5802880572fd409b87e905a200c410087a9104a04c40c940198fde2fca005c01917f2073c5f98b8d0eb6221c0158971179213ac268886715fa2be449484e9032a157c34d887d1376229400587d480571fbc5f94019805e2fe4003840112e22fdc2578019059e2fcc3f78bf9039e2e343ad8615110e2f24268815f093a01144ae829714321904274832f0abe00ac43e402f8ace001a015c2e306ba26d44db88848053157c00ec88717f218542d2858107f617fc1bc401997e2001c5fb802b000e2fdc00e8019179e0f441628bbf178a2fd43ad8bf9005e279c1cb891b17e60d341a58029026e2fea015c04f02a100a64438bf90c2a069c5c68455088e27544e888e70abe1a64035858b13e61c040f8886f113212f405c810b0f6d006600e800717ea2fe45fb82c500322fec5f9802f038a1b745be897105d2279c3f783fa80330f445fb82c5003a001c5fa853317f22fcc5c6802f04ae) (q (ReplayFast.packedGroup 6 0x3e5fb80290006001c5fa800f17e100a60318029000e000c5fa801f04aa2fc4020805517dd01065fb84bb000229742b888bd13120d144b88907162e0a545d183b117ea09e41bd889902d6068c13f836900ba0dc402382d30e461de4439804101f607ac038404790d201dc23989168053000c0038bf717ea2fc4026807300de2fba001c06300062fec2b880eb16f600045d18a5d129226243f8898b08f21f9a001cbf717e2007c5fa80630006001c162822100520cfc0234029800e2fdc1d886b480072fc45fd8b7b00022e8c52e8bf5000e000c1a28b63038e1fc43f9892b08f20f845f7400397ea2fc45fd8001000e2fdc1d88029107a01cc5f7827907b2000a039c0150b3d018e5fb800706820ec42b386b5000e2fd430d800117f62fd45f881c50ace24ac5f78279000e0d045fb83b1107a0f64001c7150005014e0008b1917ee241c23c89150cae236a00fc00117ea2fc400f877300a6230c5f740538002007c3b98bf117ea230c00f8bf1000e00045fa877300a600045e3835107b2260c5d18a5d145219443b98b1903f61c5444c8841120a02840f685e9041229bc54880730e2e1e5424a40538c362fea00fcbf117ea0214029800717ee2fc40008b190c96193420d8063058a021c2b385610ab615c445e86c90fee1d5c38a83c90536007c5fd4087800e2fdc0298063058a0ec45f8839f07420d14519864d0c96000458c8907060617641d586b109aa154c248408597de015600088c314ba2c640038bf7004a15c445e89891316078c297829b00a90096461800117ee0054495859f038e0704391819d0c1e00945fd40638c9a0004325841b17ee0ec458c83e1116202544838a310e3a231c3588315098a018c2b38361098201563f8834904fa0b02029c00717ee0ec45f880011632014c2b3857114ba22f44c4898b03c61f9c2ae829b010a0a540008ba314ba2c6423c80550e3a1c543f882c10e6a09fc08f846f0859021602985710002159c52e88bd131626240f18bfb0e2a14ba00fcbf707620a542488325009a2fd4000828d064e1bf400f813111e20e2c28f844d010a105c29081f8810b20b40f94053800e2fdc5fa8bf100a6003c03ccbf700de2fbc49581c10e460092037c00117ee0f8402282d3009a068c0464053800e2fdc1d8805312862fbc5188bf1000e2fdc1d8805312862fbc5fd82c507b2000438a8a4b16322fdc48385d908f224541948491052e028401581e30f0213043f0405397f62fc45fa800700022fdc0298001120e001c5f88bfb17ee0ec45fa8341118620f45f7877b04f2248c01540538e2a01145f780151256167c0e3819d0c1d011600083d9116100ae38a83d280530b441cf4023928e0eec01140179e721782003cbf1002e001c5f78bf916fa000452e80290ae2254a014ca5d17ea24ac0e38418802f2fc40038bef11862fd2003c00700021dcc5fc800716fa000452e80170ae2254a011c06900f21ca200bc0871f5a3a646c28e0d01ca177c3328761042e2fd45f88001000e29743b88f7317f22fdc00b80230e2e3e242a883d9174610640e387f1125622c43ac80291e4a15542f6806f018616fc39d80531f1e11243c982a7055202143728ff0805339bc7068e990051005e0048bf517e22fe40038b7d0002297458c80450c9a00ac50c895312e22e8c20c88ff038e1fc420a801713260b8c04987aa80570114326864b17ea2fc45fc800716fa000452e861512e2106415b81c70d1e0954015404597f225c45fa8bf117f2001c5be800114ba0f6441f8ba308322eec04781c70fe224ac0228a17013102161c885f900d2081c042808a8133000458c89070bb228c40a28479081e0d6c4ab89d512c620c204bc6eb0c0220cc0348947012d024e571896b00b1021e5fc897117f62fe40038b7d0002297430a80930132026c38b865f15322bf404e845513aa2744043409d97f600045be865f15fa2a6452e86470e2e285c4c98787010e2e4c424409980022fe41ec8bfb0e2a026426b409b87b22fec000871517f22e8c48381cf08f205143cf86f6813311e42e4409780f21812049ca5d17822e745b4408797f607c43c381ee800f001c5fa4085878e01e2003c567000d01165fc861505ca01ac1ee400780022e8c5fc8b7d12e20114326864b038a18545f8806b0d1e0954047800700550166035868f04aa1ec2015c06b00022e8c58c8615120e176451881450996187c26a892306ae028426489930ebe00aa022cbf917e2230c0e2861500022fdc1ec897116fa2e8c0478045058a01ac34783dd04aa001c17286290195001e0008ba314ba2c6438b800700021c5c1ec8b19120a27ac0a54007952204640918121097a001c3da40459746002452e8b1904f20f8445889070bb228c4491871d129a132c4e686c30dda1cd406984ed13aa2eec0bd870680332df40008a5d07b22f1c42c87f10619000e0018194800f1d7c115400388f21e8a000c001000e158c003800108022fdc001874b17e1000e003801917e6000c5f783d9012a024c5f840338e8a253200ccbf117e62fe45be861517ee000400380bd12e2158c2008bf500062fbc0e2802f00322c9402285d9052e1d3c2e28a1907b2002404a80590cf201ac0838033135501665f7809513a61764035810906b500ce17187cb04d900a649f8e57096500763b3870900b201ec1528307010d) (ReplayFast.packedGroup 6 0x19fc03581090071004e5fc8b7d12e21854377800702aa171416982970df20bac2798012802b28c40168b1f002a2f243f78b7d12e20d241aa85fd02f900565fc81970fae06b42fe84a080270474212400785c626ec062400597f62dec5298bf517e208ec40c862f17ee00143b98715174600dc4588bef0eca01cc0e3841917f100165f8802d17ea2fec40c87d110c2294c5fb8e0d03ba1d5479281590c5e3a645bd8fef1e7208ec70f900100261bcc3808719126e08a43b085e71226010c5f78d9b0eca06f40e387231cae1c9c002854b0d8a1c7c7d68f8917f23dcc4418551000d004e8008bf1005a2fd45fd88190fa221845fb803f1c1a0ee479281590c5e3a647f78e6f1e7208ec70f801520022fc45fa8bfb10321f444308a5317ee00fc70681dd1e4a05643178e9916f63fbc7378f39002e071c37e87230a960d2472b897b0d8a3eb43e08f8900da2fe47b983530aa203540ba82290d5a004c00d85d1000e1bac2f59011202620cc23f847d128e1df416a860711ea010200bc02d0bb22fc458f8bf517f620643e888610ebe38343aa8f2502b218bc74c8fef1e72387c495805900d6366425881bd04521d842f38913005e152c7d6801717f6294c5bd802d17e201ac01783491776002451885d910322c7c0c1801d00d628c42ec8b1f0566127c35281670afd00765fc8971119a185406a843b121a19040128a6f08ee0f3431189c10065005e809803917f23dcc2a880211f12001a00acbef1b361d942cf84b1003e06f40e387231cae08a435680050a960e844bd86c50ec2004c1c2871f1f5a3e241ea806d17f23dcc010801500ae0d4c2a8800704f620cc25f8031128e005c00e404390c21d7c5fb83b9163e1764084810d00d6161c2d08723052e24d2020c0690e3e081c27d808b1f1e237403d40078ba2001a01cc06b1462176458f82b3093e02a4336402f963e1fc43f980d908f206e2014ca29005100767c785c30c0e0072008c7f517ee0b1401d801108da2c943d082de805718341a740298ca21fe2012c6d70439008e80083c7004500661618bef007e08ec1e087e90106085431280c8802b3dcc5fc86eb063e189c21e40118fea0a1a001c97909e10006001856b005e2fcc000877317e200ac0018029002a24f45f78bf30c8600940148bf703ce000c0af83b1002a0b1c110829517ea00643c6863f0646235c1b184d300221e1437e851f04621212015c0290006005449e8bef17e600045fb8025052a0f6416383b10e2a014a012c003002a0004017802917e600943b9893c804b00a45fb83b1002a2fbc0008bf3005e2e8c5fd8a4d16f600dc0008b21120e2fec5fb8003058e1c5423c891506522fc424885ef052e010c0508173005500565fa8bf7004a000c00a803900810056014802f00022fcc3b98bf700060b3c1108a5d004a2e8c00a817103be07445b18bf70006129c00083ef08861272020c02f00022fcc3b980250052010403c8bf0804b2fec0128bf4806f1fcc4c58b62804b00bc5f9881900021dcc0148715008a2fbc0128bf0805f2fd45f88bf7005200dc027800317ee00a442b802f07ee0a5428d805d00062fdc0148857038a015202ec43100022c844838ba3124a260c4b78717154a29745484037806e000c0178bf7058e12a201bcbef0052000446983e0805f2fdc0018037005e2fc201bcbf517e2071401b8bfb00ab00045f988cf17de000440b892a806f00a4001845f17ed0066001856b17e6006401b877300010066001801902be2fc200cc0370032173c1bf8bf4803300dc5f7801917e500de0148bf300062fdc1678221006e215c00a817100c500de0148bf100de00dc5f7800100ba297402a40378006057c5fb82cf04420ec414a88e906c600dc121858f06020b6a02acbf7000612bc5fd802917ee2fcc0008b7d12a625c45d183b100060b3c02a8ae50cbe09d447f81730b761fac19d8359130d01be0008bef00ba2fcc52e84190fe2011202ec00317ee00a4167899e80ab000c0008ac90a9d00a6014805500ba2fca031c00114ba074420c405d97e22fe45be80011746000c369805c80ab2fc45fa8bf90052000c2b28bf3000210bc4a0402980aa2fec01480030ad62fdc16384a917e101565f88003005201542b78bef17e62b24572800117ee000c16384af17f22e3403184a90cbd018e0008bf904ea2e3430a83d912e21c540ca8173008616ec171815480ab2fe40008bf7000600a401785bc805300045f7800307c22b945f78bf917e600045d18b7d12e2297442c830f04f200a200bce571cde1ab479c8bf517e6001438f801680371d8402a401789f60ccc19b801b08b2005c27d8897127d0176000897114ba2d8a02ac88907d21caa014c0030002029444c401f81021ae2001cbf30052007c0018bf517f600043b985cf0c362fe2023c2950976269c31c40298006007c40b8000803f2fc40148003000210bc5fc8bf714ba2e8c3f78bc90d2e0ec440c8bfb112a0a5402e83710e9a107425d8bfb1792007c2f1404180022fbc3278bef026a26ba014c00117ee159c0018029133e0b4c3ad8bc9118900a60018001085e2fe200fc2d3008d001e2f580968007000400187730ace001a007c1ff03e5001e00f800100061dcc5f88bf504aa07143474003800e2fdc01482c500060a54000806314ba0ec45f88491001e15c445e83030fed))) (q (ReplayFast.packedGroup 6 0x14ba003c00717de2fe45f8823b0006159c2b58571001a2fec01e804d17ea00462678136801b206452980eb038e1fc43f98bf50f161b3a003cbf917e2000c2b38571000e22845fd80eb001a1fcc0f18c9d0fe2004414b84348023000c5298bf7077215ac2b881ab12462bd2006c0030ace2fc45fc800711422fec2b880eb0fe61fc4529856b0a5d001e5fc8bf7007e08ec1dc80030ad6159c2b88b1f000a2fec35084bb052a26740cb8395079e0684041809506da0324255838b00c1001652980eb0fe21fcc04a852e80072fd45f8823b000600141a5834d10862fbc3218006800b001400686b507722fda006c007001a1d6c3f783ec801b000c0028bf1000e22cc5f7879d17ea08ec29f81590b9a2fda003c011000e00345fa4007800600145f88bf9000e2fd2008cbf517e20014001800717f22df411d81c5045e096412d823912820cac00a8bf7077200fc162897b0c2a00445fd8245007a00ec33384bb0ec61474190852b0e8e0554289814f0dd206644ec841106bd00365f880050006001c0e28b7d035e0cac11d801517ee0ee401f82c5001a0ab4374851d0db21d3c2044011978e2fe45be8bef00222f1c3f887f3061900462688029140e27d439f8596800f03d411d83eb1282071400c8bf68007004440c8bfb000606bc003800517ea03a45f8801397ee0ee401f82c508c900465fa8005000e2fbc5f8879d000606bc07483050b3e0b5c5fb83b91275001e321800705a62fc40018bf504760fac0ac862f000a2fdc1dc803f002225d41d08bf916fa0c0c006400780062fd40038bf916fa2fc43178005065608ec5fb83b9007e0b1430a83d900260e845198017007a12ec37e874702aa08bc14b874f0d161a4c33d81730af61bb410889b90b45005e0038bf916fa00b45f8800317f61c04529804280272f1c014400d8cce12441778bfb052e13043808444800f2fc411d83eb02b218bc159800c8007000c002832b000e20645fd864317de0b4c0028bf117ee228425d88e117f21d1c4fa8b7d0e85001e001800717de00145f88bf711c224bc5e3892d113203ac5fd803d128a2fd2003cbf517ee0ee400182d317e2001401f8011074228cc470832b10c218bc0ac897517f22df430a8007007a12ec37e874702aa01ac00e400797ee00b40028bf100060ee401f801111c218bc430815912ea2fe430a8b7d0ebe0b4c1d08a330d6a0cac5fd800700061fc43f98478800f1bbc003862f17ee00fc1dc806b0dfa01b418182f2800f26ac181800709220a5c320401197ee24bc5e3892d113203ac5fd804700562fe2001cbf517e22fdc01f83b9000a000c008875b1792007c4c6860317f6011c5fc801706250046001800517ee0b145f8803f077221843178159002226341598bf916fa185400988e1074228cc0128bf717e221840ac862f00220acc5fc802d000a004c47083b9058a0e845198bef007e18545be898d0ebe1f44001802f17762c7c0048bf9079a130457c8155039a0b8a017ca5317de00245fc871b10562bb458884c115fa055429382e313761b6c47e402597f612ec3a3801d02a9007e3f7875b000a2fdc1dc83ed0d69007614b82e3088e19ec3a8401397e208ec43081590c5e00441598bc700261d944a281c7007a0932009cbc717f200a45f74011800a2fdc1dc88210d6a2fbc5e3800d00522fe2006c00517ee20845f783b900120cac35a8bc717e221843af87d111422fec5298013001a2bb448781c703562bf4144873d0a3a01f44064003800a2fdc1628bf1007e0ee411d801d0eb61fbc5e488b317de03a402888e1104226343018bfb008e00f45fc87c700060c4c2e0815f14d620a4008401d84b600145fb8bf107721f44430862f0d1e1d7c0e386fd007a2fec009806d03562c7c1e640138a961ad2002cbf517e2001400e834b069a1fa41a08bf9005a004c3ad8b1f0476210c0178bef124624a42ec858512220dcc080861516fa05a44368810803b00b424f801317e208ec002801d003e2fe40128bf5005f1d6c58f81c50a7e08d45f7825b0bb2161451889c308a21ce43eb80dd120203dc43a886b110204045be881a804b2fc40ae8159003a00145fa80b517ed007e0168013093e0ed441e801f17e208ec00280250a7e2fd2012c75b163e2fbc0128585138606b433084a10cba04141c0401f800a2fc40ac815d17ea02d45fb401d802600742e78bf8803b004c016875b093e2c7c1e2800517e208ec00e8bcf0eb62c7c0af84990e362fec28d83ff17e9007629f8bf48027004c5fa40158a1e0692009c00517e207143bb862f05d2127c016894117de01ac33f87d1163e124c3818bef0bb228c4336862301fe1082005c75b17de22cc00a4005803a2c7c0028bf10bb6004c1118bf5038e2fdc01e83b9007e1c8c37e86390e8e067441a8bf9052e18545fc8b7d1792007c4b8844f12460d542e289bb001500965f788b30fad007e5fc8b7d12e2113c0248154803b2fc45fa80050026070c430803d0fd1005e5e487ef0f1e2322009c67f000a2fc45fa823b00262fbc3b2856d002e057c016805b17922fd412b8b1f0342133c5fc8b7d12e2185431d844f115217543a089290bae0ae40cf80490f5a049c2cb8a1902d9005e01e821880272fdc321800517ea2fc4317892b005a2fc433f8b1f0bb201ac084802f097600fc1dc89ab1462004c3bb8b1f0bb2) (q (ReplayFast.packedGroup 5 0x1c5be8952800f001c5fc80030ace001452e856b0ae222f44c4898b0fce065c5f84007800615c42b58567000a2fec38a8b7b14ba2e8c01b86c90eba14ba002c00712e22fd45fb800517e200fc11d800700121d7c00684bb00ce004c00580e8801b000c2b3800917f6294c2b8861d000e1d740e7889880132fd40028bf10006003c5f780e90f3a002401e86fd0019002600380030ae2159c1aa856b17f6294c004400f800a2fc4003800b000615c42b3856b000e0d545fd8a530011002e11d8bf7077200fc30a88a100060b1425d8747052e237c3338323064a2df40aa8bf50ac2156c4ec800b003a06840e182110ba6003403f80910d1619ec06480b30d1a017c12d81f480172fdc01f86151142000c16284bb0e8e0a5c46f8b7d02aa2fd42b0855b0ae21ffc4a488bf038e26d44dd800b0d1619ec1ed400d97ee00fc1dc82c50cce12ec5fa823b0ac2156c009800d023a14b40dd818a801b2fd4156813100ce086c007400b97ee00fc1dc82c50cce0c9425d82df007a2fd411d879d04ae04dc15d81f500ca03b4009807f019100263de852e800b2fd40168bf104762fdc003803f0c2a000c2b38b7d0eaa3c942b5857112e200340018567000e25c45fa8bf10ad615c40028bfb001202540d0801d09f9002601680030ae2159c2b5800517f6001c4b88bf5163e2fc40048e99044a087c0058585089e200c15c801c801300b400185710ace15ac0028ff117f600242ec800712e20d547068bf5163e2fc430a8b7d0eaa3c940088bf117ea00b400185710ace15ac0028bfb009600f47f88a3100121764003897106aa15447c48e0d03ba2c7c5fb803f0eaa0ee47928e1f0fe6005448e84790a5e06742cd816f1696062447d870b0e1a0b24455893704521d84405801717ee0a5429b84751339005e7b985d10036006435b86bd1f5a0834407842080230d244868b6514d600445fd804b17ee12ec01e803f07720a5401a819705660e2c4ce86fd03121be437484b48023004412b801d0342070c15c891d08f213d41e680491156165c0c3816c80233dcc00489710aa23e2479c8e1f1b3212c40de82290ec2202c48985d10042006c3758e311c661bcc382827b0fa61f34172802306161532006cbef1b36095c00684b117f608a425d8011002e3dcc7d680191d32089c445818c803b00f409b819d11d9006e79c81dd126e08a43b089130aa23e246cc81bd00421bac13d8023106602247d640198aa23e247f88bfb1cde2fd43b0880b0ba217ac01188330dd6006c72b86ac802300f401a8010802f2c7c5fb803f07720e4c1cd8925098e1a84177807502aa009c14c89a3033100563f887f30422) (ReplayFast.packedGroup 0 0x5f980010006159c0028a5d0ae2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080000809000004090002000000000000080084000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080000809000004090002000000000000080084000000810000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080000809000004090002000000000000080084000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 86, 91, 103, 157, 172, 175, 182, 204, 207, 215, 235, 243] 0x8080000809000004090002000000000000080084000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
