import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16bed029c)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b617c2d84b) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15a2444688b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4778b1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca19431825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1422644b889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ba35469895)) (.fork (leaf 0xfe1dc39837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x10ea1b)) (.fork (leaf 0x1da2f45688d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x184f022aa)) (leaf 0x17a2d45689d)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d6394718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c434831) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ba2744d895) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021f43a83d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 53 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1776e72a2)) (leaf 0x1722d44c839)) (.fork (leaf 0x1ba1742d81d) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2444788b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21bc3584f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f821) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1d432825) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1762744d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3646b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x4e01c)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2bb)) (leaf 0x2023045f8b9)) (.fork (leaf 0xd619431823) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d439865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d636c6588b)) (.fork (leaf 0xf21a433829) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23746d8cd)) (.fork (leaf 0x14624c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1646c1580)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x150870)) (leaf 0x1722dc54839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1822844f89d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ca35462845)) (.fork (leaf 0xd219422825) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ee1dc33857) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822c4568a9) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1578fe)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1e639c718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234467851)) (.fork (leaf 0x1e61dc39833) (leaf 0x12781e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722a453889) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b63346588b)) (.fork (leaf 0xf21a433865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ba2744681d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2022043f861) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17def42a6)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc217c2d857) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023846c8d1)) (.fork (leaf 0x16224447889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19231c62889)) (.fork (leaf 0xde1a433847) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x72064)) (.fork (leaf 0x1762d459893) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a632c61883)) (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635c698c3)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622b45588d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba3346288d)) (.fork (leaf 0xf61b435863) (leaf 0xce595242))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be27c4d897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1922a444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14f8ee)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b616c2984b) (leaf 0x20230440841))) (.fork (.fork (leaf 0x101133) (leaf 0x1141dd)) (.fork (leaf 0x19a2b44688b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d61ec3584b) (leaf 0x123896))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1b434865) (leaf 0xb4561234))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee39c63867)) (.fork (leaf 0x1b22644a889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfe1dc33857) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1568fc)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1a625449883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61d439863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e3346588b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021fc3d83f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1322240c809)) (.fork (leaf 0x1e62ec59893) (leaf 0x1606b9296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a6ed2a4)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba1542681d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023846f8dd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de33c6384f)) (.fork (leaf 0xfe1bc35867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c22844e821) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce35c638c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x17627c4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x5a034)) (.fork (leaf 0x16e2d459893) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd619c31843) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x117195) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc32855) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da374688cd)) (.fork (leaf 0xe21a432849) (leaf 0x121812))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4b81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15224444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x173ee02a0)) (leaf 0x1822e45a839)) (.fork (leaf 0xfa1742d855) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c6789f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3446788f)) (.fork (leaf 0x1da1b43584d) (leaf 0x124898))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1c22844f899) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1131c5)) (.fork (leaf 0x1ca1d436865) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e43a859) (leaf 0x12b826))) (.fork (.fork (leaf 0xb215422815) (leaf 0x5)) (.fork (leaf 0x1822c456831) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x2b3)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xce19431823) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1da39471865)) (.fork (leaf 0x16a25449815) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a233464851)) (.fork (leaf 0x1e61ec39833) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21a433849) (leaf 0xc8589310))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x2022043c841) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xba1540e815)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(start h 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1816fb2a8)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a224446889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1a433827) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62d459893) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca324628c3)) (.fork (leaf 0xea1b432863) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x10213d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e635c69893)) (.fork (leaf 0xf21dc33857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2b45588d) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba3344684d)) (.fork (leaf 0xde1ac3184b) (leaf 0x122894))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15623c45883) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xee19c1b827)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16ced229c)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15a2744688b) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1a432845) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de39c53867)) (.fork (leaf 0x1422644a889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1cc33837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x185703604)) (leaf 0x17a2d45683d)) (.fork (leaf 0xbe15c2781f) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e6394718c3)) (.fork (leaf 0x13625449883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b633c668cb)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2844e895) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be36c6989b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x18620c21803)) (.fork (leaf 0x1e62dc59833) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x152874)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc21742a81d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e27c4788b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21bc3384f) (leaf 0x12581a))) (.fork (.fork (leaf 0x10914b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227448821) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1d239464869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x5602c)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x2bf)) (leaf 0x2023045e8a1)) (.fork (leaf 0xe619431823) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44a815) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d439865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da374668cb)) (.fork (leaf 0x1d21a433849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da394668ad)) (.fork (leaf 0x17e2844f897) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18628c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(start h 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x172ede2a0)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21742d81d) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2744680d) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be3446788f)) (.fork (leaf 0xda1ac3284d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14227c4e821) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1ca1a432825) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c72869)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f47c881)) (.fork (leaf 0x1622b454831) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x18c7112ae)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe619c32863) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2744a893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e234467851)) (.fork (leaf 0x1e61ec39863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622a452889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b633c658c3)) (.fork (leaf 0xd219c32829) (leaf 0xc758730c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2022043e879) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x154878)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2b84f) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d639c728e3)) (.fork (leaf 0x14224446889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1ac2782f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a29451825) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d232463889)) (.fork (leaf 0xee1a433827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c64859)) (.fork (leaf 0xf61cc3583b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459833) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac31843) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16e27c4b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc39857) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xae15429843) (leaf 0x10d1f7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da3746688d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23746a89d)) (.fork (leaf 0x13623445883) (leaf 0x131832))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16fed829e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xda19426845))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2744888d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1de344678c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x14227c4e899) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1aa33462845)) (.fork (leaf 0xea1a432825) (leaf 0xb5563234))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b22844c889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x188f0a2ac)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x10aa13) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d639c718a3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61d439833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15229c52889) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11f88e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043f87d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x19222424809)) (.fork (leaf 0x1ea2e45a895) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x153876)) (leaf 0x1762cc5583b)) (.fork (leaf 0xfa1742a81d) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023846e8d1)) (.fork (leaf 0x12223c46889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de37c6784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11d80a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1101e9)) (.fork (leaf 0x17627c4d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1ec3983b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x6604c)) (.fork (leaf 0x16e2d459833) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19631461883)) (.fork (leaf 0x1c61ac33863) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16e2644b893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba3446684d)) (.fork (leaf 0xf21a432829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2dc53837) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x176ee62a2)) (leaf 0x1722d454839)) (.fork (leaf 0xba16c2681d) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c4f85f)) (.fork (leaf 0x10f18d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43284d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c48821) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x19e324638c3)) (.fork (leaf 0x1ca1b432845) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1762744d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e434859) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7)) (.fork (leaf 0x1622b448831) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2b7)) (leaf 0x118a2f)) (.fork (leaf 0xe61ac32863) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239462865)) (.fork (leaf 0x1aa2744c895) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d22c454889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0x120890))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3ac6686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14622c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(start h 3 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x15587a)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1a228448889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12689c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b234464889)) (.fork (leaf 0xee19c31827) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d638c5586b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021f43d875) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc59893) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1d239c53867)) (.fork (leaf 0x16e27c4b817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c69893)) (.fork (leaf 0xf21dc2b837) (leaf 0x129822))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e27c4781f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba3546685d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xde1ac1782b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16c6d129c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2444688b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec35863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca31461845)) (.fork (leaf 0xea1b434865) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1722644b889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1aa34c62895)) (.fork (leaf 0xee1cc33857) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe615429843) (leaf 0x110a1f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1857032aa)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfe17c2b84f) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d639471863)) (.fork (leaf 0x12e25449883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17a2844e895) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021f42e83d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x14620c11803)) (.fork (leaf 0x1e62dc59893) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1776e75cc)) (leaf 0x1f22e45a839)) (.fork (leaf 0xc21742a84d) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21bc3582f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2943283505a09c13025842) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422744c821) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23a472869)) (.fork (leaf 0x1b62744d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x4f01e)) (.fork (leaf 0x1101b1) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2bd)) (leaf 0x2023045f8b1)) (.fork (leaf 0xe619431843) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2744a815) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae35469893)) (.fork (leaf 0xf21d439855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d21e434867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4b88f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23746d89d)) (.fork (leaf 0x18624c41803) (leaf 0x130830))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xee15c1b817)) (.fork (leaf 0x17e2e45b837) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 101] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(start h 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1508f0)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc21742d855) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15a2744680d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1b435865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1ca1a432845) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e2744d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ee1dc33837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c4568a9) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x18bf102ae)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd619c32863) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16a2744a893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234467891)) (.fork (leaf 0xf61cc31853) (leaf 0x12789e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d22a453889) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d63346588b)) (.fork (leaf 0xd219c32849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2022043f841) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e6f52a6)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc217c2d84f) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a224447889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1de3ac718ab)) (.fork (leaf 0x17627c4d81b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b899)) (.fork (leaf 0xf61cc3585b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c619c31823) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x105175) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61b435863) (leaf 0xced96242))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17e27c4d88f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x11e23445883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x16f6d729e)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b61ec2d853) (leaf 0xba15426845))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2744888d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1be344678c7)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ca354668c5)) (.fork (leaf 0xea1a432845) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ce31c53867)) (.fork (leaf 0x1722844c889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1dc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1887092ac)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1a626c49883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61d439853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1101a7) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b6334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11f80e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2744a88d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1b634c6589b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x15222414809)) (.fork (leaf 0x1ea2d459895) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17aeee2a4)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ba1742a84d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023846f8d1)) (.fork (leaf 0x11018f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de37c6788f)) (.fork (leaf 0xde1ac3384f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x10e1e9)) (.fork (leaf 0x1b627c4d893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x5b036)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x18e31461883)) (.fork (leaf 0xd619c31823) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e2644b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b635469853)) (.fork (leaf 0xf21d432855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21a432849) (leaf 0x121892))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19224444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x151872)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xba16c2a81d) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b43284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227c4c821) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1181c5)) (.fork (leaf 0xda19422825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e2744d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43a839) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x85)) (.fork (leaf 0x1e22c456891) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2b5)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1c619c32863) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ca38c52865)) (.fork (leaf 0x16a2744c895) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1a233448851)) (.fork (leaf 0x1e61cc31833) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21a433829) (leaf 0x120810))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x12622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13a2540e815)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(start h 2 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x181efc2a8)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfe17c2d857) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ce394718a3)) (.fork (leaf 0x16228448889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde19c2782f) (leaf 0x12681c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d232462889)) (.fork (leaf 0xee1bc33863) (leaf 0x11e80c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d638c6586b)) (.fork (leaf 0x1422744d895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235464859)) (.fork (leaf 0x102a03) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc598a3) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1b432863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x10613d) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21dc33837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622b45288d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd214424809) (leaf 0x114a27)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba3546689d)) (.fork (leaf 0x15626c45883) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14f86e)) (leaf 0x1722dc5a899)) (.fork (leaf 0xf616c2984b) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19a2744688b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c4688b1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ca334648c5)) (.fork (leaf 0xda1a432825) (leaf 0x11a804))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1722644a889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1cc2b837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x15687c)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xfe17c2b81f) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e6394718a3)) (.fork (leaf 0x16625449883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c66851)) (.fork (leaf 0xea1cc31833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d633c668cb)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc4581300))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021fc3d85f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x12222408809)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1528f4)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfa1742a84d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19e27c4780f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21bc3382f) (leaf 0x12589a))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844e821) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1d239454869)) (.fork (leaf 0x1b62744d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12c828))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x5702e)) (.fork (leaf 0x16e2d4598a3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x63e)) (leaf 0x2023045c8a1)) (.fork (leaf 0xe61ac33863) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0x128820))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762b45588b) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1da3946686d)) (.fork (leaf 0x1be2844f897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(finish h)⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1736df2a0)) (leaf 0x1822e45a899)) (.fork (leaf 0xba16c2a84d) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2b44680d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b43584d) (leaf 0x124818))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1822844f899) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x10f1c5)) (.fork (leaf 0xea1b432825) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17627c4e89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x106a0b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023c460881)) (.fork (leaf 0x1822c456891) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xce19431843) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e63ac71863)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61ec39853) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21a433865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x2022043c871) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xde13c1780f)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1548f8)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1e639c728e3)) (.fork (leaf 0x16224446889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a232462889)) (.fork (leaf 0xd219c23827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23646b899)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1aa324628c3)) (.fork (leaf 0xe61ac31823) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1101f7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61b43582b) (leaf 0x122814))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23746689d)) (.fork (leaf 0x13623c45883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xde19c17827)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1706d929e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b616c2581b) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4e891) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca33462845)) (.fork (leaf 0x1ca1d434865) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3544a855)) (.fork (leaf 0xee19c2b837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023fc778bf)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x15787e)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1021842c821) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e639c718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c234467891)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1622a453889) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21a433865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2022043f879) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xba1340e80d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1538f6)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x2023846e8a1)) (.fork (leaf 0x14224447889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1de1bc35867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1101c7)) (.fork (leaf 0xee1bc34867) (leaf 0x11d88a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x6a054)) (.fork (leaf 0x1762d4598a3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a631461883)) (.fork (leaf 0xe619c31843) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c718a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19226444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf616c1d81b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x176ee65ca)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfa1742d81d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13e2444788b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e32c6388f)) (.fork (leaf 0x1da1b43284d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844f821) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ce324638c3)) (.fork (leaf 0xea19422825) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1e23a472869)) (.fork (leaf 0x1b62744d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b235c63857)) (.fork (leaf 0x1021e434839) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x87)) (.fork (leaf 0x1e22c456831) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2b9)) (leaf 0x2023045f8bd)) (.fork (leaf 0xd619431843) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d636c658c3)) (.fork (leaf 0xf21a433849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18622c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbe15c0f817)) (.fork (leaf 0x17e2e45b897) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1558fa)) (leaf 0x1822f45689d)) (.fork (leaf 0xfe17c2d84f) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2b452825) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d234464889)) (.fork (leaf 0x1ce19c23827) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17a2744d895) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021f43d83d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19a31461845)) (.fork (leaf 0x1ca19431845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c718a7)) (.fork (leaf 0x13225c4a889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e636c69853)) (.fork (leaf 0xfe1dc39857) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2b45288d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4778d1)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13a2444688b) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeb65d3819d0a5a0ac21acc31106b10eae0ce84c0874f1edc1cccb3f16490e5e11b872f0eca1caa1cac26d1806099a1c9c3e507c208ba1c6c1dd174d0e2e59c8aeb170d0e160048af916ba2e421c0cb3516a62caa1b8c81506d10dbe41e884317790db649a8c5f12710dae59f8b4307390da64a2893f0461070e2da82010386098a1b3c60f128a24021b2c4550abd0d8636c8ba086b726ac4d7823086b30c2c108435797561614055821286ab053c0a8822e869f0e441c78210869b2ebc4c981d3132d0d2e1c0837d04210d261c2838304210d1e1a98359045d0d1682b9066856b0ad47494343856a3a421a0c2b51d1d0cfe15a8e8c867b0ad4745427984f236ca19dc2791b610ce613c8dae866b09e46d6432d84f236aa144c2891b490cae1448da286530a246d043278512367a192c2891b390a3e1478d8886470a3c6c34313851e361217ec28f1b050bee1478d8085f3002c6bc42f7854e348217ac2a71a3d0bce1538d1c85e30a9c68d42ef852e33fa14fc29f19dd0bb614f8cec85430a8467042a98542337a146ccd105520a3466142db855232fa16ccb9f0c510b565cd861a83072e640c1409b9732026a023cb99008d01165cc804485a7274c63389d6859b2e8c05882c1888a050215fc9731422274215dc38b04210ae611a865712d2193215bc14517450ad674380011d110ace6c5873f1b190ac60ec8ba6855f2e8c0a08031028d0ab611a896712fe2ebc049808c85472e943c58c2d0f110a7667b8cf90537198c5d4428f9afa08dc6bf42899b32366c0cfc19f174d0a1e6da8db7050306fc5d342799b4e08f46d441359ad2359c69d8bf11a79002e0058d631aa5002e1568135054e348c1528d150546341414f8cf5050e0a04144828f053609e4005906520c63212005c00b192509e613c8ca085370a6c655428f851e32e2144c28919910a061408cd8850f0a746734135854e0a9414b829f054234dc69c8d251a4e34846888d131a0e34046778ce1026a0a341438cc1198632f46588129195d04d66688ccb026a2e8a156c2a7054a0a5c6a68d4f1a7634f41558d331a42344c67f8cf717b633e2155cd3d1a7634945f48d2685530aa46568233195d0aa61438cb0854f345c11c8d18854b0a5c1518d02852f0a941538297051a0a1c6698cd5199a33046618cbd1962049465742a78542338a152c29f19e10a8e15182a1053a3392151c29f19e50a8666d800319b90a7e674823519d50a76140829719ad0a061448281198d0a261478289196d0a3e14d828f19510a6e14d829d20c64184641429d8016324214dc279193d0a5e140828d19890a06144828119690a261478289194d0a3e147829720c2417c64042978016323a147c27919390a36140828719650a06144828119490a26144828d20be417463f428d80163232144c27919350a1e1408ca3050e0a2482d905918f50a260058c88850f09e464b428185020a1c82e905b18f90a1e0058c8a8503326413ccb9d1929002e5cc8c8680130024615800a84a30024614800a84970024613800a84870024612800a847f002460f800a800f0024604800a800b00145e68006847b00145e58006847300145e48006800700145e38006800300045e28002846f00045e18002846b00045e08002846700045df800284632e7c5cd8bb8845f2e745cc8bb6845b2e6c5cf8bb484232e645ce8bb2841f2e24005420d96fa002a105cb050015082657e800a840f28c400542059456002a0f7c8bf000d075e45e800683ab22ec00341d39172001a0e7c8b7000d072e4588006839321c400141c790de000a0e2c863001506ce42f800a83631d7c00341af8eba001a0d6c75b000d06ae3ac800683531d5c00341a78eaa001a0d2c74f000d068e3a6800683431a3c003419b8d1a001a0c6c68b000d0616344800683031a1c003417b8d0a001a0bcc649000505de31f800682eb18f400341738c76001a0b8c639000d05be31b800682db18d400341678c66001a09fc631000d04f63178006827718b400341398bf6000a09bc5f9000504ce2fb8002825317d400141258be6000a090c0070be20012087c0070bd20012086c0070bce0012085c0030bca000207fc0030bc6000207dc0030bc2000207cc0030bbe000207bc0030bba0002079c0030bb60002070c0090bb2002a06ac0090bae002a064c0090baa002a063c0090b9e002a062c5bf0011030e2cd800881830bf400240bf85f6001205ec2f9000902ee17b800481730bcc00240b785e2001205ac2b900010276158800081330a8c004408b85420022044c29f0011021e14e8008810b0a6c004408383660012040c1b1000901fe0d7800480fb06b4002407b8356001203cc1a9000901de0d3800480eb068c002407383420012038c179000101be0bb800080db0324002406b818e0012034c0c50009019e061800480cb0304002405d817e001202ac0bd0009014605d8004808702e400240418106000201ec07b000900ee03b8004807301cc002403580e20012019c06d000900c60358004805f01a4002402d806a0002015c033000100a60188000804f00bc000402580520002011c027000100860028025000d007e0028023000d00760028021000d006e002801f000d005e002801b000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x318c48042f38c2e2e92150c31305e635c409a8d731746354c6ab8d41054234940768d2685e70bcc6a94631850a09ba317cba90cc22cfc39f87d08c5b27a435282d2862f0c5c18e82108c53163c0ce82aa81cb03a407282108c4f2e8441b866106c118965d381b9032e0ac2311c9d118c6275a30fcba3052a016c0a0461b88c2084230cc0090b5e172a0a3c1471745184e5638c65157d171e2e38cce85e70bcc6ad4415882a40aa301c41520510a7614e8cfa8b33166468545ff975602c414a82128bfb2ea432f85fb9752201c3ea45f9975e1084445899a8bef38c44058e328beb2ea440287370fb117ce157822e8be3001411745ef9cda0a4c73545ed9c7e39047188e331c4a301470e45eb9df2251c77d45e985d2132a2f3c19d099117961688bae8bc72eac2c780a9042517865d5821b04261324028847680c7018c5d145df88b211ac5d885dd95aa151a2edcbaf072617665d78373082e0e922a9c3690aa608c20f0c1e1174d175e0cc8ba68bab2ce459a8bbc8ba72ec459f8b43175e0b4425245d1880a2ef459a8b288b9f2eac05885cd8b1e084a2e4c60911f9145e3b2876b04590a4e1498ba285f3080c100821085eb1db43b7822c85df2ec422e851509490aae29d8516854f08cc2fe42a5918e2b4c482429797522cf439987d0851f25a44b2822c85132e8c15b8bdf029509e61f183df1775048e77c83631df503d64ea8c6b13a1002e2e485cd04f20a2414f8d97051e0bd4177800b052e0a941538d791af60aac0918d271a4a35a46b38cf719f203d435d8ba0824733fc68982f91a4a359c683812317450be66908d0f1a3e34d46a48d531abd0bbe1778d2f05f204d46a242f585f204d417a8d491ac2002c6bd45cd850e37022e4cdc31ba10c8e1438dbe853f0c8c2e482f31ac20a7c17a8d4a8b9335dc1798d5b1aa50bce14f8d471a8a0aac150c28d1a550a7e14682ef1a610a3617985c90b9a0a7c15085c70519173614e8cfc8b93166468645c79746332c0318ccc800f39e40038e7a8b873acc0028eb48b833b044718ec28b7f2e8c7c384491f0916f67fe8add1ffd105620a902709f2409220ac415176116ee823825120910bde827800920a10bd61778d3505ee16641528d1085df0bd42dd829d05dd16ee2cc8d0e853b33dc5d48cf9053a025c5d045ab9d4e0bac752421384262eaa2d1c3c7045a23544e845a19762114c1da459f97522cf42cec73d0fa1166e1e38b228b33341c0598d0883bb359c6b487250e4608c20eccba703b201d40ee45938c2227bc209458b93de184446588fc8b032cf43d58b2a8af70b8c18b82bc8aa7221448241cb91fe241430781cb0461152e403880506d10b160008309058914964a48524858b0b1415e454997521cf45d48b3d108a1f5a2a3cac718d22b022a0c65b0fb514de3eb8ba88a631cf43eb4525929e08c228fcbb114ce3174534451d8a32205c0e9451b8f9e2ea228cc81b103e0da215dc3870575087610e8baa816f0f4405b83d68a2f0ba426045078f0e2e9227ccb4f175113de2888517177513d636d8ba089e7235c46e822c80c7018c5d3447789a61354117447588ee11d410844f192b2256c11844eb975e222c4f28967167613a64c98bae89c715a422e855e89bb298c5d844b385c2134c258c4cb17ee1312257ca0d142e2ef2251c97d0d6e2742250c7270e522ef2236c7990f3e2ef21e3c97d078d0fb6465822c804b25ec01240358336009646589d280470094011803507da11b40a4449f8d3e25f44e94415a04a409c20a8b41175d1266295849888172bd420543ed804a008c01a83ed09262e9a24ec8cd11f9126e6f48dfa89330ba41a84497975219845d7414982922e8a0cdc1c7039223f20c2cba1030a066c369440596ae10120f1cba703c62fdc1c6444f889e2e92249cba30516052a248cbab174a068c22787fe848740441219012891b0a0c1fd448b918a27621f3cf4b07ce3d32243c14b174502ce0598ba288f73c74799423f9f2608fc7ca445ba062116a0a2cba30516051223cc801175511ce47f893f07e60fa2236c025004600d41f68ba717460a2c0a241a5834a40ea22dc1a52071108e2118bae88a307540f788fa887f2e9441d845085af0b5c21f44518ed2069a21fc88f1761069e5d28787034e1e120ebc43f174906160c281d6889f06b40d4878283af075c11841a383462e9221fc1af03561e0a21ac76507ed10ce39c823087db2f7c5d141d787da075c47d442b974e078c5fb838c88470e8460783a287db06141f6441f974e14d41c644199fb6135c7ee4415a04a15bc813441391fa318447d424b936e2ef20d2d035049640da0d1c1a3034a1e0a205cadb118e2b221fbc97907ed101e4a18ae111fd10165b08bbc88071a7c36a43fd918a0f321fdc1f904c50fde4bb822c83c7078c5d343f3831a06a411841d39282250c5de419b83360da411881d311f50fc62548c0f09550fb60e9823087d72e8441d801887d32e943c188ff035a0da21eec4c7182a13221e6c9731422276a1e3c97b04590f164638ac284db092c2d04189851609b204fcba510761da41e2409b90f623f200ccba113de1a9436a400d97420a6c5d2800f001a2ea404d873f013e060c00c8188878b2e943088adb0f090f0e183830104210ef61188369114224e204bc0970cca2eba1dacbb1094a12b403e84d3045d)) (q (ReplayFast.packedGroup 6 0x1bee59e8b248df30a6c5d0421d9756086c5f1821c8def13e459246f58ed22b54565461b88be186a379c2c305791bc617382bc8ddf0b1c15e447188e211bc108456f81d610f420844f989f215bc5d845dd8ed21772358cb3b16491abe01f81c1006d1ab621789fd175d1aae18f832104211aa63d58ba88d43074c40683688d3b2294335469b91c2274234ccf591eb60f9c79f8f211e550e2e5d789e509d109464f6825110860e2a08ccba1023e2f6408c411b812a046a34bcfb71f950cfe7d38f7b067d1a567a88f648d273c9c7a046919e4e3cea347ceff1e2918ae76a8ee88b833b54777433d867a17022f7ce371c95170e71b8e508b7f382c71045bd9c16389a143c2871bf516ee6e38ddc8b57371c6eb45978ae63f843588fc88ae70c9c3588fcc864f15cc19386af1f5115ce2df8fb8864f0bb419f86ad1ef90bb617686ab1ecd0bb600386a91ea5001e00386a11e79001e003869d1e51001e003869b1e2d001e00385ef1e01001e00385c31dd5001e2b982ed064e001c74e45738b563b5a176c57305da1a647314573865a1a5c726432d864a1a5471c432585f61a4c71142fb85f61a4470642fb850e1a3c6fe4287850e0cb46f54287850e0c946ec428785f60a1c6e4408d846a035c04981f701191136421825113f22bac5a58b86882b2e0c315404b889a012a19dc5970ae5061e2cb8186851b0a3419d42a9851a355c15485bd1add0bee14682fb0b763562121c24308291b0612186c08d771aec36046ed9fb23fb2375cfd71fd91ba67ec8fea8dcf3f5c7f546e59f5e3f12371cfaf1f851b867b883428dbb3d1c7af46db9e923d7236ccf471eb91b5e78e8f348dab3bd478546d39dee3c2a368cef71e191b3e19c8ee0856b395c15a46cd9cb20ad2365ce2f1c851b267168e428d8f38bc72246c59c06385a005c00b1be50cee6ab82fa851b0cec1468d2c867734a46a142f7a07e0bda195d03d05ed0c8e81f904285b740f4821429f853e377a005c29f00163782150c2db1b950a7e362832306760cac150829f1b291b1616d8dce8d870b6c6e642f7a0820bda0d2d0330349105681184148d83408420a4603a03e180a35fd01d0c05090e7fd82428d773fe412145c79fee171a35acff50b8d16667f985988d673fc42cc46b19f6a16fe3578fa486873e0c1a143419f020d0211fcf7f047e16fc7c6423f847e3e6a357c6ad0d5e3de42df8f888d5f08fc7cb46ad9ec61aae7a786a99e721a86792869d9e261a6e77e85ef9dce170e2d58ed286733a8c19c43359d420cd2194ce9f0651170674d83268b57001c2e085c31d3216ac75445c38b863ada2e0c5c11d890ad673482b485fb399c17e42f19cca0bc219ece6105d9001e34c833d000e397c2f78e6e800f001c73e46999c921a5e71a86959c3e1a4e70486919bf21a3e6f3832d9baa0c961438dc485f735b415442878b7a0a1c19683251b1e35ac17d4287850e36e22decd550b7734a469f429d997a0a721a2ccbb05390bde1a282f70b76413217bc2f720a90d161a285bd0b76412a2dec2f720a5090e121900f0b7a4012121c2432031171e2e3900d0b7a400a2e3c243202d16662cc900b0b7a40022ccc24320290d0e1a185bf1f210d0e11f8f9e86830d042df8f8e868308fc7ce433f867e16fc7c5433f847e3e6219cc339067e16ac758433f8b863afa19cc5c11d990cd619a83390b563aba19cc5c31d790cd62e08eca86530ca419a85ab1d590cd62e18eba865317047644327864e0ca42d58eaa8653170c75c43278b823b1a15ac2b5064e17bc73b4327800e3a1217ec34305fa17bc73a42fd800e3a0a178c34105e217bc73942f1800e3a02176c33f05da17bc73842ed800e39fa16dc2db06720a846c9832885b70a1c6de42a985520cd419382fd1b210aa61438dba853b0bc42cc829d05da0aa416d85c68d1b1ccc3db8642889311245d14473831a11ca0bec2370372065c0be45f98002235445388728bcb106c2fc43c595b60f12256cb3d17622d0c59f85e5095917a62c185e88af700042bd45d3967a174a345c23501260de40464689846e06dc0cc817c801300245c84451967a2c92189c1d503de0c4c22843d987ae30541ec42b98d6e1ec415c414b974600ec019814a8d0f0f6c5ef83d48d0b09945fd82688d072ea43ec8c390fad0fc61f88bb0819708e406546818ffe2eaa33fc7fb175519f63ea8ba88cf71f4c5d446778fb22ea233ac7fd175519c63fc8baa8cdf1e345d2439d873a2eba335c00110e519a65328bb08ccf001446045c584a2171208dc11b1741199636a8ba08cc71b4c5d046598dae2e8232ac999175d193e4ca8bae870b285c1c242bd80020af2326c997175d19060018640894b12945d8464b846e05f21cdc39b175d0e7e1cf8bae87430e845d743a5874a2eba1d1c3a3175d192611e87608c8f08d40464115822a2e8208fc11f1741045e08b8ba0823304645d0411d823a2e8201bc233006d077e0ef8ba685ff001417f4645895a2ec2254c4a91761129e2538bb0895712ac5d841b5847a06d20edc1db174d190e11b872a842f085c5d5421984322eaa10ac2151755086e10d8baa8c7f29a45d8463d8f062e9231dc78b174918e63c28ba48c6f29ac5d8463584a22e1a319c7d11751185e5308bb08287050c5d1414182822e8a2e5c2350c99137e00485ca89b3136426f8bba8627) (q (ReplayFast.packedGroup 6 0xfaa45fcb63165d22f63d9859e91770adc021814091731ae41e348b791660abc05b822e8f5b3c0c2f545958b0a165459541fb8f5a07ec5d548b596ca2c8a459cba3029e029c0a345218a1e1482458c37301be10e4412436b967a0dac457c2d1176122b646288a393de2752450c15302aa2eea0c7c18f0c951bce1ba82e70de5227e060822e91372e9439e8ad50c711a2e057868a91332d94591442f883610bc4ed88c487eb2ebc1cd8c1b073902264f8844907ea276a042c089010a0e3242bc2d710ae19aa2b9c6ad1f460a743c682b30ae51b8635686e0867f3e8c356833e8d670d14359432785663e8c356829d0f1a0c9c7e8423f8d5a08fa361c2b30d850cf63c6833c86531e34194432d85660a741968e50866b1e3419a46cf8f1a1b3a150c2b305410a7e159829e864b0acc14e8324800f0a743c682b3000d225e14e82b3065a392a143c2b3053a0a1a09ac2b3053a04d217dc2b3053a0bec71346c580161b1235dc3450d75090e1a282428d830d1436045c7868a171a35ac3450d691b967d186e48dc73e8c37143418d5a0d021a1c6ad1ee60d0a44acfa31f55224e7d18fac911b280c31a42d7911a0b5c5d7489184220aec447c2e707a122160db81bb0421220e5d782d1082e0dcc1ce487f833a086a274cbaf045a21dc43d84e8904317b47028e0e903b208440e823090f3229c3dd464f8c9e3164326487792da25bc11648758a5a06641584873974a19bc624850690e32ebc1b98393084520464f48810812f025c5d4430986120c3c108486f975e106c211467b975e3c8c1f3867a90db2eac2c7819d042921ae3c8822c90d306f4141826a90cf210431c4865853a0acc6e9828690c7236c430ca1113b9217e468885d93ca274a42dcba7050621660ce81e08f33378c3cc8ba490af230c464822c8f5b1eb45d4485395b61d6a428cad31591212e41a8ba88f232ec459d875991021372005c2b31b86212c00542b3974a0acc5d443458eb22e9a14ec29d05e60d123c6c78d175e1e42356cf771eea1ab4427ca051741212e150829e8f0f2d94595427584ea1e1c319453d954e2a9411841f38a7a14b4561405983e601640f14425884a10b45dd4843837a06fc560483f8862104241ec7d30e3208ba419cb65165d20b629e852d159120a617083e10d0d209e6b481571acd209620d8410904721f426e481f845a1d1c1cb481b820e03f41ce46758cea2eaa40cc72f0c71205e5b38b28902b2d9c2c883da90231984274429b85361984211470d902230d4386404f8046013c01b48138a5a1432386cba9100a1c32408cba9100a1cec29b480f858e0af2406c8ff039e23f2400cba700be2e9c29d819d03760ac23a6c841174906a631981a90cf90b965d488410e990af617282bc8fff2b4c5d8417582ea05c433147fd88ee0f72051c0a3011d1fe62ba87f88ff7202c14647f98ac2157a3fbc28b17451fd626084c905c2020411747f386d208c444389048f131e24482435f86be08ba3f3c5850abd1f962878bba8ec30a0c3b0400996be00223f1cfcf1fc51f866f181f31bc91f7e0c984d507b91f766e985aa836b064c0da456b8ad609b23eccba9100e197c146467b9e560aa679f8f54851b2ea433d8c470cf904d6146813505511f5e59e8ba8822f0bcc30881168f0f1e1c5d447d59bc61e546f247d3975e02541f284228fa3131460984c88f9f2e9439b87950c751f365d180b102811f2e2c8858316511f267038e0e8ea325143a847c58516099a396c5170e59002657b80088f872b6c56047c197521cdc41e85368f7b0b9c26047bb90f619aa3dac53d174d0c6e18d831504211e8e0fa81f704211e8605280ca8f2f1cbc1164781975220143c0479380a6076a3c8ce9505ae3a5a356cf750d5a3dda3c6ce95111a3a5a267c4d1099d1e2e139827117751cb639686428eeb200c3ba47899862240a38ecbab100a1c723c3c73d17491e165d282750a622ea23c1c05b05f11e065d482750a6e1cdc5d2477f8c8608b23bec2e709611dee0d585368eef1ddc5d147798a72137a3bbc28b02811dd64048bbc8ee73d0c7ac408f811e191a3b8c28b0ec306f4131475f850a0fea0b7c63902de18ea3aecad115b22ef23adc51715811d66803853d2011133e2678bba8eaf229443e866a8eab201c11847538f3a18f23a8c60f15b61d3e47f8c5912010a961b48231110e0a923a6c7370c651d2e2678527099119d640386730ce906065d0860d11fe06040ba8c3509e91d2632985ca8e8b183c47f81770a0d1d0e5698739911623f40b889048e6b2ebc4458b4d09d11cc63088ae511f91486290850c8e572e844fd86111742198442086648e5309c413f83948e4f2eac2c7819d0bfd13e65a884f9175d06060ba81710cb1037631981810a6d036606c80dd04211c9641a87218e2620c2297c52f0a6a24c210ccbb10c7e1c040b681730c79085e10b8bf504311c7e2c1859116451c763a286808e372bbc5678ac88def15a437b4719975e0b3c1f083a48d430da440786a08e2f181c1534715887a034c20847138ece1d8c11647118c120a9a387c45908ae08421c5cbaf0cae2d345d7888b0715075631f81d509b91c3639d867a8e1721f43354709975e197c33e81a10c991c1e23c8c4d0ce91c1627c85691651079e0f381ed07251c0e0fa817c8e032a4437fca9304611bf622984671762) (ReplayFast.packedGroup 6 0x2ea21f8cbb10e1e11dc1f8481d94aa2074402821c94ab08c440e88070439294e57a8ac88c37186c528c5150a19057e21b815f029927f65d4866113f9293e1418262949b03a402d803692d70ba42f4807709810dee1bd896b175d13360ce84cc94970f6c02a83d09493160c2c88b2a948f105c1b98410948b18445d24a43974227ec308866494830dcc1bd82d28733259c1cc4a3f974601843bb4a3d92e62c8a3e4ce3f0bda17dc3e44a3b974601841444a39800611da2a9c3690aa6183c3a744e589ca139c1174a37903a2ea2434c86917ce1d8251acde30f3a37924abcef912ae3bea519ce3d1c0a16fa4c6c16f131a18ea518c9e5118a276a091cef91df6048c1af466f8cde30c431d473f8e7e2ea2517cba90cae1ee43194a2d81ee03cc35c88ec945700141184a2980ee132a03ec07d0c89289e1428212944b067448e448b9422122a511c1bf091928863db87b9045913c677c84f11df51d1e3a38642943f233c42e4a1d8d6e0bd2419c7ab1065286e46c83cc943324245914a1589f215a45954a13974e0a0c0de83ac941f39743ff8e5a853f0a7c6e98dda94173c44787837b12d62eba0b9c1730461150e27c8543165523de20d88f691372e9441a889a941316141d54669976219a462d863e940f2b246278abe940716e40de826e94032ea459f87ab051927fe5d1843d055d0aae155853b05d2308426149fd97522cfc42087b71361118e17c84630c952526147894893672d943d58b3d165d06a60d482308e3b2eac5b287ab0e3a1d54340494180020be43d18941175521ce5d2860b10e5092e4d9824a92130dec4b38bae90e704fc439487790ee19aa0f8c17b121107a60f481f1072509961328beb04d51d6e59d86e28d972b543ad46c78d961b1c7188e331c5238746028e1a930b098c4aa8984912b2ec459e84dc91270dec1b9862290f327944b389dc9033238456046e597522cf406e417b8cb205ec33246e3964a315c59645f3974a08cc01b822d05e620621a1cba3057610f405b85f2867f0d0c19f432986861b8a178c2f106510a7e14f8df0867f224c372433991263f0211fc23f1ea23daa176c33f0f1a0a7415982ec866b0cd43c683391dc521d619a8ede86830cd476e423f847e2252078cf6f068103be07780f0908b03b45d1480f81da2e8a3ffcba5108a2ea23d0c0ed17451c2600f87a085c70c5c108861b05c50df63848ba8862b0c541be880e82d70e240b547d789f21f5a3d4c8c310f11e9e0dc88748e1b1c345d442c9919a1eea161c2c305920b1c3ff89048eaf23343ab46af86221aba377c45705ce1bba2f3c5850bcd15c627c85708cdb042c3d342bd88de0af2328c30b08d21bca327c97b0e15117e22f8375058e15ea2e5c64f175d0e1e3d486510cda172a004ca1f00110b1622b838705ce0b124fcc7af0e5e1d8c32147998f3237922ddc6c30b75046e08d8ba093ef2e8c052814693eb0a145d549eb91c2237c11649cf96c62cb24e6cadb1019271e5d88b3b03a926ee59f8b2893732d9c59449b788d211ac10849b58f662c924d8c72f0c6526b67b6834080bf017c01b481792c22cfc3d58816823b258408e40f181e20842484c80d04611f9e5d28605113511960fc87e6823b2cfc3d58908822b04745f3811488c7118c232821093032ea44c086329307260c5d844939746016c249481f888210423d3c0fb01ee1e9c40f49ab81c6039c108473191161cc24d4cba3028e2f4c0a446e18dc21b8a4d2caf50de9268e7aa899b912a3da411f49999bc611b46f24997974601840a24217842e2eaa27acba106c230b427a498d835e08c20aecd691ace05745d1498b931a0b4c4f2898a932b2d1c31a499391b2256a4c8c92d1dc919ae440866a931f3be460c8efa8d2b1a5419f498d92d60ddc5d7498b86ee2eba1f6c8d107d9248e5d381bd124526264f489dc930f055c3918ba089f313e45d449858d4e2e82180c69f0ca61ea418049838e7a2b5426e498198a2146a0b5c377175e25ac3164165899e05940b5847692ff02f411748cb9756386c2fb8e251c75219e5d2861110cd131e29684c7182a246a353c6a71195258e15f8c410799256e4ed8c4113a1204659f88108f430d543d04959898202e426445f5975221042fa467992e225d4116430192ea19e42e542bd87060b0c18082bc89b3054c0aa84d906a91f9628987e48bdb39042f68e1b1c49138e1bb858709c525561358be704c50b8e17183750ddd254e073803690bb259c42e49518c0a0a9a4a7cba113de184432c494b92ce25264f489d29267038c49949418f56226249ace31103a38ca39fc73f174924ce0568646925f033406782108faf2cfc3eb492991263efa492c2e90d0d248e29a82b0907320e45718634923f302c1d0491d8a5a130248dc52d0991245635c86b7045924465d782cf11f5050e0a08be50285243e4f889e5074124265b38b2e920f0bac343490187ae30441ea48fb975e0e945ec839e91f30b3c11747d7975e23e416887d7176123e65d78429074923de4f889d28df320dc3308664812f025c37c48c991922e9a47ac355051123ce0cc84c091e32cfc31948a9915219aa477cb3d165d23b615f8a1111b6168a0efcba703be2f4c0f048e58d4a232e4f789d28e17232c38548dd95b62b2a411cbb1045a208a45ec8bd1751232602988c1852a0ac21f5cba10c22)))) (q (q (ReplayFast.packedGroup 6 0x3fa435a824305b61a5c19549579eaa2b9c7f3462b959e2acc4ab862b126a17ba359cfbd1f9e3fa435a824306460bdc34bcabb0d663f8c7f284191f621a5a22dcecf08b52c161bb827907ad2c0e5088a30829302b40a44b01914a0b2257fcf451eb12abe029847694cb10f423845c185d612c2238c0b11351116e2e085eb159d0d5e7f1845a83ff07fc5d5829506ad118e5b38b2e8027004c0078470802b0054009846290ef08040098a648d9b03e40858876866b1b3419a42b5856a0cd2367c6cd0d9d1cd615a86ce8647069419142db834a0b6a36bc7350dad2aae39a8f3094df1cd4797429f853e2aba17ece5505f90d366f78aaa85cb0d3417241cf839e2eba026cc5300990df63d9837c94672bd428c469d92be1a722cbc597174123465378baa8e130074384485781fe042c42b42778ffe09da28ec51d175d1c5e4688716862b115c18a47a78f4e2e9a164c96d05911bbe1ba86ee83071cfc0c140c180da030244bc9e510c10ade1aa82b6867b225c19e488d8426014410d432d911a28ca178c32d05e11be637c8ba095fb2ec4569888b09b92bee34f86a30459264e508899295f3279446789da85530aa40784ab39e0a2aca56bc35513512b1e22a89b493bf112407a488d95e638ea0d0c1a1133900f601e83da908f2b5c423888c926f35a40b08d668c07233c428445b84861acc0d286030646116c17b48b7888a2b1a3ddc9df141a276a1e8c3d1116e0bac11e8369126d1db63b682f511a61eea091c23d02450b361668ba295e717dc70e4af182862e8a507ca0f17452bae14a8140828702c414a814295d30ce47e942d980c60b62573cfd301e224a20b6c16d0cc91eb655987ac95c73bb456744ff89fe2e8a570c9e5119e274a0b4c16902c925fe72982fc911f160c108834f111d00f6525803d12fd2b7e6f68aaa8de30c243784a678576299a563c391158d2b3e7818ab2959b2cfc3dc8b24859b0a541664a1f901e287a564c35305fd2b1e05683d08bff065c2ff4ac58936384255ec49b0b7d2aee301845a956b00140ee4aad9c9e0bc244fc3db1496227a543ca2107312a0e058861e8c1b183447f46af814e26a230ec05b019e1aba28cc76910c9074e28c81d2882b105430e4a278e6e1a0a2b9c573042120ce59f8832941f02c40a1468f8c561a3a454c87b1151282e0688ba293eb050c5d149b5967e26d22cecba9169a1672115ce31045638ca1bec1fb0f5627d413142e597522104172837d046126065138baa91bb0e2420e871490cb231c46e478d85062eaa3afcba50c222b6c0d344a98c8a12a427c8aac8a0303ac3b844fd89fa2ea227fc8a1051113f65a684fb8e7a26021b0c0eb0ebd05b60b6836089df2e9c27e84fb09de13fc28088128d3b220434e451d8cc21472325c73f0c951afe56988c715950dc64ae83708c6f2ec444486368d5b229c49b4607847208c22ccc9fb09d101363db87b909d1008e011804c827b04f433145978d46181c332427f84fe099a2b9c34f0af5159635f845a85db15842b28bba81db282c0768a8305d90d1654180ed10c90ace54180ed1416283c2b9429d94162a0c0768a0f068a0acc7d186ad0f1a0a742cb8598864f282c54180ed141e0c9a347ca0b0d1d0cb60768a8306591b5e50586d688f7282c23d432581da2a0c192400794162a0c0768a0f000d225e0768a83112d0a1e0768a83050d04d6076813489372a0c24d42fb950603b417d46c595061b12005ca830016380c70c41a5950e069222dca8708b52ace5058f18955f2a0c7004aab950637fa39aca0b1e35195617a8aca8a3b27ec39a437191b22aaa0e7c17506b608c40e7865483a714741b881d2809b013401b43f3869a0fca3aac8050ea92ab639f8632955727a4352886090631a9441844e589ca08e429e4aa995aa1da45604a9f89ca130a512c58f14492a763da852d157d2a660688ba2952f2a0c0768dc3050d170e2e182f095272cf44da4a9180c60ac21d1c37b12ce0e8a547cad3158103060608083810608ba30dc3590c352a2e018803b03c5110e22184de95132eac0ce821c9377259c4dd498f931e3b92543d02d0b2240ba2f6ce2b0bd91e5e0f381e904f11dee0d8877a8457202c1158baa8cfb18143cb43f38c660fcc33e4a839bea07ec6fb4821975638747148820950300ec1174a7f8b6e2cb253ec9291fa529ee46a88db045918de5d88a910c6d0bbe5d882d105dd17be2f7833c94ef2ec41688a76811b02bc1bc808c94ef15a43224a738d4627bc46889d494d716e453542279c62089c7194a718b7221a2537c5870bfd29ae075876091e723cc076cd251a4e03b45d14a339c2238945194a278162289a534c3411de1234e46688d30459299e10880af07a11ec63d787b1045923ce09a8d5288e311c417488f294cb11c43444a618eda190a1f7c0a707dd0ed65d8822f059e0ed238bc6a30e2d23e647c839314c208ba531c3e5014e0f62530c47705fd297e1788e3b1c9d0fbe1f783d894bb0dd4108407f80fe08ba52dc37710210f4e1e88c1b07a5295e52b8b228cf719ec4cd4811872620a41eb80a7045d17ee4088bae835317ec0d44067873a019c1d242f1941e0bc2176ca0f05d90cf6507833c85fb283c17e46cd941e1b3215aca0f05690abe5d1843d06e602c41ec82af072529665d8856908aa191252bcc53165929560fd82f90732) (q (ReplayFast.packedGroup 6 0x2caa0aacba302aa10dc0a3412b86aa136409546438ec6190a4c5c3ad03c200cc3fa4149829208ba4b5c2fb155923c62248a1107ad212e117847716591fee04b87fb175118ce04b884b0c6523be3d988ee86bf23c45d442cf92ce2ebc167835e925f2e8c497821100b60a224b4c19d052a087a48fc437177522f60318930912b1cf444a45f9845a0f1c2fc47c992ce18b2032c0650f9117ee5d789670bf522d61e389b2811f028404748a3967a2cba384c9f1079908a6384822304522eea312c0dd0ef608c22a9cba70a6a0184312406b918a154a021c06b00860f5a427c88500bd1f865d7891f073d1f265d7806d123e1c2a3dfce0f104238ac3e44777919e228a3aec01d002e029c1c983d689f72ea442084fa8e63284446c88ab12611c2e0368065073d1abe1ba82e70d0d0cb61f280a7029e032a17dc8f30d86376c56f8e1105f60cb45d4468f85ce11a4512465d92ce2c92320cad5158117ce5d1844101d628fa2e5c0970126172a178c32505e117365d1814f0d5d0cf670e833c81572e8c0558aea8aff1174593457584221aac52645739d9e1a3a28fc45515f90e2e5d7896907151086210884e89fb0f1c59244439752195c27e43bf9bc637945d387e1162d0d8e059814080f31efc45a407380e601e40ef435f92120f8447d435d872623ea1a9c1fb149e1aa45d542ed87ae112449842b98b5216c45dd41e586fe28620dcc9e71329054e469866b0459004e00983050632238c4f2896713a61cc40a9887b122e1e220a9c1b9174601843d089150eee08dc0a941b9888a2e8a0a9c0ad062d004e0098ba91685052623b812b85be132a082cba113f6184433140f5918a225a05fcbbd0eba052205ecbab033a173203bc79d0c8100de1b1835e8027147c05f8ba301a21da403b8037175220d40098ba300c22b6c05e8445174502f63bb8997025602f422140bf974220ec35281bd0ed22e844f4845d0a6a16d42868add0a2a233c32e40bd81660ae44f280610a6a262c1df835106a62c8443d89150be608dc1a74077806e07040dc834e806f2e8c0688013174601842b9851f01ea14d408281bd0eee265c01b815302aa04ac0f2844305ba0d4405e835d07b615fc17640379746018422e85350eee265c0a98155025600dc1aa807705ba0d4405e80bf07b619142ba857f0fc9110e5d180610a6a0ada0f2c95d160500de01b84a700f201cc0f24105888a2e8a03ec07d094901de4ae8b02806f020403b81e480272e8c030844101a6265c0de877702560e2428f845d0b6614d428685131746018407a870b020a00dc2218a33002521ae7dd87e28ae71da42da8ba90e7a2b542b98ba90e7a14d428f845d15aa20d45a681bd0a1a145444589e5119e2414536816f03de263432f835b141e2eaa2b9cba110cd033e1498b32806f033c01b414995da2b2a009cba300c214d422285e912d6004c2b984d90291147e5d4883517622d3439e8a2f0a3e1d9c3b18ad510d5147e5d48bb1106a22f432f873d15aa271c4c6851e92af3cfc4ab86b496a70a6426f4b2180c211145904b518cae16725a7c71302dd189614a862496972ec45d484fd0e7a2d3432f851f03aa2632398c8e313ca276a32ecba1148618444a7865d034e141c0b9c80d02e518ee4fd8730835b2ea439b863b035a1a0a586c737161918de330859c88672ec4380863f0c6e10ca5a3c98d0c7d03d607a8ba916871ecc1cc49b98f7e26e248dc19d12352ca60de85b90a192c5e0f5822e8e0f2ec418ecad509b90a3e4fd8b1681eb2ea45a18a0f17520a3c18c830516862eac3d2831d0a6a238c5948ba3088a06f422e82d713ca1e24068828b147628fc05980ad062e00541aa80bb0bd2152c48b8707105603d200ac17f03160052594cba905ae2ec45a6873d15ca1372147c5b5051d0d1e117834700ae0d42147cba905ae0a3c22e8bb1169a1cf456a84dc851f2ea416b8535168e2ca40de850d15ba30345a18a0f175619b41478832968f2ea45a34b298a6a17a42428b28968f2ec456a8b4d0e7a13725a2c29507590cae341863b02de0caa3f1cfc708321f8a5a1cba10cc20faa4d8c7af13612c660e08b18968301dc04081de9667067c1584b319b861f724b5c58312d5283e5d18061052a283a596c19312352ca60de850c8ce319c433f8c5517552c861a888c5128e2412023c2f3008d172646c89a4851f31ac4b4828f07da1722221c57f08852c7e5d58585033a084a58ec585099921fe5d5858510fd1f762dd87dd06990ade5d181d9056d004e2c180129637064c26a87d0941f2e8c2228a0e963306e41084b178c222b6c46988fc962b0184220894706a119564638ad30ca916f67028e0f0b7a2ea24fbcba3029e27da378c6f104212b9e1a08ae68e0f1c1c5d54b138f7e2d9459546d79e0e1b5a588c5ef0bee2ea2587c88b11f91a3e77285eb0d1d237618688dc9197383c4654af3847a0da2501c0ad07b10c8e19182f6903f161c1a7855e8b870c7c20782f914050bc62e18af305e10cd617e833481e33d54078470b81a6207a278c8751de1048e09184f088f330f423c45ff8e1608b2250cd690942359a0fecbab0b0e07f42ff4b0d8f4a1d5434145bd8b7a0cb20a4cba3019a05221adc7a50eaa1f6a195c1ad06b50b6e16d832a9617232c5564b098606207a583c1350b552b9e7788ab39e0e29ba34bcfbd1f9e) (ReplayFast.packedGroup 6 0x26743ed820d040e0dba3a4c19907b9185607983ed0c291d1646787448103020454040db8ce626bc4d3401181b600fc00847458ed22b02303c7d50c0e0efa396c2f90abd1c764bd897d078e145c40c471191be238454346f183f21ae65d48e051195171613985c48d5301fc0c9822e8d432e945d8873d15aa092c28b8b468d372ebc20d88708d1728444ae8af88d03160c1bb88288c8f0ddc59240238642008a050cb3d0199024604880a10c8d195627c85691371190e5778af70ee918ce229852d0fbe2e8c259884b06aa18ae02982888c4f1c1417088148c430c34594413795ca04da309c4470c31180662d89028a5f148c2998bba89170b1c497438593ca2c3a1a1c4530ff9092e5d8873d15aa07520f2c885091907163008621054d06ce514873d131a0f5a09cc8db0c0a2a441534137912a2ec2099cb63139e314c5914129959e18ac4a68ef8816f2bd44b98a11016e07942458bab174604dc5d088db11562d8c07980f7027223b44ed8133025227b44f0893d1262251449f88e9036606f45d341b3974e0a2c29780610c2606cc1c286a9038a03442228342838b19fc3aa8ba883670a2c030861304962eac455828b00c22d8c4b980cf071a07145d2894306d21a843ca862703661e3c39b8ba88c4f2ef454d86490e6e2ea2309c19f1245092e49f89450e3a2ea20e2c9431756284412581c50366141a125c6730496269a09cc973142202dc09c869a89d70d0c33f41e58d362bd40f2448b92e602dc09b8ba115ea236c4558a1101e603dc47681331262283c5d341e58272184a09bc9ef0d46122a05bc973142202dc46d89dd02722bd44328ba4816f236c4558a11026e02dc11981e5063e2e9c4f78ba101be16e40de835316c625cc275895505f22c8a0f2ca11174616e44f28baf138627c40f2413794a62bd44748abf026e24f20f2c8930add02de5d1897316c6236c35c89ff10c627c405b8bb1175e2ea43d98a15145a079438c86b911b627fc4b9886313de1dbc5d3823316c62ea43d98b23016e2ec45d08baf145a189c50a81e50c86024c06989f10c660e941638211174a1cac1458b19051200541aa46438d72218c4f78ba111b627fc4378633974e0a2c21e83b913e902de07c80f3016d189e46d86b900c625cc43188ab14220a9c4758af5127918563b387108b97235c34e45c3974a1c4c31c43f3975e2e8435289e9106e19841f986268aff2e9c29688588aeb13e42b484fc8a3f10f452344eb85162e8a23cc29f1b860a82022cba10c2a011216ac2f305a90bc61788ba888e32d2c5d242bb85761bc217dc3210b8504b607d872c824f049c0964287850e0bea008c011109d118e58c857488c30a1c4b541ad835a2e92204c745174910064b98462825f042c09743d793fa2ec21e8c7c70c850eae5a28ba681eb257407a4015801e0052196c95f115103365958c711649023e066808e81af025419640a38722080c06b80a286c72eac23c868086870a4c1b142ad92da1ea2109cb39108d02d60078876802f006c00b83be803b008400e83be813b147c2f3403192fa1d22016c031174e00b447181bf174a2b6c560402d974e10342078031005a293c4718ba50f8500b601888e3013a00b401482ac813b00c43d1809d016a238c10942ad974e067414182b10f6a2e94503421f95062e8a109cba70426281c5d242138f6a2bd42c783aa82fb11c45d14031974e1034207831f064200c43d18760806300c4190831f0f4502ae2c784b280632e9c1fc8409081e00c40558213176211840be8ba90e7e05fc5d287b305062124438821f012e0faa10fc871107a13e43194213806208dc18688e317521ecc59e8ba5145220d439e8ae50a6e084c4e083c70c120fa2109c835167a1cf45d3819711de2a4c3f488d1174502de57a865481572e8c05882951752065c3d9877b043e084c405846b02fa1cfc3418835174900c6190831f06322e9c2008409081e238c35580af0c8e025c5d189a901560a5402e806300622ccc34582ad175e13ac5d48bb10f662cfc2e5877b016e27241a188bf133e268429789bb0afe2cb21a1ca6706860f5c175823d137a288205bcba717460a5443c8897037a23c41a180b7137a06441e8821f0f6a01fa599c0af0c8e025c1f58ba4965b11dc2f34a2186d224e23bdc5910b0e26ea39dcba917621cec510877b0cd12c9e257836c93ff257444b4849974602c44ff43f382da0fca03fc1e115da01fa219cad5086518d642486348f3b05bc312443f974a2b6c308843e876f0edc1dc8214825f2e9428b8adb025d01b63ce850680ab01b402a82148e1b0b5c1ce4007800e1a520b4c7b3167a2caa0b2cba9167a1c3202bc0570719058e0b2816902c611da0a5cba517521cf43d587ff0a9205bc3aa4131974a04be3978866825b053c0978131025a052a08dc14f02352c8616b87888e832ebc20d809307391cb63a0872c962f2cac2c084f907692c0e16384a695db078401982b087430f941d04aeb812624ca51fcbb10e7a2cf40ea465d96761972517c2f913561dc2514cba90f662ea439e88350dc927f639e8b3d0c7d1fa662b87e90a6d1f0e3b487c2938f2d445d4472b95ea236450344e9889210f44ea42a397522ebc59f8ba10e5619844fe86a30d3e13a20d7ca29098106ae0d781ab0545052e0ec838d029608ba1eac2eb11560f524cac7ab16ca))) (q (ReplayFast.packedGroup 6 0x2d0c46e8ba28b7b04d46a945ab88f222543d085bd0669126e5d288a30ed22082113cdc31c0a16ac707849b1c4a089c71d48a388f223cc5988e15112a391c15a897f1c0a1efa0a1c43d028512f636384bc8fbb391c361829f1b861f7444a8e15056a25fc70287be913711e472388951c2a0ad44bf8e050f7d22664bf82b4897b12f415a482195b6233c560430f9c2a208201fc03f03760c3c5264897826a1b0a3d0ce151c2217b23b1c19d055508ae5d58e1b0bee1e82113c22b002e28d411347478f4a1d8c3978746912b002c70a86c6912727ac56548918b0618ca337c52f1651137e39484ce867b1d2c3c54325864a0cf2225c66f174904f609d813c85330a6422584de867b2c4419e4857846a22ac11683f7065a215c3a0460d80ba26a2193c327175d18061b486010c19104e56e8a450825135e5d88af509ad0c9e1f0891085670c9c1598fe48c8b016c15844d7951a135c32247db88361f6a43fca33174921e65818bb0859b2e8c03082cc90932e9c14181f9037a21223c9cba7052a1e4a1aecbaf06ee0d7243bc38902a51a7656e85151209072634e81c90f51059e0b3893089c716d427140439746029c02189a890e3203c352826290df16d4233855e90cf2e9c030853b1029218e5b288a290b3025c146485185d6229c512441f80c2107a37ccba10d4a1be218fc31f0ddd213e2dc88b08b872e9407c80f315ca18242e14849974e2eac29680b8828f2e8c21e814687b70e4c11782e107b51f260908a368baf2e9c03089228a632ea442085308b371ed42968abe8af70f1c44c44bd8f7e25fa24ecad310fa1272251cba309a613541aa843d051222cc557437593de127a17acb650f5619b42cd42c3889227d212ec5910945093654c8ba100562ec417a824d125a248448b8ba301d612f43e48baf06ea180c4f782c30af5093612e824d17462e9c2eb89aa81732e9c2f38a0901720142423c76917491b4e1bb821105f22baa368c6d10da6263c77848318b06296a40ece050f7d206647985aa8fe70d5422682e1096105360a780a7029918361b4860d0fe520565d3819d11811bc672386f115591ff64ae89888feb376c56f42fd8de20bf23f4cbaf04f223ea0bfc45902fd1f6e016871481772ebc117839305c20e9405d84b08f8f2bb43fa81e08597008400d82ca88cb115423247c3922a0afa3e0c611139907c64678ba515b607c23d0ce291c7d1e2677285eb15c507c65d089ef0c221d7c20481f0897b00ac5d880e701c626dc46c8aa9174912ee25d84bd0561181e51a86068edf27a433086de804f26dc01383ac85970e4c1658ac889472d944c041b397622ea459e8ba515aa092c41a81b285eb0bd40758ba285eb2ea4126825700562ec43d088d913a22a645d084a312f60bd43d98b3d106e2e9444d86a10fce1cf4125860b0a821dfc0cf881c80a32eac0ce8aed10fe2c7c02886a88e8b067403184e1075a2afa33ec83b0c9518ee31d8ba482cf059c49d464b8ed220c22f8cba70baf01842a9cba7033214ec1584543974a184431e453797521ecc29b453f8aa626aa283c7951749137e29f84de89c3018c3da82b0881f16442a1421d80fe0872015c02b1746039c071870e87e71ed450343f197522ebc4b38b3f07e5089e11385f112690dee5d783930fc1026e4fd809a865f196c11842a795ca1cf4433418f95b61d12015cba300562ea202cc56902a500ae0c7840f01a22e843b787a101c600ac12e824d00b21cfc04f405997421ddc637837b08922e9c471894b175e298c5d0883713de0094471849f05ea252c5d78ba5013e04bc33e8adb0e7a0f1c15381730a0e0cbc02c83f0831f097412b84e1175e2e8c0688ba10dde26ac2eb864b013d05fe0bf818e8edf233c353476182ba1f5455a83be8e87145440941ed83da2eea38cc4f90ad20332376c5150a6a143232fc2d10bb1088e5d783730e3104c65d28763026105ce4f78ba50c2220d44a783eb02f6194c01a89ef174a184441a85c30e261cdc397850707da05ca065c223019513be28a84ef0a1918ee30886388bcb26c45d445e194862e92270c4e117422e8c07587c88b832eac0ce85e089c303445d144db91c20a9a26ccae50c2d113626c84db09c222821d5ca4910210e865d7856910790d965d7809507410a3e49c836d0b81083e37686b2841b1cf42e1420b851606f4068827304dd081e5d5819711a108165d784f9167a22bc1fa41299dda2b3c0948efa83df2e9c0ce852d0d1e02a458c898a8383163c44841b1974e070402d83aa8343034c3d089d082a7160c1b2411792ce222c08b87b90f6e234c0a981170f661ee43db8b3d0e7a259c4458a6d03f61eac5d581a1051e2e840d88ba682a72be41c289e50c121e24485815283631ecc3dc87b711a61eac5d581fb14e22a3a0d0c88b051e2e844698afd0ed60a040a98ba705d60a0c4aa81b114e229fc503859114ea1ed426b81a083632be44f2890b0f1106860ce84c2822f233c4f28b3d12ce18ec5d08761041e222c39e8a6d0e862c3c3c481ef022e06c4118865f0341045e4458b3d0e7a29b44b3820d012e2e841058117040a081c2f28af8822f152408b420b967a1134445873d14da07bc4b3820d0cbe08c4550820b177a2cf439e888b14da07bc3e08230841f2cbc5928b61041e2eac42886f5159616d45118ba68ec3037c50f420d8416) (q (ReplayFast.packedGroup 6 0xa2c51d40858b6e20e2025c17f096608ba011cba1130e196c331400f801a160c02588c308ce16d40008ba7001e13e42a68569010a2ea45d78ba110f60b24175889d10a224745d581990f5603645d28ba915b61f641b382310eaa1cdc34187ff106a1a12007c00d174e16d443b800f0406022a007c00d0096003c0778467174e14b43ef8389175e106c41e85b510ee2e9c00080230b6a21dc000832105f1008e101802281df2e8416b8ba515b6164a045c9e50b6a21dc0458ba100022c6443d84670a5a1f7c2c18389118616d458082c905d6247425881990d56084406c850d009e2e94289869d113e2434218843b0a32137a045c87b0b06119c2da800113f6104c1018b1910260b2435582eb03322472020cba3087a2b5a011cb190b060e2423385b50e5a037c027400f801a00042da8877001e0c8417c400f975e119c5d3852d0fbe008c1c985b510ee080c5d38b1905f2003c077804e804716d443b84670b0612cc1c488fb073e0e945d080970082108458c8ba50c22022c3328ba3108a10f400c820d0516016c01188bb1095022e4208ba8810b03e407f810b09f215a424b8598809716d4186851508ce2e9c022c1bd102500365d28ba7037a2e9c103800d010a061c5d88ba30b6a000413b8ba308ba16d4190804f149a016c4098a330a260a2c14483950206022c025804484ef28cc106404b84ee012c13e420d85f21dc2103c00d174e02145d885b5061a11740de84ee830f2e8c075800c830727bc106414581261aaa042c8a70c9d00365d385b5000203e408583c7001a21fc0de81f9091a02145d88ba313562ea410387ab10c502165d3800d10fe0a0c2da81bd03f225545d0848d101e235407c810b1292138c5d7400d97562d9407c810b078e003427c8ba90f562cba006cba701f203fc08585f9078e229c00082ad0bfe21fc5d58b6505ae2ec42da8baf00b208042c1846706ee1cb40de852d174602141458bdf00b6039c05382b1028a076413384b91516206c2538393001a0e7a042cba3051606f45d8852d08ce16d451789ab00b6124c1318267010a0ac40ec855d1036067c25c84d7094e144c0c18277030e09ea43ac35905e1083e19c8fd3041d1f1621482048ddb3cac79189e48c5b0de452e458d81a21f122b5c58d052112a62cf84a8899b14b4266453f960e2af20edcab30dda00e64c78eec805f00e401781da8a173f4c35944ed8c822ec2008c0110421093612682cd174d0fb611284ed0ad5026e1f6809b0459138e0fc84e28a131a9440788b31741141629f82cc88e307ec0fc839917510c463da8311061614142858af5174e21d4284830d0616142c5d384710622295444a8ba7156e252c3168ba2912b2e844aa828b174521d65d5819d0b1e256443a462d908a1dc2238cba9061a259c3168ba10a122bd444a8b430b062e8c55c8ab1174e142c28287b5174a20d45058291051609bc105847104e218cc05380a302aa0d642678748912b0c2c1888a5490eb2e9c5d5819d14aa0a0c2f1821c80672e9c0de885b0066284a177c73f0e7a2ec42b482ee8c772e94572863a8c572e8c0a8862a90c329e454f484f8dc62c940fd8726909313cc50345bb8b760d346e98818907303ac145826280db183c03647f18b72102a3eecba700c20a2c0ec47db9b8604d2225cdc3068907ae11781eb08951f265d78373107912fe1bb85830a5a0a2c0de82910402080c25f47a1974e1e5c0ef45d7974e0a2c2eb46098b060ba445b4109974a2b9430481088d0f1124508883085830184160438d871a2e9a25fc4bf0c8b1e5c1c6c1e1071a064c0298392897f2e9c3578687042212fc3224777942225d44e840e1975219845a684fa81ab18444f788fe8193112421e8622818f2ebc06a80c7019203841f187e9058e0844027883d09da089413647458956303425345998b322eba09ac135069a374c58346c5974a260a25ec6c509791d0e2df86370d8e08ac44c46ed9e1229ba368cf0915551b0e7838aaa8d7321d436846a990ea3bca1a0c3410da1192e71e8aac88f311e4709400b88f2002a14fc29f1c2518de14f8e148b7f0a7c0054345868a16fa31ac3451c2116ee47985ba8c6323cc3614135826a16ea30ac745174d04e63518138844f2b9411340b981722eaa0b9c173174101460288ba683df02bc0f746138d522e9a2dec3050dd90bc62298742850f0a1c17845ab8c6e2ea2209c5150825126e4248baa86330c64427441f92ce20ca19ac41f174d0cb61b987da840b2cfc102405986ee016208dc11b17410a461488612860f2d2441c4137826e2ec2008c307002103de07b8614825b042c09642dd86f22baa08ac11517410b2e16e82ca81d32b644f98634804703a4011412f919a0cb207dc0fb025d00560db8014861f043c3e442278e7a1c044458b4d14d90836462886082132e9441a820c820304043ee88f2820316f459884791c2a225431887a109362e942de8b310b5604245a18baf085220d43d98dd3174e089c5d18d53104e034454b8d3d0c961a943bb87f108922cac0be81010409089e5d285bd166216ac23c8895061e0cd470e8b311ba6089a318c22b0d720cd2084cba7037a11e45988e15112a16d445181f91ba62e9c5d18d53104e03443188a971a7a1a943bb8109089205f2451c22b0d720cd23d0c49b0f422ebc06f85b917460c3428f47a18b72) (ReplayFast.packedGroup 6 0x20201cc6c300721b42069c3e501a5048622482c300b6223a087c835021e048458643119dca13c4188439781520f9448042ed80462bca069c3d505d901065d180d3008104e60dd88850e1e1ef2018c76900562e8c14a847f0162163c0ce84310562016c01884570bbe1c3c3d1862d12d20244309403197460a540ce82b100b61da409c87b30cfa1a94058858f0f7a1f1c3d185cf12d21fb43f78069006226a422483970b4512ee3d18726895323643dd44a780b61e8a24bc4590e91123e0c984c284ab11542f4416b9212191a03ecbb100562ebc1688ba302d6160c2b4817f08aa01f4352825508fe1a1c11781db140a176c4ea447f9746097e0298a8b0511095612f825500b111ce76d8eed0f5910fe1b9843d102110ce34a833f06721b9c285443185c2134c261407b80f609b2187ce33061e38c21f0cbaf06e60f843138222882b11540bf8364880b2e943b48820878b11fc23e8740870b1f4c1a14311956617aa17ec7b3014104960928ba50bba14b439e883517461ecc0318a930ed225ec4be85c30efe067c14582b0856f2d940b442578f661972113cb4d106a1cf406e822682a728ac1df412582a607e45d5815303f608345d282fd0ed223642cd8ba302a62e84031825705fa04944458b4d174a1da435f86c5062206f41784257975e1a041248257037a0a2409382b686cb2e8c3ef835507890bf646c8ba50ed22a3a16ac637103a0bf205dc365017504964678ad3111627944828919119e2b4c1c281251116279437a82d4870315dc2af42d98cf20e020a9c153119e2aa45d2415382a62eac0318a1282a70b640a988d912ce28c4493892b15c219ac50e86be85b32ebc59e80590f4a2e9441a8ae50e7a04ec16c438b8d6e1dda1c4c3690ccd03d648a80f482a72e8403188c7080a10541c4858315a620b402c8baf12ce054c2478455017e132c26482eb033e1b341c5876d0d1a042411644159756050a202cba50ed206ca16cc66903aa189216ac73911fa0b6420a82d488032e946e187d50a7d0fe61e389d2878b2e8c145802b0511050e0a18ba2870f221c5364381870e08b21bdc9ef06ea009439043638eea0d8a1adc0a70c190b263aa82c886632ec4219432f9aa22c1c7028abc85931504118428d88e60a3215dc6a5030509ee57a8aca82932c6c0a4420d967a10020edc2d10ad2019a040ced90101058657a8848827f2b143b08634827704fc09d863c8283163c3b1409f974a1cf404f40bf92ce20ca040c6a903b501763d3831f01c9006646c8ba500ba1cac5d18ba50d4a006413d8baf00ba2aa45d882d100561da41498063017e06ec0db814117462e9405f82550e4e2154426808100ba1da44f989e300f217542028b2a828313a40a080ad0e1e0aec4ea892b078902fe0408063174a1a9400c805d017e25cc4848aa9176200ac1498289174609ec5d78769151605840318ba5010201743b489f313c608345d188150f6a2afa106cbab109a215403c84050baa2caa0b0c4e91176058425d8a9d03b220420b0c2c905262a2c5d88477095a10c205fcba315522ec401587690d4a0a4c13087cd1756213442a8079017e277450685d10baa03a205fc9f313c6174203ccaef15a22b0a02ec08100c606f402e8ba50ed220dc3f38a930dea0f1c3da80cf0d1901765d88ba301021a9441b8ba500321da413d8baf0526018c01582d10a2a01741c08079121205843b489f313c602fc01586a505260cba05fcbab109a215405f416189d21f340a08bab015a0bd458982330fce13e44db816080bb20dc01582890a2a0b445d186a5037a114c328852d0f4e2a2c0ec86210726258c106890900ba28142748141117620440568477045e30541fc821105fe0cc44a9420d9746098454988bb076a08bc27c820c80f32e8c03c82610f9a2eaa02ec90907460a6c02e8477095108363e584b282c3018c149828917462ebc3528837065e01f45d589ef0e8e0f1c092820d07c20e4c1aa81610cb10cbe5d187cd09d227ba130c449087a256a040c27b174a018c00c832f0b6a098412f808115522e92040cbb105260a24554808105910cbe00c827b0526018c1978ba504f62ebc17788370ed2018c5098bab06b6018c149827b175e06f41bb856905e2054c10183f886b72ec4439835a865f0cbc5d28aa8865f2ec45d2802b15522e94144872b065d02065d782d10ad20ddc52c81e31516134c040432f975e15a41bb858308aa054c0bf825503c62a2c0408a770591020626a808100ba0dea00ccba50ed220dc4f7843f0c222b6c3e0801908120cba1adcba517622b543b48837167a0f5c51f835b0cb62632209c4131749121e18684170add10c654e8a8b0fbe0eaa13dc293174a09ea210c4f90bc909ee5d18661106e018c210802b04f510862ce8bb084f70a24308827a88271cf431d427b93d21a9441b827b0df10fe63d3835886cf0d642864157975e0b442b483a4803327bc352829300c6006436f8ba302ae0344144419589aa11540ca8585098902965d180a5029e121a190c9f10836276a0c1c97303050b2628a8add108e2b02156c967165d09f61bf8417161109ee0ab876e84ef3cdc79f420d874a23ec1cf8ba1012e281441b8664840f14b41a1418795ea1cc20bfc4550965042e0ae83be8207238c4f883f913a503fe1158e070f7d03be26c8bb081b311742de408b9746))))) (q (q (q (ReplayFast.packedGroup 6 0x1dfc0cf825d174500c6347891b0a5a058c018892e813f02cc0028405037a00645d580f70a5a1f7c46c802b17460a2c315809f024a0e4c09680f717560064002840506ca16442c18580825b2e94572873d106a2cf43d286f50ed229240b583ab15ee05bc4838449127224fc0e940f7800a17245d240b3975610142da8245049e16bc2d380b3000a2e9439e8835056e101429687df003200ac4628ae502d2164407b882f0c722e8c17987f3023103de0158405049218ca059c005080a16e45d28ae501ed00c624b84950d1100665d0809f000b00640028283176200ac3528ba10c5610145d18103016200c44628ba504f500c651280ab0a5a163c0ce884b0fbe1d2c4fb814f008211241dd89671461006600282830f662ec40158405003200c45d7877b11b202cc5d28a32816718cc48d89f7099a277a018c405000a2e8c081828301622ec4015801902aa18ac0598031174a28ca018c0d30061040e299856a81a7144c2b6842d0b8902ce5d28019080a2ec40028ba3050600ac31580b102aa16bc2d38a33006302ac2c7819d10961d2c04a83e5045100663d983f1174200145d88405050600ac0de8031174200145d180b11762101412682830f6606f4296858f060e2e9446c80b3121225f44bd806b0e4a1cbc3a383d1003221b4542803301a6184a059c405174a14b405940318a5a1f7c1578ba50061032621b84ce81672ec420288d9174220dc47280bf06b501ae4be8a7b04dd0016202887f0a5a2e940358baf17561ecc5d8802b037a00143528ba317420a2c31580b3000a1a945d08ba30f662e942028bb1005601ac43f828b0c56032448488b90206067c4fc41038a5a2ebc1ee8207090a120c38580d681932ec40158baf11b2144c29687df17460a2c31583930dee1c7c14886330fe6173404a80a70926022421183f50c5a121424b40b38166242445c89cb138a26fc397812d14c2067c2eb83850562081c214806304720da456d81cb127102ce5d8802b0a5a1f7c5d08ba3051618ac5d7839301661bdc38f823b04e209cc1da82910fe61abc16e857681672e845d18bb111b21bdc1da85cd0112046a03ecba3051618ac296845f088a0b040a683f9015a0512002cba5106a1ecc5d5887f1762101429687df00d600ac0de8ba3051611fc03e8103000a23645d18baf176202cc484813113e213a42e68811076a103a059cba30c46032434385cd076a13e45924005880a06f45d8802b10fe2e9441a87b317562e8c145807d0a5a1f7c0358baf08fe0e4c28a8add0a26143c46c8159121225f44bd8713026227c427484090b9a20441ec8343045e1644059819f000a1d54338415997460a2c2968baf019223dc2e683f9106218cc592857909f2228441e83c1135104c64bd897d0e2624245d783930fa6108c41e822f012e13e400285e5035207141e340f7826203da0a2c50f0a262e8c29683430c6606642bc88a1125d040e5d1828b0a5a2ebc2dc83730836128c34d8715092e051203ec405037a2ec4015887f174a1ecc5d1828b08fe14b43ef806b175e2e8403e8405176216e40b98ba110fe14b43ef806b175e06f40158ba5106a1ecc5d58ba3051611fc1c9825107d6233c30889ef11ca025c1bd89d509d224242118855141a298c1ec881106860ed4117847701660f2c2c8819f181e0bfc33f8333080e1dd203ec8d900fa2e8420281bd00562e8c145847f0a2a2b740b980d506e614fc21e8947182a298c47c407d8a1a0a6c168865100fa056c130810307f205642b6830a85372e9441a835a82b71ecc5d28909080a21fc5d1806b175e2ec4168852d0fbe06f40158bab051611fc1c9826f02b627c4274881114c6164458b415b921220d414d8421074905665d18bb10a5a1f7c5d7830b0e0a1644259881110960de405388bb1352016c0ad81590a120842185cba3061616821fcc5890c310f561458baf17620ddc1d081d9168201cc00a805b10f21b4a1adcba10d4a1da40f8426f8d4a1ecc4be897b078e1c9400c826e86170d6c1fa426f8ece254207bc6a5118a20d43d989ef06f60fe400c80f6829b1114030814c84932e8c2e683d50235082e05682c080d701ac5a140bf8a2a1882035cb3f17561ecc5d8802b080a06f42da856f04922e945d1828b041609bc035810f0fb209c42af830b0a5a160c05f82910fbe18cc3f980a30aef173449784370a13133c24b42fb92ce28c443f84490b9a2242124c56f080a2ec446c8967005608ec124855100d60bec42e8a3110fe1124284863280d710142da8b3f0f662ec40de8ba5021e1f64409851515ba01aa2b7cba1106e19845d086a50bc1157e56d806a82e7145456e817287772ebc5d180b10c6605540be83e5012a0eec211842d045115061b9802d104914de04a87c6899b2e8c14a84a2860f114c2c782e109a613320e9cb3d0f6614dc31281d314da239c1834227938e2d3c113453f9746017421f450b8f8a1b8a1b2cba30a5a114c259806106c913be7678ee50bd62b9a26fce051c1d136620d87c880d727940354327975e0ddc2b48327002e007426b842d0741135e4628baf06ee378c00b801d0c0e0efc3cb835d127e02544878b2089973b643c444c5888e2d4a02ecba300a6017423f44c38b222c5a13dc76915b609ea1eac9f109d1054e3ea8a3502a500e679b869900723d0a161cf370dba1b647a183e71e42) (ReplayFast.packedGroup 6 0x10647e38baf0ad23fbc7918d53112e00245d18dc3026a18dc5d2828b01a2209c723889b1c0a1efc4bf809d1d9e233c56d834108f6031c2fb800f1e6e0f9c2c1862b06ee016436c802b08ca1bc41018ee509de386c76c85eb0ee61e246e98f2b1e7e03c419f86e70222163407a8d3d068a17bc2b9869103fe2ba434b869501da3d8400e84d8822306fc44281f30d5e1f7c1c940f5822603d2063c5691756031c232838303c9003e0048ba301a228445d788cf12e60c84145845502222e8c0688ba514222ebc467897306422b6c22a8569051606fc0db81bb03e60d2400741118b1a25542ae82010406154431587d302a211dc211877d01fa24ba07ac1110e1a164a04ec455175e15a40048ba30516034421482d107ea160c3158377012a024c23b8157005e1df41f183df0a4e14e4442878b0b19004e37082288013002400980050d15004e09280f5000a002404e8ba50026061c031814281eb2e9404e80051756002433680f4813b04942968009013a2ec4002895d158e2e8c50888d9034226d408e819d0bce1614504895909aa0d54097411d8012001408e8baa825f0f240be40f5825e03d2092cba5031d04565d18295015618ac11781950fbe0bac1e487b5117a2bc205bcf2b12ad00260048ba4805714ec5d18255088a173423b400994662e8c004809d176200ac145814d17460a2c04e8bb1005618ac0c78005013a2ec40048ba300c20a2c2298241029100be3ef883c801321fc0c7883500120a0c0028a11174625cc46281a105762ebc217809d1762114c05b802f047202544fb814f014a04541ff8063057e0bcc56d882f0c72069c39783690f86214449c402f9746001415d818f118a25cc50881a100120a0c5d7852d033a00bc0ce852d013a0d0c5d840b7831e23140028973142202745d88baf085e0aec5d181a100120a0c0ce852d005e0674296838480db14542564009800a1ecc5d58b67001228f2007c7df0c5620f2004c005001e0ff44f0818f175602dc0988adb0a5a2e8c50888c504a20a2c417882b000a1ecc5d58b670cea20d4004851915de04940cf81e109c201b43e783bc800f3f1c53e84191746209c6a98f23175e0f9c36d89a30dc207ac00386b2801f063c5d580b7175e02745d88ba3063e02745d8800f122a1cbc11b8baf106a2b6c35b87130c720bcc231820305b904c60de818e816f063c2da800512e62ebc04e8bb10caa28445d188c5034210bc14581bd057e0dfc007823f115602dc3a3815910ae0b641d087150d5608f40c58369026108fe0c7809d1762001446282bf175e0dfc4b98a11085e14b411f4241974611141e789f482a311545d1858307660ee41d784b11352054423b423f88aa2e8c3ef85830742014c20a420d8dd60832114c773045108ee77286d50bd501063ef804084531b9c4d681c9040f29f41918fe7040d089e3738a7d041b07247f382db040f1ad40d241ff9eaa08fa0f7cddb069907ae19c86e883b73d147ad41d38b7e1b220e5c5bf0d8d072680d86ba838b406c36041a5a0361592005c29d08f20a846ed8819069a383c2f6897f14d22acc7a18f59135a24a47e98e2514be3b647768acf1e563cfc7aa899b1f763f3c7f485c71576002c36386cf068211ec36c86e10dd6090c17b81a5208906ce2c88860835b2f8c0f741a98a520fe2096c12d1761066632f8bae82e7076c5d7413f826a04fa0b5c7ab041901b60368ba4822f2b5408b40d38b4e034a087c10f175105a63a28bb0823316ec31a402f805e054446482410231056e22980bf8a5a02fa0accba302a2014c1444041974602c40558040829314ec0a440079c0a001a0a2c017003a02ea095c44d0a7604ac0c987d0813b2e9404e85dc81ef3b3c265409d81ee027400285b305f9027604e8ba2825b22245528616813b027417e8004813b2e94572814511161cf45a6809d08ba137204ec145000a02740e48158813b2e940a2812d0ed202720accba50e7a20d42e187b115ca089a04ecba515ca20d439e816f0a5a28241758b4d013a222c00287b301ba06b419581470a7a0e220a3c16f01ba06b41184145825a03dc1968bae82630db4270893a825b2eac00287a5041904965d587a506c503de5d288cf15522e9441a873d0b86001417e88cf0b920e2c07b87af08ce083424d410993c2276a07bc6790eae08b2067cba50c1e1d4a063cbab033a07fa059c44d051101ae0bb863c801321540044005880a001423387b30dfa25ec5d2897d0e260e645d78ba308a62ec459e8a49121220a4235846913560a2c035862b0e7a20d429681bd026e2b9433488870b8626343bf8239033e07ac0ef406b97422e94202800508d22e8c23387b308a62ec459e852d037a2cac35286fd12fa25ec035872513f21fac0678bab094e1c9a04fc57d018d00165d280050ed206ca048c79b164d00c65d789670a3900a60488210803311344974005880a00c40028029175e006424d8256803300a45d780050f4a259c3588029175e1014018852d0fbe00642c184b30b0600ac5d1828b06aa18cc17d80a7028d00c600288d9134a2e92014c019000a10140de809f05060234018858f005200142e48ba480531a3c48d852d091212542868703042200a41d64031800a101404f8019011a0a0c12c85af0b4e163c0188405013e138c0028a9312f625f40b487b304b22e9439e87130212)) (q (ReplayFast.packedGroup 6 0x7d4527412b9b8616ea02acbaf0f6a132457684770b82015404a81fb0e320e6a094cadb0a8d04964b98a56815f2eac5fd80bd033a02bc09c4121811a024c2858baa823b0b5c1688bb10e7a2cf418e411592e604ca089c1bf037a2e9441040138db2004a088c0f10652089a085c19309ce0f72048c95d0121041e53e8fe70d6a1b6c4d186e11f7607ac7e7835681232dc4048400b8566002a07ec7db0fea35441df828b0299015e3cb8057072503d656a873d02ce24e457b81770a4a05c41b7878e81b7370c2dd40c98ffe1e72063c31b116102ee5d8875881732af4085844a816b1a442e381ff10d502b64638750814712d4576407b88aa13b2039c41d06121042025c52d06b2294200acba5108206ac0b782c8800f2e9400a85b50e56001c4b3804b1746005460180070b6e1c9c2c1828b01a218ac5d28af90892173403d817f045e2cfc3d5823d00e501ee0038ba517621cf45a68afc80e71f642af404b802a2e8c6018727174a00542da872b00122e8c14580d100e60e543ff87290c5600542db85a50b5a300c2da80070b0601ec5d8845502fe259c2ab85450f56012c00380150b6e1a2a025c0a30e7e0d7c3418097101624cc05684490b9a012c23b822f02421df425887df04220ec4293805b04da13fa056c8d90f762e944ed89e70c86281a051c583176205fc22a8ba30516034431585a50b5a02d40b4847709aa028c059407b80122e8c14580d100e60e543ff80150b6a16dc46c8007174a2d3456a8443037201ec3dd87ab0f0a023e3218a0680f725943654073802a16d446c85a50b5a300c5d280b90e562ec40db81bb069e06fc5d1828b01a218ac2c1845500e605fc04780ad045e11dc3ef84b10a4e07440f984ff13ea2b742b083a900f612aa05ccba5002a16d446c81bf0c81020e0ce85850bce256404140159746002414580b9002a03441fd8bab083e001a05ccba5002a06f439540919156284406d402b900a289a00ac009174603441458007174a2cfc00a81c3037a1dc4296839507f60df410187ff175617f43c0802b17621cf4048401580122e8c1458015071e15741c880b8802b001c59f800917462e9414580d111b202ec0048ba301a223641458583001e2e9422a817f018e160c0bf845517460a2c00780d10c5606ec00a888505f2023c05682690ff208bc0aa81930679031e394839512aa09cc100820301661f7c3da8a0681772ec439e8ad50f221b2c42187b90cae09d41ca40b9910a2552059c62b17461fcc117892f0b9a03243be401597460b9c3be801509aa23d2048c0d1051606f41fd8bab174a0e543ff81c30a5a119c3b8820303f617f43c0802b1762110c2c18ad50abe187451780010efa04b4048402b8056157a048cba50a2e2b540a3407397460a2c068888505ce1df400a80b280d71b0c2f540198dae17aa003c00917460a2c0688baf000e070c0de85b50e520e543b883fb0ffe09cc0fd8203175615742a8855b0a9a006418b829900d601cc5d2866d0e7a2cf44d988b50dca25f44bd823305c61a82039cbb10a420242035c009000e16d45d180d10ee2156c14580190aa20a6403081bd072a09cc095828880332e9456d800700122e8c06885b50ee2156c145801900d62364315854d037a0fec5d5839504e62e943368af515961dac1e388d9037a2ebc29684bf00e60f5204ec533052102465d782790fd20b1c49780fd020e108a039ca11064101ae00480d10b6a1dc414581bd07f62eac0fd83950ffe2e9439e85490dca200c4048b3d174a1cf41288ae5119e152c035860f0276024431e406b8e020e1c3aa4019800e00245d180d10b6a1dc42a6855b0aa2080c14581c3175e14b400c8bb10c5605fc3ef835509160d7200cc0070a5a00245d180d10b6a1dc42ad85510aba06f414583fb1756080c0fd839504e6070c5d78ba50a92202c03588290c56003c06b822f035e064c1738019098d01ae0048ba30516034400381bd0b6a0fec0b58baa805f05c4035402b8c3a186a003cbaf00122e8c5d280d1000e2ec459e824b005e2cf40048ba3174a2b5414580d102d61eac315802b072a15240a5880b0ed61d9406b88b50e3a1f2c46c8681105a08bc0c981d900e61f1c02d80b508de1b4a017cbab005e12342aa872b175607e45d1828b15aa236404e402f974a00ae56a81bf0a8d00560e681d10981003e2238778800f2e943958baf0ad23fbc7918d53112e00245d18dc3026a18dc0e58ba5051603444138e471f8e106422a800f0b6e300c2d685a51ec2005400785a50b5a11545d1828b01a2153c003806102560a22003cba301a2233c007855712e62ebc5088321000e11543e98114800f00245d18ba50172374c6e1800f0b6e233c4b18d3d0bd6286c7238d53026a225c31b8e050f7e25fc79184ef1dca12f4767834108f6383c7b085ad1fde209c5d58e1b161617dc0b583451db217bc7d981290ae61bb434981db135a0c9c00340159e6e1a041f388d90b0618ac1bb82dd00563b9407a8baf06ee2e8c14580d10c56160c22a85690852055c0b980bb005e0f8c23b80150a4e228406340f59d9e135c56d85eb0e6a04446e986d5072a2c1c23d80f5158a1b647028d3d0bda0c94143897f1db6116c2b984f100723cac3498691135a268c21940c78efa24ba05cc00f0aae2ebc2148173174603440a88156813b20b405c400f88aa) (q (ReplayFast.packedGroup 6 0x145c54e87df013e14543d5859114922c5c051806c813f12cc315822e80973c8c00381010012391c702823b08f62ebc2148bab0f560f9c0168f61164a1c7c10284b3012a0efc20c8fc717561eac37d8fb302a23cdc36c86e10dce370c150829f045625fc2fb8e1b1dca374c0a687f5158a2af458585ef062211cc3b98f2b135a3cfc53e89a300dd003e0898009001e07ec3d5878d12a9003e5d7811300960024141895503ea282c0978267001d012e5d78009005a3c8c1f3804b000e027c7b080ab1dca370c1508e1b175617dc0e980091c8e3b3c39a85eb0daa11ec00389731e6e1b6420c8fc7167a3ecc37086e7025618dc115897f09de1dcc4d68a7d1fce071419181a50b8e1f8c7dd89a31e7e3cac07b8b0b1c0a383a055c9731e6e2eac7238b2b14922d845ab84b31ba604ac70280b4801f09cc2c7819d0e9602340558283174602c40078155016609e41f6878a816b10647e38dc3054218dc115897f09de1dcc7728e1b175617dc0e98ecf0e6a17ac36a847b0db226b419f86e7174a09447078b0b01ee3cac79f89a315d23f9c0e28323034a171c3f18fbb1f7a3ecc34a86910ae617bc40c8abd146a1f541df899904722784152409f9756001c371802d00963d8459e8fb3175e00240038f231dca370c1508e1b175617dc0e98e471d9e1cd42f586d508f60f9c20c8fc702a23cdc36c812b0dc218dc373822b12fe13bc3b989ad14fa3f9c0e28323034a171c3f18fbb13463cfc79580f716163814707406f9f763f9c3f181c50b8e0694191404b809601bc5d28baf085224243e9809f01a22e8a04fca49096625ec4be851711b22a743ef822f0c560a2c5d1406f800e2eac371404b975e10a41028093167a3ecc70283e71e4600b420c8fc702260024505809f0a2a012c2e9806f0ee22e8a04fc007020200247238dc305420a7c115897f047611ec5d58f611fde374c0a681ef1c1e2c2c18886db0dc2083453e89ad0ee63cdc0a8402d800e00b400480df02262e9404f87f106a60e6204fc09f033a163c0048113050600b45d28007016a259c05f81fb14e204c205fc007073102d601680070f560e6204fc00717561eac1cc802d8012037c0898ba5175e00b404f8629011a1fc409680c6813f02fc0048e471b860a845d580070f562ebc01683191fde106c1b9843901be2e940a888211e6e374c3b5876505ea0f1c2ba8fc70e3e1bec1f08419028a3ecc07e8041975e0f9c7918ecf0542386c5d585f703a61cd431b822b12fe0d0423d86d9029a137c5858ed901021dcc19486e703920c8c0d286b51fce29f40788f3f1e56116c2f78e05157900765d587ab0bee386c7678e0f16163b6404086db157a17bc22d8f2b15fe26b419f86e703920c8c0d286b51fce29f45748fb31346028413b4017975e106c0a38017003a054c3e4869b100e13e442c402d975e0dcc20d800901be044c5d280b5011a00b402085b901a60d4c097812d0a8220fc21d812515ea21943b587650aea027c3f2866e824b163c267891a816b2e9456d8007175603cc05f80071f8e106479185eb1dca3b3c0048e471b860a8470d8bab0bee074c39a86d508f62ebc1f381511e6e1b646e9841b028e0dcc0898e05053e02d479185eb1dca3b3c0048e471b860a8470d8bab0bee074c39a86d508f62ebc1f3829f045625fc27786db1f8e10645d280071ba61eac463841b028e164438f840f024a16044be897b04463cdc7d98853077e1dcc2dc87f50652383c3738b0b01ee3cac79f80f114fa3f9c0e282db034a171c3f18fbb03fe1a442b985ef157a206205ac143045612cc2dc884b12fe0efc00184ef0fea1dcc7078b0b01ee3cac79f80f1067e1b9c0ab8e051f8e054479b8ba51ba61eac2fb8f231b861ffc05a86e30f02270440c8abd0bde15cc34881ff15d23f9c0e282db034a171c3f18fbb1f661cf437282a482af16345d141439e4617ac7728ecf0012391c6e182a11c362eac2fb81d30e6a1b5423d8baf07ce0a7c115897f09de1b6c5d28dd315b63fbc410814f028503ce17a866d15ea03cc3b58892816b3f1c7918dc3167a3ecc53e88191fce2af40e285ef05b615cc05a81a482a32d9c092414f8eca1c720a6cb071aa5052e17088f8817f00245d28007017e052c0a68bab0c52259c2388acd074e29c40b0414d8f560e620a5c303087210745d7814706321cac174853b0fbe0d1c26982ca82873c8c0048e47053e08ac4bf8a69156610647e3800717561eac5d783e714ae1c7c37d86f716ce3ecc0a28f370fea1dcc707832916161b9c76c81c91dda0c8c56780b7816e0692098cb3f164a2b341d381fb1512178c09840bf974a050c05f8040828702fc5d28bab02863cdc00387ab0bee386c77281010bd61b54463841d0012037c6e182a11c8e3fbc6e9872b073220845038fc7175e3c8c3b587650f6a10641f3837308f638142ba84fd0fbe1f4c36c829f04461f2459e822b077e3ecc4bf87f51c1e2c2c188877306521b9c0e48323034a1ad47f38a7d01e23cfc79584730bde0cbc145862a8083231c3958a070f6a01020a3cbaf06e61f4a0a1c00716ce049209cc28b0be104ce3d5881716ce033450c8baf01260daa098c4f3140e1ed44ac807e80ab0a0c0ce8adb118e20b457682b1175e001c2a38a070ed61d941fb8a570b222d9c2e0805503ea0b1c108805b174504be138827e825b) (ReplayFast.packedGroup 6 0xf1c051402d976204dc1eb8a3f0e7a2cf437d8033038e25f42818517019216345d1401b9b862eac0048e47002a001c5d2800f118e2b6c42187ab1f8e006c5d7841b1dca0a8470d8bab0bee074c76787350bd61b54791847b118e005c79b83e70db2374c56d87ab08a610640a38fef0a8e1dac3b2802d045625fc2778773006615d40a68fb3044607bc19483bf0dce2b140e48b0b064603dc05b401b976204dc1eb8a3f0e7a2cf437d81c7006625f4281851700362e8a016ce05053d005e3d580a116ce2ec452b845312f225dc4294015800e2eac3d58399000e2eac3d58fc7001e2e940048e47005a140c7f78049001e00b42818007174a2eac3d5804f175e001c5d2800f175600b4281804707ce3cdc00485a90b623fbc214811d1e4604043d585f71c363b947e38dc30542391c20c8e05002e0a7c115897f047611ec36c80151f6623645038dd30f6a1fd47078b0b06221dcc19486e703920c8c0d286b51fce29f40788f3f1e5611cc2f7832f051600fc387812101260b741d182530c89013e5d88b3d15aa151c3b5876509f9012646c81511e6e00cc7d98bb1175e0f9c7b08f230202370c15084191c0a0a7c115897f047611ec36c86e10dce072419181a50d6a3f9c53e89ad0ee60c445858e0f0b7500ce320876b00650056610845708b22ebc1b980df0f562cf423e8481078a00542ec88830e1e0c243cb87fb009e06d41c9404788521eac050813316ce2ec456d870f14ae151c1198434805b001c5d28bab0f56002446c8047005a23645d78007001e2eac0a883e71e6e2e94791810108a6381411d847b0db2012411a812112f6214a024c0091c8e370c150829f045625fc00784531fde106446c8f6107ce001c5d587ab1f8e2e94387823300663ecc370820d14fa26b43b983111616383c2dd404797621cf459e8ad50df618fc0ea884312fa25ec28b80c90b1a2e8a019cb3d0c821d9427e402d8012001c5d58ba50f56037c46c8033175e001c0078bab11b22e943d58453140e1ed40168235024225ec429403397621cf459e8ad50df618fc0ea87071086071c025828b174500b60078c2108ae11642298baf06e6037c2148ba5000e1c3c1848073110a08cc02781290eca13f41e385750fae1c7c3e483a9091d00565d781bb110a0d2c3a0400f974a003c00a800717622b5459e873d15ea2364565876b0eca13f43dc8822802b003c5d88b3d174a1cf43838ad50c7e044c02a890912ce071c5d7897d0a2e00b400a828b174500b65d58283033a163c31488d90a8e20b456586150f8e289448d8033035a082411c83e505d62a8c553807d09c9005600a80d1174500560078bb1167a2e9439e870705ae01544b981c712fa145c56a854712120024089863f03aa1eac01685a711b220b408580c9149200544b38089175e2f64214800717622cf45248ba30c5620a41d58127072608bc5ef8493023e0e7c06b8047018615c419d804881132ebc5d1862b1052046c117407d91e203d202ac00f000e2ec459e8ba515aa044c52b86fb0dc616440fd87b90f6e2eac141819d043622344f5882d12b201fa025cad504ce00b413a81790a2d00b60648266803703242c6400f974a003c00d800712ce2b3457a87a90043145c432401f8f721b2a00dc00f174a2bd400d897d12f6145c432401b801e001c52b8b6517560a0c50588d9175e2e8c00d89f7014a02541f2808900b6108c316819703ea097200dc007001e2ebc505811314ae2d945d58283174602c40aa862b0b222e9439580d300362eac0108191042a01fc11082250a5d006e183822e801f001c007862917561eac1cc800f0a761f7c00d801f0059006e5d2800f175e012c4be897b0035012e007862917561eac29d87df0e3e12cc016401b91b2214c003862917561eac29d87df174600b4068801b096601f4261402d974603441aa808a801f003c0038967167e2e8c427400f8096163c0ce874b0506003c5d788d902262e9456d802d105a24244be897b0fbe2bb41ee87c710a60e4c26880a9012a1f4c06985af084a058c065402d9b860a84025811300120a0c01680071416381414f858f033a1d2c5d7808d001e0f9c79188d91dca10647e38f61174a391c56d85eb105a374c1ee87c70982053405481ef097a1efc36a897f08f6027c37d80550852001c592882d0a6e081202acfb309de1b6c37086e700aa034c2d781630775015646c84191f8e001c7b08fef03920c8c0d286b51fce29f44d687731e6e1c2402a409f83f61eac05e404b974a00b4003804b17561eac5d783e71e4623647b080091c8e054479b8dd3014625f44bd851710ca2bdc04f801f01563c8c59a812b1c0a02d2055cb2b16ae04ac70280b4813f02ac04f828b1745027e46c8bab174a2b6c41687df0f56027c5d78007005a236402580091c8e3c8c1f38bab02a23cdc5d28dd3014625f44bd851710ca2bdc7b084f9166a0b3c059409f9492027a059c12b1c0a02d2051cee51b860a8470d8bab0bee074c76787350bd61b5423d86d9174a09443d584191f8e3d845928a570df6053459a8b611f6607bc37086370dce08ac4bf84ef0ee626b453e8fe7038a0c8c0d285c70fc63eec4d18f3f1e5603dc5858ac51bc637943cc89990f3e12bc084404b80962e945d7842912121f4c5d581130156028c1458ba2815703445d140a3800e23644bd897d10a6)))) (q (q (ReplayFast.packedGroup 6 0x2c4142809f118a17ac4f78fef0066026c0468fb3175e03c47b080eb055e0bb4532404d80aa039401c8ba517462e840588ba7018617cc026806f08be14145d3404d93de2ebc3308967167e217c0268b24808f2ebc2fd887b150d003e7918baf1d9e386c69d8631175617dc0e98735174216ec31b822b12fe0d04534847b01e2011c0074039975601545d28011174e015472380e51a7618c46e980db0c6e08ac4bf80571b86206404081bd174a17ac7678e1b175617dc0e9873506823b9453486d717422e8c6a980f5027e3d845858ed901ee0b0c01c89ad067e3f1c5d089ef174a210430880af1e6e026c059867b01e502066e18ba50bd63b3c70d8d3b0c622eac2fb81d30e6a0d047728a690dae23143d58f3717423fbc395809b00663f1c5d78f231aa63ecc20c83e709de04fc36c877316160ca407b86e71e560724063820680eb3f1c79b8e471f6629f4076867b01ee2c2c7028e0e80af2e945d18081174e0a2c0de83350bae01d407a853500c211140728ba10f4e06a402b8ba10c22259c462809512b5015e5d7845f1356062413180c500ae037c18b8adb01fa1262040c0551746374c69d8dc310322e947238ecf1c3618c45d585f703a61cd45d380db0c6e08ac4bf834117423fbc04d8f231aa6016c23d813f161602040648b65010a295a064c09b175e2e844f78ba50c22210405780b31f66023402a80e5001e0ba429d8f61062a2c5420680c881fb23144a380d481eb16e441c40f395d203b2078cbaf1e462acc007cfc70832003a076cfc708321b9c01640dd8d4623144f78bb1167a0054116873b0e660a5c06e86bd0c01011e040804702322c2a074c7f710e103965d08bb113de2e944208611015e02ca06fc3791405035e59e899481a706fc05540d185062a22066c80d02f6060411840cb974a2ec409b887d016d0326145888504c617c44d5405597522e8402a89ef118a0f340648005174d032602a88c5174227bc5d48ba50c22101c0548ba70b6a0944462858317460a2c0de8727130a09ac43887ab1212259c456886f175e283450b85690eea15245d840a9918a023450380851226256a02acba100aa2ea45d382bb000901ce79580a9135a3cdc1f3807280ab2e9c5d18ba500a9026e5d08ba5108218444f780af0cc2165c04d40c79e6e0f9c15440c3908a0b3204dcba501f6184456d809a817f2e9428b81f08177158c1c040b7974a145c05540b5918e294a059cba50c222104209849d0a2d02be5d08653080502ae1538ba481530f9c57f40419e563cfc0ed80f1067e1a440ff8040814b18444f78821119e12741ba8516814710dc5824043974610f40218a4b05ce039200ecdc31a762e84200801c812b245c56d874e81270c6c29d82e913de2c5447f408d919e2b6c06a408b97422e9441d835a81132cdc074408595b6053c410407d826a383c69d8ba11c4a297c325830f003901ce79f810680ab2b6c02a808480df27bc01288cf06ea214a02dcba30516038c1054055919e210a027c29f039500fe79b8f2b007200fa025c0eb04f9012645289a6808f35a46b3815d0e46048a020c0ed041d00fe79f8110805b2ec47d9841900dd009e52084e907b1007e1b985b9090d00760ee8344803725cc4c940139e462ebc11d8012802f052c117401592f61142009c31108f6003a008cadb01e5003e79b83e7002500267e38bb11f661064113400791b200245d2800f00222bd450380070a0600545d5886903f621943b58765078e1bf200ac0f315b5004600380150e2200240088bb1002a001c5d289670eb62eac1418b3d001e2c9456a873d0176210c00d4015919e00440038bb1167a2e9439e870710fa005c0ce800905062ebc0078ad50c7e005429d88430036033437d8b2b0b2a2424174839715da06ca00dc1fb0f72255428186ca802f233c003801117622cf40078bab0f562e9439e87070dc6071c56a81d50c7e0024421897d0036145c28180c90b1a2e8a008c015002205045d54011800e00443d58398802300540a080071756003c00b8ba500222b6c22988210eca1c7452b8b610ed61eac27e8b351ba6233c5038dc30542386c2fb81d30012391c767873504a22ebc1f38f611e463fbc20c80151f8e24b40a6812b13b618dc4f0822b133225fc1a0847b1c0a0072008c007001e2ebc22b845908a600545d28011046a04844bd85171041005e00a814111b2001c5d587ab175e106c00784531fde106400a8fc71b862e940048e471ba6005c79b8439028e00cc7d9801f10421dac3b283c70b760f841df8040803f2ebc1b9841b028e005421c82e9001e308422b84590a762e941818011059604741a387410326103c1554015801e2e940038009002a007c59f88d90732282c01382830b1e06741cc87ab08e2223446c8453140e1ed421880af0439009e5d8898315aa2204421801b0a060d4a00fc009002a0a0c0078ba5000e2ebc56d88c71086007c00a8283174a2b6c00788c7105a210c0ce82b1175e0234387805b1745007e5d8813707ae28fc39e8b3d10fa023400d8503004e0d4c02586fa8037007c019401989e2006200ac00f174a001c5d58015118e006c59f81170dc62ec44b7896d08a6214a00dc007174a003c5d588c700122b6c42187ab005a006c5d78007174a003c5d58015118e005c1f38f231e6e374c56d80091c8e114c2a3876b0eca) (q (ReplayFast.packedGroup 6 0x2c012800903f22eac339810d174a2b6c5d48ba1108218444f78a11060201340c280488017002c00680b515b62e92006c009001600345d48ba1174a184442089ef015e0132005c00b01362ea2005cf37001e17ac7728e471d9e34ec31880250012381402787350daa2ea40fc829f045625fc53486d7175e0f9c36c8f2309de002c4638fef1f8e156c2ae8551175617dc70d820103f62e844f78ba51b86005c0548adb0f822e9c6e98bb11746354c03e801d008612cc07b85ef077e15cc41680410fbe24dc21f400b9752026c0078009004a2e9c69d8dd301b61bc407b852d174208045d189ef1aa6231c7e3855b0aba154479b8ba903f22eac2fb8e1b1c0a391c2f58ee503f63b3c5d78f2307ce20a40058ba3174e0a2c29681bd008610f43e3801703262ec402e881080173d841ba867b01961f7c5d28dc3002e01343e08fb312f6181c7dd89db001624dc3434009974a0094013800900222e8401185b91746094c1238adb17522e844208611174e0674463802513de02bc416885305620004253402780222ea40a88baa804727bc1fe40118022026c5d440118022008c2058ba480473b3c0078ee51c8e18c40118e05053e2e9c06d87bf12fe29a479185eb009e1cd436a847b00222e945d48ba1004e015c5d84023801e391c5d486310022374c06d863701fe25fc6e1881900462e940138ba0804702045d84011804600940088ba1001216e45d48ba7006a2e92011c025002200e45d1401180223cdc5d783e7001e3c8c7238d3b0c62374c06d863701fe25fc27787730bd63b947678ba9175617dc70d81d30e6a1b5423d86d9001216e47b089ad067e2e8446289ef093e354c7e38ba51b86206409f8b0b01ee19ec57486eb016600b2004cba900122cfc5d0866113f600945d28611108204145d281fb118e2b6c056828c802f2e944208611118a27bc59e8ae50e7a14c437283e880132e9c0118009002e2ea40128ba1174a00d6462837515ea2e8c4f7861115b6008401a897b12822114130821e80470024008cba9175600445d240099742005c00d8017001e23145d0802306ea3fbc5d783e71e6e27bc7b08f231c8e17ac7728ba91d9e18c406d863703961cd436a847b0db238143df897f09de011c4d6833f01660022011c00f1742005c5d18f611752009406d80391756008c01d81fb02c900ee5d78f231c8e18c431b80ff12fe13bc02383e71e6e17ac7728ecf03961cd436a847b0db226b419f8075176100e65d381f503ee06c4347821080472e945d0801713de18445d48841015e2ebc0078f231c8e18c406d863701fe25fc277804707ce3cdc2f58ee51d9e072c39a86d508f61b647b089ad067e231401281fb15b6023406683690cb6167c03a80dc802f2e845d28611118e2b6c5d48841002e2e9c01c80230ebe075c22781a30e6e0a043248795105a216a011c01717422ea45d1803901f62e940758ba917422104308802513de060c0468afb06d2000401187a30162124a01ccba91756054200bcba51746005c5d380eb087a02c401281f703ea187c0e04017974e2ebc7238ba917562e84308802503f62b6c4638ba313de0a2c47f89470a96005c42080b30e7a194c33b4017976210f46e18dd310322e9c31885bb0c6e03fc4bf8bab06e6003c5d48011010206f42298a630a5a01743ef8016801f003c04d8ba8806f2cfc5b382ac801f022c5d0803713de286c01b8ba91742009400781f917562e8c4f78ba700c207ec22080eb0e9a2e943088adb011a265c0118b6700e20da201bc037175e0094007820104062e8c4678445174227bc5d3806105160ddc5d485510eba2e943088841015e013400089ab110a281c21587b50fba0f6c01d8996801f003c5d28ba7006e2e840348025001e015401c8bae80d3030c037400f975601a400740718346113c275849080d32ea40a8400f974227bc5d58037174a2b6c5d48ba1108218446e180551c8e3fbc0078ba3119e01a2007cf61014a233c0578fb3009a354c07c819b05ea256c5038991001d01a65d28adb17522e844208611174e02bc026805b0002221409c809280730c5401c4055975200940fd8ba117622e9406588410ca6167a026cba9174203ec5d2884115f602fa01bcba3175e01345d080250bae01c422f89ab174e06f403085350516076422282e9174a23144cb88bb151623e401b8adb01a901365d38ba117522ec40698b3d004a07ec5d1886705162eac19a8ba50c222b9439e88410a86033c28382c9110e0c4c07740479e6e0f9c3b94039980220043d140278c0623144f780270d960214046869f12262772012cba1004a2ea415d8005174d00a6058858f12d100960128ba8804f2b9443e858a804b2e9c02a802517461c9c0a84025974227bc5d288410c2202bc013872b00722e8c5d38a6b004a2e945d08055004e1cac01c8ba3174e06f407288450d4603a402385a7174e040c0de80b1050a163c0ce8727013e25a40d883070a5a097457687a10af6184c50c86af046e00a2012c025017d009e01c858f174602c41428d53009a23142f58ee5174227bc0728e4700aa3b3c69d8631174e374c0ce896901b618dc0e587350daa2e946e18819027e17b44bf8a690dae015c2298a13037a0274296857f12361d2c02987c70132134406082a300d2009c42280e902fa169c48f405797422e9430888411746) (ReplayFast.packedGroup 6 0x6f42da80150ee2039c23a826506ee00045d581fd0b0e02c408180bb103e085c2b38087003a144405184f6803f000c5d88ba90e7a2e8427d824b0c7e196c37f401d86ee002c5d381bd0b6a00045d581fd0b0e02c408180bb06ce14bc29180a280332e945d48bb10e7a000c5d0884100162e9c0de85b5175e27a433085ab169a07ec28d80e909ea05b40c68330802f27a44ae89d6802b080c071826280272e94017813b0c1601da008cbb10e7a2b540018af51742210427d863f0cb6194c3808517005e04ec356400b974a1cac001400980562ea2001cba3000600245d38bab03f21c9a001c0090002000c009800b00222e84025801a80232ea40058013000600240008609002e007c00e400b97422ea4005801b00060024000816b0026004410182010041004602c8bb080170004001801300122ea40058bb100b2080c10080211ec234ec6e185bb0c6217dc16a80170de2391c2b48ba106ee11943a186b900223b942788e051c36115420c8fb3174a1a047e38ba71ba6005440c8fef00323c8c011402181d60082005cba117522e94420800300020474004858300261eac1bb88d915aa2e9c421882d05161314070859f012e00942a687e1073a109c005402597522e845d287ab0012000c00988410b3e194c02c80ca802700242ab800300022e8401285b70b4a16b400d8012804b2e8400480250b6e006a012c0270012000c3408ba90b6a15642a785550aae15140008ba1174e0a540ce8727005200942db85a50b5a2ec446c874b174a00640328a070f6a01fc12d8ba7033a0a5405885e701061344029879302be07b2013c0091742009c2db801a804f34ec3188ba71ba6036c31b80ff17522eac2fb8e1b1dca00242da8fef00063f1c5d08681000a391c2db897f0e863d8411d802517623ecc20c8ba51b86206470280191c1e3c8c585847b09e2008e01184730bde354c05c4025801216d40008ba711b20a2c2d685a50b6e1eac2ab854500062e845d2801915aa21042cf882d1086025c00587e0804701ac03940218612147a00fc3770b0608041018ba705160af429d8061088a0ba41e188850fba078c01e8350803b2e9c14582bd110a098c09c89aa8027160c5d3828b057a14ec3048925110a002a001c013175e00245d08003174a16d42db801991b22ea4330896701122804254808e802b14541ac804480072e845d78ba90cc2004c004800112ce1eac59f801513d223643268261000615742a6855b07de2e9427d88410c5e0b945d88a3902d1000e00a800900262ea400b8ba1175e259c46c82610cc22cfc4f4864d0b061eac5d38019036e06ec0df81bd174a0d3c03c807b09f602244208a0105ca0fbc5d888091006000c0ba813d08ee12bc0a4828e803320e407482d2802f00145d3401597522ebc00987ab006d004e5d5800903f21c9c5d340099742002400d8ba9174e2e8c0098009102e2eac00b8bb100020052007cba51082003a00bcba1002600245088961074e1c442e58afb0ff9004e5d0800900362e94009401581d610f410f801c80272e9c00b801517622e8c0048019174e005c0048baf002a2ec4000815b05a2004a00ec2c5001900665d7871903f61c9a00bcba90012054200acba9001202843d58ba303f61c9c5d34013858a2eac5d3819d05062ebc1b984170332088c03383b9076e02f40fb888511b20fcc03f400980122e9c0028ba8801300245d440119dca0062007c76b0fcd003625d8baa801719145d34009974200245d281fb174e1eac5d58283033a163c44680d10f72231c56d882d108601fc21880ca801300245d783988013231c5d38ba515b620b47238d3b0c622e9c6e980db0c6e072c6e18819174a2e84004800d1aa604fc2f6897f056a2e8c14588c706ea0e647b08adb01f6002c5d884191f66084c7e38843001e03e43b5871714e624ac010400f89fa0f1c2ba8b3512b61a9c38f8261141a285c4cc800f00222cd45d08ba5108200045d882d108a6145403684a50b421cfc053854307a611b425b81de80233fbc38d801309421182007cba304be2e9a006cba515b6231c5d3882d07320f9c79b80091c8e34ec3188ba71ba6036c31b81cb1b8620645d28ba1001600045d18d53027e17b44bf82b504763c8c23d86d91c0a2ec40ad8adb01f63ecc4638ee50426210c38d8a0715822bdc3b58f2306e610f45318ba7051600040ad8fef082e0f9c20c8e471ba63f1c69d8ba10aea13f40cc8223166a0f8c1ef838d077e12840f481e708c20c9415c84f11db611cc01f400b974200c44638ba1001a231c0058033174900361ba8015016d002e000801f174500265d38ba100121ee43d58bab0282032a004c009174e14ec1748001060a06f40058b3d17422e9407d80ab0ed613f2005cbb108a60e645d1805b175e0184222813905c61bcc1a889ab066e017a004c0090df602145d2400980122ec45d380011746016c030828b00160f0c0db8552801711145d380610a760ba43778351110a0cdc09c8953042100265d7839880032e840048001057500260008ba9000a2e9a000cba9004a00240fc8bab001a002c0fd8ba116ce2e94308884115b617d439b875f0922194c2a18ba70502145c14985070002078c3c18ba2801b2e845d2800f004a00240fc8bab00162d9c006400f86d20232006c00b004a00240fc8bab17522e84180804d12e2))) (q (ReplayFast.packedGroup 4 0x2e9456a83d7152a2e9c0de8283163a0b7c028400d976200345d58ba9174a000c56a8005142222ac46c8af502ce2cf400f400d8016000c002818700c6284a004c00500122ea408a800280132e845d7800b000216d45d381bd001a2eac00480d9176203845d24009801a2eac5d18ba70516002c0de85b517422ea45d78661000a000c4558ba510822bd44f4895d1422024446c893b039e043c00481fb0a0221c44ec400d83f22e8c5d3828b001606f42da8005175e2e844388a11002e2ebc0028ba106e20d82002c00d1752000c002800b1746035c5d887ab17422e943c382f50d4618143b58ba709b60a2c0de8063174e00040058515000614b42298011056100365d38bab001e002c0008651174606c40064011897212b2007cba9174e00145d78b3f12ce2e8c4274005801600045d48ba7000a16d40de800f17460a2c00a8011040221d2008cba7175200145d1800b0b6a003c28080591742002c0de85b501d223645d0894b175d003e0018bb117422e945d4801103f22eac336800f1169004600c8ba517522ec439e8ba11082002c5d381bd00062e8c1458b3d003a13ec32d801115aa004a008cba917622e8c59e8ba50032004400e4013803e0864009833480232ea45d8873d1742210456a801f11b200440b7401d974e2ea4002828b0016) (q (ReplayFast.packedGroup 2 0x2ea400085b5022900060018001175204540024001800a00040058009174e06f45d0800d061a006a006c00105e2002a004c00b08ce0004004800d17462e845d4800f00160c145d88ba7037a14d4145850d066a2e9456e884105de004459e801e80232e943058752801f000c5d581f9001600345d88ba90a56) (ReplayFast.packedGroup 0 0x2ea40008007174d0006002800b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40808040800a000000040004000000000000080008000000810100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40808040800a000000040004000000000000080008000000810100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40808040800a000000040004000000000000080008000000810100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 59, 87, 103, 158, 174, 205, 207, 219, 226, 235, 243, 250] 0x40808040800a000000040004000000000000080008000000810100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j9.mp hpred)
