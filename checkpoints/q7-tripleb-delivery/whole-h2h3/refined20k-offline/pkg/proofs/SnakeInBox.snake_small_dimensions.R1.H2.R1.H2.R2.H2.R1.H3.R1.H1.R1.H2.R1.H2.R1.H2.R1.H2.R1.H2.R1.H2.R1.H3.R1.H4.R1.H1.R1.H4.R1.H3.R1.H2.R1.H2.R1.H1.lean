import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x13f677282)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ae354698c3)) (.fork (leaf 0x19a2744688b) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1558fa)) (leaf 0x1c634c61883)) (.fork (leaf 0xe21b435865) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x101147) (leaf 0x1d6394718c3)) (.fork (leaf 0x14227c4b88f) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15d6b3294)) (leaf 0x1822e45a899)) (.fork (leaf 0xda1a432825) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ae2644b893) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1da344668c5)) (.fork (leaf 0xea1cc2a835) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xc214427811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16e2bc548a7) (leaf 0x125643484)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1458da)) (leaf 0x1722d452835)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea35462895)) (.fork (leaf 0x1a224447889) (leaf 0xe45c1380)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d234464889)) (.fork (leaf 0x108a0f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1c22844f891) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x16bed029c)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce19c23827) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ba3546689d)) (.fork (leaf 0x17627c4d893) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de33c6588f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1de3ac6786f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 40 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 49 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(inc h 53 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x145683286)) (leaf 0x1e62d459893)) (.fork (leaf 0x1ba1742d84d) (leaf 0x10e1f5))) (.fork (.fork (leaf 0x1661cc1b833) (leaf 0x1e635c69853)) (.fork (leaf 0x19e27c4788b) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2b9)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21bc3582f) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1d239452865)) (.fork (leaf 0x17e27c4781f) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14c8e8)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xee1a433827) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1be36c6585b)) (.fork (leaf 0x1422644a889) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ee1dc39837) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1622a452889) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x15369f28e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd619431823) (leaf 0x2023c470881))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1be35c698c7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d636c678cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x176ee65ca)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x17a2844e895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c2344678cd)) (.fork (leaf 0x110a1f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1de2fc5782f) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 42 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(bitC h 57 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 57, 89] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(start h 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 46 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 56 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(conC h 7 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14267d284)) (leaf 0x10e1b1)) (.fork (leaf 0xc21742d855) (leaf 0x1ea3cc5a875))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e635469893)) (.fork (leaf 0x19a2b44680d) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x15787e)) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21b43284d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e26c4b81f) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x160eba296)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ae27c4b817) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da374668c5)) (.fork (leaf 0x1ea1d432855) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ce2dc53827) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1468dc)) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x10218428821) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x12e25449883) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844e821) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x150870)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21a432829) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1422744d81d) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x20220430841) (leaf 0xced96242))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x2023c4778d1)) (.fork (leaf 0x17e2c45782f) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 41 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 50 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x148689288)) (leaf 0x1e62ec59893)) (.fork (leaf 0x10c15d) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba3646a895)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x19231c62889)) (.fork (leaf 0x1de1bc3582f) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1d239c718c7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x14d86a)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xce18c23827) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e2744d88b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1ec3985b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1e23bc738af)) (.fork (leaf 0x1622b45288d) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x157ea8290)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe619c31823) (leaf 0x5b036))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x16a2744c895) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba334658c5)) (.fork (leaf 0xf21d439855) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1538f6)) (leaf 0x18e31461883)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x103145) (leaf 0x2023846e8d9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e2344668c9)) (.fork (leaf 0x13623445883) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 43 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 47 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14167b284)) (leaf 0x1e22c456891)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b6354698c3)) (.fork (leaf 0x19a2b44888d) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x15687c)) (leaf 0x1ca334628c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1be2fc5089f) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15e6b5568)) (leaf 0x1101b9)) (.fork (leaf 0x1ca19422825) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1b235c64859)) (.fork (leaf 0x16e27c4b893) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1d432855) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14ce92522)) (leaf 0x1ea2d452895)) (.fork (leaf 0x1021842e851) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x16228448889) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844e891) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x14f8ee)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd219c32849) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x19e31c4784f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x121892))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1de39c5786f)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 41 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 49 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 44 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x146685286)) (leaf 0x1762dc59833)) (.fork (leaf 0xba1542681d) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0x15e27c4780f) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x63e)) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea39462865)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1656c3298)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ce1a433827) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1b22844c889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021e43b839) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d22c454889) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1488e0)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe61ac33863) (leaf 0x7))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16a2744a893) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d636c658c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1528f4)) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d61b43582b) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0xca15426845) (leaf 0x10d1df)) (.fork (leaf 0x17a2844e81d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c2344678c9)) (.fork (leaf 0x15226444809) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1e638c698b3)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13ae6e4da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 42 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(finish h)⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 51 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x143856)) (leaf 0x1762d4598a3)) (.fork (leaf 0xfa1742d855) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b635c69893)) (.fork (leaf 0x15e27c4888f) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x18ff1862e)) (leaf 0x1aa33462845)) (.fork (leaf 0xda1942682d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ca38c52865)) (.fork (leaf 0x17e27c4b88f) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x161ebc576)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xee1bc34867) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1b23544c859)) (.fork (leaf 0x13225c4a889) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21dc33837) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15229c52889) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x150e9a28c)) (leaf 0x17e2dc53897)) (.fork (leaf 0xce19431843) (leaf 0x2023fc778bf))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1be3646b897)) (.fork (leaf 0x13625c49883) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d63346588b)) (.fork (leaf 0x1e61ec39853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1d239c72869)) (.fork (leaf 0x16629c51883) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x173ee02a0)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d21e434865) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1be36c6789f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x14624c41803) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x2023c4688b1)) (.fork (leaf 0x17e2bc5388f) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 42 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 63 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 50 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 45 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 55 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x14968b288)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xbe16c2781f) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b235462855)) (.fork (leaf 0x11318f) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a232462889)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1822844f89d) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1696cb29a)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce1bc33847) (leaf 0xda19416825))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1762744d88b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x120810))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x15a6ad292)) (leaf 0x1722dc54839)) (.fork (leaf 0xea19431845) (leaf 0x79072))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba3346588d)) (.fork (leaf 0xfa1d439835) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1d638c6586b)) (.fork (leaf 0x10f1a5) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1548f8)) (leaf 0x1a631c61883)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e639c728e3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e234466891)) (.fork (leaf 0x13a2444688b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 43 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 52 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 48 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1428d4)) (leaf 0x1822c456891)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ae35469893)) (.fork (leaf 0x15a2744888d) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1857032aa)) (leaf 0x19a324628c3)) (.fork (leaf 0xfa1b435865) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x107147) (leaf 0x1e6394718c3)) (.fork (leaf 0x1be2844f897) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15deb4566)) (leaf 0x1f22e45a899)) (.fork (leaf 0xea1b432845) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1c23646b859)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a23346284d)) (.fork (leaf 0xf21d432835) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xe214427811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x126645274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14c69128a)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x2023e47a8d9))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x16224446889) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021c428831) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c22844e899) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x16ced229c)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe21a433865) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021fc3785f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1de39c678af)) (.fork (leaf 0x17e2c4578a7) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 41 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 60 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 49 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 44 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x145e84286)) (leaf 0x1762dc59893)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e636c69893)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x2bd)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1bc35867) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1da39452865)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x164ec2298)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd219c23827) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x10213d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1b22644a889) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021e43b869) (leaf 0xc4581300))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d22a452889) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1546a128e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe619431843) (leaf 0x5))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ae34c63897)) (.fork (leaf 0x16a2644a893) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d633c6588b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11a804))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1d239c64869)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1776e75cc)) (leaf 0x1101bf)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1be33c4f85f)) (.fork (leaf 0x17a2844e88d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1a233c66891)) (.fork (leaf 0x15224444809) (leaf 0x123816))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13a66d4d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 42 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(start h 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 51 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 46 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 56 7 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x142e7e284)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xc21742d81d) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b635c698c3)) (.fork (leaf 0x15e2444788b) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x18bf102ae)) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1b43284d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13e26c4781f) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1616bb574)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x19222424809))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1b235464859)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3746684d)) (.fork (leaf 0xf21dc39867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x102151) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1101a7) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x14fe9828c)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xd619c32863) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1be3646b8c7)) (.fork (leaf 0x16625449883) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d636c668cb)) (.fork (leaf 0xf61cc31833) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1d239c728c9)) (.fork (leaf 0x16629451883) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x172ede2a0)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21a432849) (leaf 0x20230440841))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x17a2744d895) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x14622c41803) (leaf 0x122814))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1622bc4782f) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 41 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 62 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 50 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(inc h 45 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 55 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x148e8a288)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x10d18f) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b232463889)) (.fork (leaf 0xde19c2782f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1d239c71867)) (.fork (leaf 0x14227c4e899) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x168eca29a)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xee1bc33827) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1b627c4e89b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1ec3986b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1622b44682d) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1498e2)) (leaf 0x1722dc5a839)) (.fork (leaf 0xe61ac31823) (leaf 0x6704e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2d44c895) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1d439865) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ca2b452825) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x17e6f52a6)) (leaf 0x1c631461883)) (.fork (leaf 0x1d61ec35863) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c234466891)) (.fork (leaf 0x19626c45883) (leaf 0x124818))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822c4578ad) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 43 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(inc h 52 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(inc h 58 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x141e7c284)) (leaf 0x1e22c456831)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b635469893)) (.fork (leaf 0x15a2744680d) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1887092ac)) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1be2844f81f) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x15eeb656a)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23646b859)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3446684d)) (.fork (leaf 0xfa1d42a835) (leaf 0x11d88a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14d693524)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1021842c851) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1a22c448889) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227448821) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x16fed829e)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1d21a433865) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1422744d88d) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be33c4784f)) (.fork (leaf 0x2022043c871) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x114a27)) (.fork (leaf 0x17e2c45788f) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 41 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 61 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(prev h 49 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 44 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 54 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x144858)) (leaf 0x1e62dc59893)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1f23dc6b8b7))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1aa34c4a855)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12781e)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ce35c678c7)) (.fork (leaf 0xde1ac2782f) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ca31452865)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x165ec4298)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xee19c31847) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c6388f)) (.fork (leaf 0x1021e42c839) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1e23bc758af)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x156ea6290)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xd619c31823) (leaf 0x4f01e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1aa2d44a893) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba344668cb)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17aeee2a4)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x116a2b)) (.fork (leaf 0x1ba2f44e895) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c234467891)) (.fork (leaf 0x1922a444809) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x1e634c59873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13b66f4dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 51 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 47 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 57 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x144e82286)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e635c698c3)) (.fork (leaf 0x19e2bc4888f) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x2b5)) (leaf 0x1151c5)) (.fork (leaf 0xe21bc35867) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1626bd578)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ce1bc34867) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1722644b889) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1dc39837) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1722a453889) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1478de)) (leaf 0x16e29c4b837)) (.fork (leaf 0xe61ac32863) (leaf 0x2023f470881))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1b235c63897)) (.fork (leaf 0x1a626c49883) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61cc31853) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1e23a473869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1518f2)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d21a432829) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1be35c6789f)) (.fork (leaf 0x13a26c4681d) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x18628c41803) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15e29c4782f) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 42 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(start h 2 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 50 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x149e8c288)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3646a855)) (.fork (leaf 0x14224447889) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d232462889)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1de39c638a7)) (.fork (leaf 0x14227c4e821) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x14e86c)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ce1dc33847) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x10613f) (leaf 0x1c23746689d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19e32c6384f)) (.fork (leaf 0x102a03) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x15b6af292)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ca19431845) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1b235c6a899)) (.fork (leaf 0x10e195) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3346584d)) (.fork (leaf 0xea1cc32835) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe214427849) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e2a4538a3) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x181efc2a8)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61ac2582b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ce394718a3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1a233448851)) (.fork (leaf 0x19a2444688b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822c4578a9) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 43 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 48 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 59 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x142854)) (leaf 0x1622b454831)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1fa3d4798e5))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19a2b44688b) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x184f022aa)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21b43582d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x104147) (leaf 0x1d6394718a3)) (.fork (leaf 0x17e2844f897) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x15deb4294)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd219422825) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1c23646b899)) (.fork (leaf 0x16e27c4c897) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a23346288d)) (.fork (leaf 0xf21d432855) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x125e44274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x14be9028a)) (leaf 0x17a2d452895)) (.fork (leaf 0x1be17c2781f) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3544a855)) (.fork (leaf 0x14224446889) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d236464889)) (.fork (leaf 0x1021c436869) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1822844e899) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x16c6d129c)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ba3546685d)) (.fork (leaf 0x17627c4d88b) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021fc3b86f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 41 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 60 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 49 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 44 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 53 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x145683504)) (leaf 0x1762dc598a3)) (.fork (leaf 0xfa1742d81d) (leaf 0x10f1f5))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1e636c698c3)) (.fork (leaf 0x13e23c4580f) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x2bb)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21bc2782f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3b472865)) (.fork (leaf 0x1be27c4781f) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1646c1298)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ce1dc34867) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1722644a889) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc33837) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1da394668ad)) (.fork (leaf 0x1722a452889) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x153ea028e)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1c61ac32863) (leaf 0x20238460881))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1be35c69897)) (.fork (leaf 0x13a2644a893) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23a473869)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1776e72a2)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xf61b43582b) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ba2844e895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e2344678cd)) (.fork (leaf 0x13224444809) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 42 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(bitC h 57 1 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(start h 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 51 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 46 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 56 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14267d4f8)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xc21742d84d) (leaf 0x1f23d4728d5))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e635469853)) (.fork (leaf 0x13e2444788b) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1578fe)) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21b43282d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1be27c4d88f) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1616bb296)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x15222414809))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1c23646a899)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3346284d)) (.fork (leaf 0x1ea1d432835) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1da3ac728ad)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14f69728c)) (leaf 0x1722dc59837)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f47a8bd))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1b235c698c7)) (.fork (leaf 0x13625449883) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14e29451883) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1508f0)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d21c434865) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x12622c41803) (leaf 0xcf597242))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1de2c45788f) (leaf 0x1376674cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 41 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 50 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 45 4 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x148689510)) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba3646a855)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a232463889)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1d239c718a7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1686c9590)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ce19c31847) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x17627c4e89b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1ec3585b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17a2c45688d) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x149862)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe61ac31843) (leaf 0x5d03a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1aa2744c895) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1da334658c5)) (.fork (leaf 0xf21d439835) (leaf 0x11b806))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16a2b452825) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x17def42a6)) (leaf 0x1a631461883)) (.fork (leaf 0xf61ac3182b) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x202384688a1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1a233464851)) (.fork (leaf 0x13623c45883) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622bc568a9) (leaf 0x141852)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 43 4 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(prev h 52 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(inc h 58 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14167b4f4)) (leaf 0x1622b448831)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1568fc)) (leaf 0x19a31461845)) (.fork (leaf 0xfa1b43584d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d639c718c3)) (.fork (leaf 0x17e2844f81f) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x15eeb6294)) (leaf 0x1161b9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23646b899)) (.fork (leaf 0x1ae27c4b893) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1d432835) (leaf 0x11d80a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14d69328a)) (leaf 0x1ea2d452835)) (.fork (leaf 0x1021842e821) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1a228448889) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d633c668cb)) (.fork (leaf 0xf61d439833) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844e891) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x16f6d729e)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219c32829) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1422744d895) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de37c6784f)) (.fork (leaf 0x2022043e871) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1622bc5382f) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 41 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 49 7 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 44 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 54 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x146685508)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x10f1d3)) (.fork (leaf 0x19e27c4780f) (leaf 0xe0dba372)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea39452865)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1656c3584)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1c23746d89d)) (.fork (leaf 0x1b22e44c889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233c6584f)) (.fork (leaf 0x1021e434839) (leaf 0x11f88e))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1d22e454889) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1566a5290)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619c31843) (leaf 0x87))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1aa2744a893) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d636c6588b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb5563234))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10e1e9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17a6ed2a4)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d61bc35863) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1151df)) (.fork (leaf 0x17a2744a88d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e2344678c9)) (.fork (leaf 0x19226444809) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1e638c59873)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 42 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 51 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 47 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 57 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x144681286)) (leaf 0x1762d459893)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x1661cc1a833) (leaf 0x1b635c69853)) (.fork (leaf 0x19e27c4888f) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2b3)) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xfa1b42682d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13e25c4781f) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1626bd296)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xde1a433827) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1422644b889) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1dc39867) (leaf 0x11e88c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1622a453889) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x14785e)) (leaf 0x17e2dc53837)) (.fork (leaf 0xce19431823) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x16625c49883) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d63346584b)) (.fork (leaf 0x1e61ec39833) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c62cc51883) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x151872)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d21a432849) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ba2744d88d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x18624c41803) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1386694d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 42 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 25 [26, 57, 89] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(start h 1 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 50 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14968b514)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3646a895)) (.fork (leaf 0x12223c46889) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de3a473867)) (.fork (leaf 0x1c22844f89d) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1696cb594)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xee19c23827) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b62744d88b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x19e32c6388f)) (.fork (leaf 0xf61cc3585b) (leaf 0x120890))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x15aeae292)) (leaf 0x1f22e45b899)) (.fork (leaf 0xca18c22825) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba3346584d)) (.fork (leaf 0xea1cc32855) (leaf 0xb956b236))) (.fork (.fork (leaf 0xc214427849) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1816fb2a8)) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ce394718c3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e234466851)) (.fork (leaf 0x15a2444688b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622bc56831) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 43 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 52 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 48 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(inc h 59 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x140e7a284)) (leaf 0x1822c456831)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ae35469853)) (.fork (leaf 0x19a2744888d) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x185703604)) (leaf 0x1aa334628c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x10c147) (leaf 0x1e6394718a3)) (.fork (leaf 0x17e2844f88f) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15e6b5294)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xda19422825) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da374688cd)) (.fork (leaf 0xf21d42a835) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e2bc538a3) (leaf 0x126e46274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14ce9228a)) (leaf 0x1ea2f45a835)) (.fork (leaf 0x10615f) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1a224446889) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19e334658c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744c821) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x14f86e)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a433865) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fa3746689d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021fc2f83f) (leaf 0x121812))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1de39c6786f)) (.fork (leaf 0x1622bc5388f) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 41 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(prev h 60 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 49 6 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 44 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x145e84506)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xfa1742a84d) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1e634c61853)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x2bf)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea394628a5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x164ec2582)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ce1a433847) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1722844c889) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de344678cb)) (.fork (leaf 0x1021e43b859) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1da3345686d)) (.fork (leaf 0x1722c454889) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x148860)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe619431823) (leaf 0x85))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee35c69897)) (.fork (leaf 0x1aa2644a893) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d633c6584b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb4561234))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1d239c54869)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x152874)) (leaf 0x1141bf)) (.fork (leaf 0x1d61b43584b) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x1ba2844e88d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1a233c66851)) (.fork (leaf 0x19224444809) (leaf 0x123896))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 42 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 105 [97, 121, 41] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(start h 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 51 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 57 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x142e7e4fa)) (leaf 0x16e2d459893)) (.fork (leaf 0xba16c2a84d) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19e2444788b) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x18c7112ae)) (leaf 0x1ca354668c5)) (.fork (leaf 0xfa1b43282d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x161ebc296)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23646a899)) (.fork (leaf 0x10d197) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1da3344684d)) (.fork (leaf 0xf21dc39837) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1131a7) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x15069928c)) (leaf 0x1722dc53897)) (.fork (leaf 0xe619c32863) (leaf 0x2023fc7b8bf))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1a625449883) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b63346588b)) (.fork (leaf 0x1e61ec39863) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c629451883) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1736df2a0)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xf21a432829) (leaf 0xda19426845))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ba2744d895) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x18622c41803) (leaf 0x122894))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1de2c45782f) (leaf 0x137e684ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 41 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 62 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 50 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(inc h 45 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 55 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x148e8a512)) (leaf 0x16a2cc52835)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b235462895)) (.fork (leaf 0x11018f) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d232463889)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14227c4e891) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x168eca592)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1762744d893) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de3446784f)) (.fork (leaf 0xfe1ec3985b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de3ac738af)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x159eac292)) (leaf 0x1822e45b839)) (.fork (leaf 0xd219431845) (leaf 0x6a054))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x19a32c6284d)) (.fork (leaf 0xfa1d439855) (leaf 0xb8569236))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x154878)) (leaf 0x19631c61883)) (.fork (leaf 0x1d61ac3184b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d639c728e3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c234466851)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x124898))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc56891) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 43 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 52 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 48 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x141e7c4f6)) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e6354698c3)) (.fork (leaf 0x19a2744680d) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x188f0a2ac)) (leaf 0x1ca31461845)) (.fork (leaf 0xda1ac2682d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1d639c71863)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x14b866)) (leaf 0x17e2f45d89b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a23344684d)) (.fork (leaf 0xea1942a835) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14685c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842c821) (leaf 0x110a1f))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x340580a012223846010) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19e3346584b)) (.fork (leaf 0x1e61d439853) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844e821) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1706d929e)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe21a432849) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ba2844e89b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1de33c4784f)) (.fork (leaf 0x20220438861) (leaf 0xce595242))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x2023c4778e9)) (.fork (leaf 0x1de2fc588af) (leaf 0x136e664ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 41 5 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 54 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1448d8)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x10215d) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x12789e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ce35c63847)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x165ec4586)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1dc33863) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13e2744d893) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de37c688cf)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2c4568a5) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1576a7290)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe619c31843) (leaf 0x5702e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1aa25449815) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1a23346588d)) (.fork (leaf 0xf21d439865) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x153876)) (leaf 0x202304588a1)) (.fork (leaf 0x1d61bc3584b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x102145) (leaf 0x2023846f8d9)) (.fork (leaf 0x17a2744a81d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c2344668c9)) (.fork (leaf 0x11e23445883) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 51 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 47 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x144e82502)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xba16c2681d) (leaf 0x3e83f07c0f51c83505a074))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e635c69893)) (.fork (leaf 0x15e27c4788b) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x2b7)) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3a472865)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x14c868)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xee1a433847) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1be36c6985b)) (.fork (leaf 0x1b22644b889) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1cc33837) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d22a453889) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x152e9e28e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd619431843) (leaf 0x2023e470881))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee3646b897)) (.fork (leaf 0x1a62cc49883) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x176ee62a2)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1b43582b) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1a233c668c9)) (.fork (leaf 0x10ea1b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 5 (by decide)),(prev h 42 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(start h 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 46 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 56 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x149e8c516)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1ee39c6b877))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1b23544a855)) (.fork (leaf 0x16224447889) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b234464889)) (.fork (leaf 0x10616f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1de39c63867)) (.fork (leaf 0x1822844f891) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x14e8ec)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ce1dc33827) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1762744d81b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be33c6584f)) (.fork (leaf 0x104a07) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1de3ac678af)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x14a8e4)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xea1b434865) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1b235c6a859)) (.fork (leaf 0x13e2644b893) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ea1d439865) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x15587a)) (leaf 0x1c632c61883)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14227c4d897) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15a2744688b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822c4568a9) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 43 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fbc69387e8854b05040a181ac8547307460685688543280450281aa853f275c63a429b948e0644525429187360e5c0d4428d86520802144c3a1073e06a2143c37106ee06b2142d119225107c60f88f76850707c47ba428183e23dca13fc1f11ee109ce0f88f6e839b07347484267839a3a3a132c1cd1d19097e0e68e8a84b7073474441d783ae3a0a127c1d71d0109260eb8e7e8483075c73e423f83ae39ea0efc1df1cc908ee0ef8e628473077c730422b83be397a114c1df1cb9089e0058e54844b07846ff422383c237f2110c1e11bf5086e0f08df8841b03146ee41d983b23732105c1d91b9507760ee8dbe83cb07746de41cf9b5e07940e78da0841307946ce420798d20bfa061cc690185030663480c0840b30cc101c92d1685080620b840483ff31bc3f78d0f0fd907f636288a083f731bc29781f98f061fb20fbc7f30ed61efa0fac13718d907ce7c4892f1f1507c67b580011ed907be4fa89f9190907b66368c7500c20dac0248136806331b40998031027107ae58a8b17035507a63df8d050f79078e6ea8dd70cf1077e72c81b51cb5075e73b8e7903ab1e3c63741d19cce32ec73441cd9d0a06e474341cb8d7e31ca0e3ce451c8632cc70c411b9c5a046c717400b801638fc7168e2f0392002c0e981e11c7e071c6f78dff1c22002c0f080c51c7e071c7208e251c4e38647068dfd03d237b20e4ce03196238120e3ce2f1c5a37946538de6801707ac0e581e11c02074c6f981df1bc607646e981d7039207340e881d5038e002c89391251ac5002e0058d70838f071c6bf41d583aa36220e8c1d11b2d07360e68da6839307246db41d783ae37120e5c1e103a603140ec81dd1c2a385c7018e051bfe37bc6f88de51bce377c6e68dbf03c6073c0e58d9f1b42366c6c780c71b19078e6d78da91b5604840f141eb83c2074c0628e291c5638640f38e111bfe37c40f4cddd1baa32846eb41e79c32380c6568e0483cb07946c581b11b1907960e58d8e83c71c3c63641e19bea06dc6fb41d3818a077c6f040c583c2078c0e981cf039636c46d98dab1b3e36846cd8d8f018a36320f1c1dd1b8107860ec8dce83bf077c0ee81d71b85077e0ec8dd083bb36e40018dba83b3371c0d98dc883af07240e98db4839307340e48da4839b07440e68d9483a307540e88d8683ab07540eb9125224635820ebc00b1add07560e38d7c83a707240e78da2839307340e48d92839b07440e68d8483a307440e991232242357a0e9c00b1ad907460e38d7a839f07240e58d90839307340e48d82839b07340e79121223e35720e7c00b1ad507360e38d78839707246c081cb039a447488d8d58839b002c6b341cb838e35d20e4c1c90396447c88e8d5a8397002c6b441c99aee071e6348d72801731946b240098012340c00541c58012340400541c3801233fc00541c1801233f400541bf801233bc0054007801233540054005800a325400341b9800a324c00341b7800a32440034003800a323c00340018002323400141b58002322c00141b38002322400141b18002321c00141af98d6319c64041ad98d2319463f41ab98ce31ac63e41a998ca31a463d41a798a6002a0d2cc490015068e623800a83432f5c005419f97a6002a0cdc941000d065e49f8006832b24f400341919276001a0c7c939000d062e49b8006831324d400341879266001a0c1c931000d05ee47f800282f323f4001416991f6000a0b3c8f70005059647a800282c723cc001416191e2000a0afc8ef001505763d5800682b71ea400341598f4e001a0abc7a5000d054e3d1800682a31e84003414d8f3e001a098c79d000d04be3cd8006825b1d6c001412b8eae000a093c755000504963a9800282471aac003411f8d52001a08ec6a7000d045e352800682271a8c00341118d42001a086c69f000d042634e8006820b1a6c00341038d32001a080c65b000503f632c800281f7195c00140f98caa000a07bc653000503d6328800281e7193400340f18c96001a06ec649000d036e323800681b3191400340d78c86001a06ac641000d034e31f800681a318f400340cf8c76001a066c5f50005032e2f98002818f17c400140c58bde000a05cc0070bda001205bc0070bd6001205ac0070bd20012059c0070bce0012058c0070bca0012057c0070bc60012054c0030bba0002053c0030bb60002050c0030bb2000204ec0030bae000204dc0030baa000204bc0030ba6000204ac0090b9a002a049c5c3001102462d58008811f150c004408d86320012045c3170009021e18a8004810b0c4c002408386220012040c30f000901fe185800480fb0c24002407b859e000203cc2c3001101de0d8800480eb06b4002407383560012037c1a5000901b60d0800480d70584000406581ba0012031c0db0009017e06c800480b7035c002405781aa001202ac0d30009014e067800480a30334002404f81960012024c085000900ee041800480730204002403780fa001201ac07b000900ce03c8004806301dc002402f80ea0012016c039000100ae01b8000805300cc0004027805e0002012c02d0001008e002802b000d00860028029000d007e0028027000d00760028025000d006e0028023000d00660028021000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x30c38682c6880322bc63943fb835e2444527439595ae0b1a0fec92f0052009c0d8801107f607f4418838f05820e521fdc92f017e100c5098c3314d9081e0648041004e01140948043000600a45cc820718e50fde46c88dd03e90fbe1cf867312220fbc0d787f30f790fbe1cf867307dd0fc66368ca5026d0fbe33582e7122206ac3af81ae840f0d3410343ed880e33a420140c9819231ca060c0bf025200e400e801900520094008800d018102fe05f869118d90f9e800901487cb2efc4a58b7e87a7419c0df906886a72efc5c342e9a1e60f4a064c027004a00a401f8045006e010c020812905d20d3463780390006007400c81b1002200341b58c6d017e3294060834d115e1bcc35b88d317320d4a060c0c901810d4e63887b906a60b9c0d58787024e21a21f1c39f035e24421f0cceb0ad10f7e4348c7087b711742b14207915e0e7c4888673040d0c1645786b3071e2282103c151035d030e09480390052009400e80190022003406180c9840e03242a0830487b3285c5108402825304a41b08c6e87ab0f0c1e48b48872f0e5c87e43d3872e43ea1e7cb5316a23212168c78905a10f366178c2519090f2e22b83b6878f233c63943c18ad6333c2b043bd87821cb21c3c387077a0f1a1e4c195033626621e3c7c70f750f1645786b30de90f0e0c1818713310f06685872e877f22bc0a843bd8daa1b8439643bb857e252c4ce41518f7605443dc43b9968a355c5a4436f822e0eec0d742d398e20dbc41582d2874330cc1d0438d871a31c21c5cac9156610121adc2e306d62b2420242f595820dac63941298082010c022800318da02fc17a812918de0c941dc8bbf05f905965608c73173222bc17787bb02a20d6c5df8164864b31e42dd8ac118e62e6445787b90f7605441de8adf073e0c941c543bd887231d21ddc325032e26621c5cc79125a11741c543b997322dfc4a582fc86b710e463a416592960e7c4ce8b81057e04ac0b2866303550c6e40c875c85e716042b3412998da04a421c8c7482530bd46368129017e31bc1dc8045008600fc63c80410b762b045cc800303620bcc2348c7315be22bc19686f30de21ee43dd86b702a206441c58921124e0d6c0d58127076e31c4463886885e72b045cc8c73125a2b7c0208043007e011400181b1115e0cb4179831b0de21eec6388151187a064453543b99732252c5df8b7e876f31e42cf8314871731e45388a6b07520ae42b08ccf0ad50c7e61e838a85eb01040228c6d017e010c0d882f5076e31bc560831f18e50ede21c8c7485eb31b41db8c6d017e31cc00682f5036231bc5cc8316876f10e463a431f95be2e641cf8003115e1ee43dd8151064a0c7c49081af0cc60c5a192c11706490ed646083b38fea1fb20d1c1b115be011402085bb001a10e463982f5173231cc457800300321ee43dd87f502a21fe40d143b18f760ebe3fa87f919090eb684f84cd21410eae3e687ba8747276c68789d8874324b4534439f933635044cc439d951632121cbd0f7038643e21cac95114462414481439399da102a1c3c38718d90dbe638835d186e0dba1c8c78706b90e0e636862707050e3e418882f03550e3661a838b8f1a217a1aeca1f06b90e1e3938d1b0e510e0e63688cf0d661c9a1bbc82d105606aa1b7c85f14d220b4415892703550dae45786b30de50d8663988af119e1acc44c431198e622bc188435f8f0e06aa196cadf115e1bcc21c87b9024a1adc19687ba85d331cc45782e886bb28740d5432d8f921f1c19681aa86b704740a981ae86a71bc43dc811d02a60afc1a9435793c2278c6424353835e24444cc434f8de6346c378420786060c1c4978206869b2b245598406823f047c0d742f985f231c20c8c11f057e06bc0c88998834731e463a8abd158e0d141a68927124206ac0d7882f0256225c44e8bf717de1b3c4688a53190a068c356434d94d228740d5882f113a1f3c3e6831c868b309c6188c84865b251c49389d0862b31e41098314864b06440d7431f94e235345354317977e252c0f58b8685e700fc0228041004e009401b88af063e10e463a843f0362003418d8bc517320bcc2dd832518f10bce4578ac10de61bc435b8c75178a0c4c63c892d0f761fcc179832d128e06ac0958b43042630fc18b432d98f231d449689db057e047c1638a6b075230fc1098560864b0bd4189431f83ea233c3598898863b31d44e98d4113a10c6e02082ee85c722bc1714319913a31ca18bcc7905e60c562be856886270b041024311904e2272187cc71104e0c3661a885e86172e64184cbbf12962dfa183cc750606336c1b3430386d631d2180c82718f10bfe0e185ae85fb10e463a40bf817e1a4c63842f9904e0b4a17aca1f0d6e20c433042f388ba118c1028c7885df22bc16d42eb8aca31e2174c2e303ea101c3598ac90de50b9e4a3890713350b8e55986bd0de50b6e3058b990f710b66192831f03510b5630487f70f810626534818914dd0b4e6388c3710bd0b460da881f0eca1d72167c78b03550b3663787890fc90b2e0da87650eb90b264958a68858f29c469f8a6e858b30cc5018a68858721fc15f42c196222c4c0d542bf93ca277c0d742bd8b3e158215dcacb15aa321215cc5a1188231c2157ca79055d0ade1d283a703510ac614d8a4b055f29f40d742ad98de2db43f442ab8f122c4c3ae42a798de) (ReplayFast.packedGroup 6 0x2932225c44711020d5a224cc6f00e204bc3f444479106221415f444598f22fbc6a48bf6887b019402d82308877159c63c4431919e1c9a217cc75050e06b40308306885b31e46198b0917dd10ae5808b03035510a6636872b020a109e39b81ae8833302457c8bf88823320c154827504dd0fde4968a7287df084404c43e592be25940d543e381ca31b2020c04118dd0f36284845f09190f1e26484cb03590eee23a847303510dbe63a836906da326c1a6cae318d90d164f989fd035d0c465258d3914990416636872b020a1c9a037c26b04de01bc17ac27903590ad63a4874b190907f65ab8b5316a22d540d787430e8a32120d1d09f16b2428209eca95153206ba094c1af0cce0abc52641278462327c11a40718fca31ba020c0710c5a31d201cc66b0de500a640488051909009e639882f112d0096012836118dd009601c8029008206c4637802518f216ec5cc8c73115e234c1778899113a049c35b81ab12a62edc5bf402598da00dc012802703ea04a409e419192a206aa01cc039008631ba09bc3cd1699010e63988af008503ee87390e9181d00e60138025006e00e409d8c6f18da04dc6528c7107ee0c4201ccb99007103064578896807300e44578c72807331bc0218038808b254c58a8b7c808731cc35988cf113100fe5ad8b5f190900e66368039087231d201cc045008231bc01c87f318e622bc3dd4039804e009401b812918de31b409e80c1008601040d88027004a000c0228037007e04a463783e518da04f415a8c73115e0eec3dd8899113a1fd43fc838f128e10fc4938a1d0746278415f80fb00522b1c36b81a3068a00e207dc19103fa1bc2060cc7111ba0c4201cc10d14e500a60208043007e00dc01c8045000600a401280270362030407d813b1732100417a8c6f069a05441b7434d860e05441a6840105ea19cc5cc87b9035e10641e3834d120a254c4cd43c7835619aa1c3cb0d161606aa1b7c34d07c619ca1b3c36718e90dae7658ee0864b3c5413e8f16861b2b6455442f998e21e1418642d3922206ba103cc33143a0596495816394e6345c536413b827631b207dc041008600fc02280030362081c5cc840118de054407d82d318f22e6456082f506de0f1c5718c7108021ee4347816308220be41b582f5064a05921b5c38710d2217c1ad8c41035e0f0c538857d08ae0ea42b542d381f610045608c6d18e20dac5cc82d286d710e463a432d913e31ca17cc41118e21e3461e885f020603d421381ae83fb0dbc1cf8adf120a0be408181ae83230e7c0c88adf03f903ee07d832d05ea31cc5df836a865b2b042008c73065a31e422b83b6865b31b45cc83ef178a24b456f8191073e1ee463c86f30de20cb435b81fd035604ac1ea8b43042615f40d785a10ace04141d482c681f731d42158ae3085203ea215c43918d910a61e58c7882c70dbc0b18953133624140b081af020629c207dcac105ea10046398b9906de03ec3dc83c50e6a06bc213890512a6266a213c419035503ee34580fb058d10663c4812b176e0f52208c0f9024e06aa1c8c45d06290dde4968bc5063907f648281fd05f1058e0b1817913350d765398d1914e10be6493816314e10b4e61e8adf125a06445358687057e252c4ce419186de0644378420785a631bc1038c7106ba236434782f886bb081c638835d104e31ca1aecc6f040e31c41698781186e009c0228041006e00940608c6d027a23745cc87f310ce054c3de42f998e21e0417c8c7285a7081c63883910d1e31bc46c8c3715c606c41ae8003031206bc39a82d318ea10e439686b318e50d766388c37143a0d741bb878710bd0b4e5718c7111b21a3c169439198da0e441038c71006e009c01280c10362000c6378c6d027a237456f82d30d0e06bc15f89210872252c1d14391887231d21adc11d02261bc2169cc7106b60e44169435b98e230dc0c48a6f14d206bc493812306ee21921a7c7670eb90c5e3c48b42860b1f4c3dd420798e6081c63a803f0082109c63780450086000c0d8831707762b8c21c830517320542182cb99119e1acc20c81af084e1eec3fa87f91a220f141b783c30e760c142088344860b29cc50e8304862f081c63a8027007e01042138c6f008a000c01481b1087610e421b8c6d069e0d6c3598abd158e288437d87390e6a2e6418b4419820604443964411838a31545ee88a0877710e4636438ba1a207048694317919e05443dd81af0ff20d1418b8bc3124a10646424317868a316c6428a8714e6247c1824207804e01042138c6f0182010c01b8045005200940d8820700060c5c6398b9902a21eec3fa87f90c4e2b8c46786b3082206bc490836b17960eec55e8ac707160d146428a2108310c5e636813d056a31cc44c86b717320c5a103c20718e5109e4578c7288332a1c539436b8c4e2b8c46786b306d6104608181110e650dae0d782bf1242252c4ee4207807e0114103836b1581081e6378037004e009406081b118da04f415a88af11321adc5cc831683fb04140d7412588ba15aa064d09f21422d945b381ae818704f463640c19732081c0608c73004e009401b812907e200a401c8207060e31bc63a836717920c0c064803f00860d340208045000606c445783c5119e1ee40a8811106de06bc0fe8c79018619ac488899b12a206ac092812b07a9030e0148129040e02fc01384030752))) (q (ReplayFast.packedGroup 6 0x121e7038e1a83c7366c0f142859b32078a112c285044a122c8874225844a445a142c285090e122c8864487844a44521c5c38b219e1274862438b87164362221c443219a127486144438716435a141c283093e4192141c3d320e10a06140849f20c50a061e9906e84ff09fc24f905e84ff0f4c835426584ca09fc0f98f9484ff12947d1426589423ec212fc25f04ca07cc7c94265894a3e8212fc4a11f5d0926124825f03e63e4212fc4a51f3d09262508fac8483090412481f31f1d09262528f9c848312847d541f183e209042628f5a8483001c7b4422b850608ac2628f588457001c7b3421b8502086c2628f568437001c7b2420b84fe082c2628f548417001c7b14209841209940738e6f049108267498e9883cb079412f8241045639b20f2ce931d2d078e10d848703c6082c0f28209094d0fde5718c6d08862b7c63a42fd92aa256c4a582fd08050fbe2d083f680df01bc63840bd836602f41f744e38836138a256c1b30cce1982238cc6f0fe611c20e2c1c518a902660d9809f013110fe63988cf09590d362d7843f069916be54d840888ef1fdc23b40e18366038405e809888b32e4c3ba87be824b31e42bd8124883306c422c434f836a0d3a15ac41918f107f65a88b53056a07f22d6cad315be2b741f1840a80d331bc033806918ea2efc3f240098012316a01cc6b700710dde1bb8c74855706d415544378a56002421b85b90b9116ae37a8d110df515a6041808d0921159663c856919da15921f8c3f102750b4658982d087470e8c63a43b5876a31ba2d4c89918e5037e0db80de8b4f1fa463745a58fde31ba2d1c56918f115862b08c788ad715ac63c459b90ce31c22ccc86318e116464328c708b1b218463845898fd631ba2c3c7ed18dd160e0008902838307045ed41c38386312a2bfc005128915de4e88c748aeb07142e04571913631ca2b3c89718e5158e0db86ac83330754634819885af000416b45578006193a0dfc1bf15e915564ed8c748aa3275463a416b836a05aa229c1bf08a515360dc87ac8a9706cc04c4547836200f2044c003011115160da875c84db09b4638426f84de31c2138c27118e10d961b28c748a87071462a436d86da31d21b1c36318e915065f98c788a7f2fdc63c453d8012316a29dcbef18f114e644e8c728a6f2fe463c453597ea31e2299cbf118f104d609a8c6c826704cc63645318ac631e2297c72d18d914b60d986608a531cc463645238e4e31b2290c72f18d9145e3948c6c89cf227c63942398e5631b2110c89918e5077644a8c72839300242e440e78472039c72681c71c863914727873d1c5e38cc70e81dd1c06072c70240e789ce08847178e2d0392088471684e701ce077470f8e070436121c0f1820b03ca129c1048d99192e366a0e4ce191c3a07240ee40e79c06039c7024515912e31ca013cc73115e009a198c331067206a2289cc79186a209c222451181de03b40d4450d915619dc37b4425884a2ab420342c5925a0b121e2c60b0789142e76287fb1d8d13f623081a8827304e463641f998de1fcc0fc44fb98de0a9c22487f7035d13e65db84f59706350c5bd44a7894e36b2110c2211c6d03ee07d90ec89e703ec87544e7844238e20f1c1e31bb1121e2438de889cb245c5618a4689c7109448b8a4e89b3431c5dc90c889a705f403b823486f33f741bc8fde89a33c5443a8f16899740b453f902e898f31bc46786190fdd13167a882231e9d12ee7918f251e2a3c5c7848cd31e0112e67ee89e71fbd12ce42f8c708963100c655840c895f233c44a44ad8d8a2252255c52f178e31d2237c2bf08de06ba254cc0718023212217c40919be100a1e0cc75064210e4217436994f629dc64242bd857a31e2113c9590c06266a111cc7311a631ba106c3c118f1079e637878d00e107860c0812683bf035c078899883af0da463a41d388ba141c24641d1836217da0e6c94b1722268a08dcc710f0a21bc4314119941a28240d540c59fba0e247ef400b83a212a40e681d703b239d40ef8223041a002c06281d303c239547218e571c06079c08c8e051c8a1b2c6eb41199bba37c408d8e051c0639147218de51bce046437f8c6c823737fc6f68dfd1c26389408d8e3a841b08347068227038e3882111c227038e088c7128e3d0016395a254ce931d3907467578ead0952074474f44a983b239c4127826704773a4c74d41d9847612a41108e3d03b2088c71344a99ca6088471b8e2d1c5e39447228cb51c8508860ec8e231c42079c0eec1cf1c1107660e7820d1c1d073e11084a9095607640ee84a7039d12ae0f18dda8953121c6f544a798de129c6368dab0c5236a2253cda9008236aa003cf5d000e3d7a252cf97000a3e62250cfa509423e9419b8fa6894331d44a78fa6893f127c636905b087e417224fd05b15c6417224ed0bd173642fa07dc0fb21d215fc87340fb81f631e2245d109038a442a112d1110012444a111c20d1c26089424381d31bdd0836111848b03c60832245c4871bd91226638878d118e219a243cde5017e379a242ce431c8a120e3a68747035d0c3e638878d118e0c3a23ec5ff0de511ee0db81ac88f3245452744778c0a1f02238c7830fd511be48889a288c72afc55c8c8488b727a44f681ae88b31ac42ff85f684d7075405f885d04d5114616681aa889f31bc3f4844901e606ba226ca451a92) (q (ReplayFast.packedGroup 6 0x2b2482747738a4e13fa3b4c2bf068a0c1a02ec05d004a151a0c5c18b16951d7e06381aa8ebb065c0c38a6a8d3b1a74637475b83560e1c3c582ca8cc31984638475980ce1d5e02385468eab034c06e85168ea714bc06885228ea33444527474f97322e1a3a4c92d169d07165ca81c4831f26740c7899a8d6b06ac3bd86b48e8b1f94637418b83162d0a3a1cc6f0fe61e040ff46cf857e1b3a3a0c2bf035e244c4d146cd8d9a268a39fc37f03591cc62cf856c83ef1fcc3b581f71a121f02397c5011905002661880088e5b1fcc0d746a994d21aa4539810d035d1cae84c85ef0d2a1ca685490ab075a423c849472781561c22344d0932149079678a88791e2d073e34484b2838f073c0e381e48e433eec7e846978d2e31d2337cc7513ca19ba38fc2af02c60b1c4928685035d1c6e73481811ccd1ad60f586b48e3331bc3c18b4b02b6161a38bca7d0d0a29ba38ad08321250bb648c8c6505d91b5e36b8c6e8dab31bc0f3878d0da91c467758ef28e1b31bc63887810b0e05641ef470b98de31c43c0859b02b2161a384c17f045d1c1e2be856c8cf7279433d4705962a0cd2381cf1510fa3c5a09ed02d027a40ba380c1230226292a37fc17f092504c62c88131096500265dd80088df72e645be46ed949e045c5234335920e160a197c335065e06a2374c0bb01bd154663a85511a760a7a372c609174e19c2371cf7912323dea370ca73021a29a236ec75f0a891b5e3c68bb703ce1b5606985868d9f06bc23789110d9b34244d046cb8c4e31b231dcc7110de18ea0e6c91703991afe2a281aa8d6b06ac3b085448d5f409481c46ad887231b217dc2fb05ad1aae06b80cf0a2d1aa663a892114e6065c2aa46a78cbe1a961578a6e8d4731d415f81af1242155232fcd190d0e197a350c41b080919be3378c748d3f34843dd469d976e079a34dd09721511a6621c84b08d2f24b45da85548d2b170424f839709e608ec17482668d27035407885168d2321c40d7468397322edc5bf467f88123384202467d9de63c22337c66f1a7619f233dc6090cf519f663a861d177e0a7a33dcb990ce3267469a899e8cdf31d430e8bbf0aa119a63138376823f31b43478a6f0312047c2974667857e06bc48981cc8cc7180c0d5466190e21a1c2c8465d98da2b7432e465f855e06bc4908a728cbb31b434786270a4503ce304899d01e61eea2fec5fd03a1196e638878110de166a0aec15d029a166a32cc5291a2e08e206dc99b01b6268a1fdc2b1055e19d41fd4657855e06bc4888a4c8cab31b439a86850a5d194e2c085308ca3182c5d1899a8c9f147c27f464d8cee22dc379464b8c32169c06e82388c9331c43c6868f187a12ca323c1d51685191607880db0de9190e60d84e48c8322a4196463f81d203ac0d4463d83a206aa31dc7850b3518e66378bc503cd18de30081d08c6b06ec0d4463383fa188430285aa8c63180c0e8462f977e2dea316c1d50f1609b2315c6730e6a1bda311cafb15fa06aa310cb5516ae06ba256c67f0959186e5c98b8689fb117c27e461398f2160410c843a8c23158410fc21f043a06a2306cc7918122bfc29945fb8d8214b22fbc33b067a06a22fac9270b0517ce0b3817b168517c65568a468b8f31cc45485388b7f31cc36481dc8b7b420484a45b9a102424213fd07720a609fa2dbd031208516be804901c8b433f8c7fc4007800e3f32262cfb71f9912867db8fd284e709cc25044a79e363cba12dc25b1e0912967778f04893b3bbc785448b9d463af2114c2291d6d09067518eb6841707cc2628fe483e7001c2528fce800f07cc1058241000e3e020f9c1f31f71082e245820b0b7a3d1a245c4870b723cc2243c4110b6e3c72208c25b0b5e3c1a12dc25b0b423bc212dc25b094e3b8a16ccccf0af231c42b9841084b7096c24e8ecc84b708a412d8eb8845308fc1148ea4807b003c00681b100ce0b6401e438b98e6233c361889486372bf40da87890ed20c6a0cec5bf0339073e0e785c683cb073c71981e50916392a11fc1cf047e121c71a40fb871603ea2e1c38b0b8517062e085c28bdf427485745eda13642ba2f5d09d215917a684d90ac8bcf41f484645e5a0fa422a2f1d04b05051786814903e8bbf40ac81e45dda05240f22edd001202d17667ec8fee8baf3f6c7f745d59fb63fc22e9c2651f8507c679d81f08ba33cf40f845cf9e263c9a2e6cf111e4d172e7898f288b933ba477d400b80163b622e3ce33047d073e2e381cf1c15171e7038e1e844b44041124267a1fe0892127d101220908ee87f910481cf039c760420981ce3afa005c0e700163b0a0ecc2091d4d039e2e3823b04ce093c07381d91ce5171e1048eaa8b8b08247544225a20608921cbd0f5072d03ee87280fa8b87438c07d44f3a1be13ca1c5d0bb0715170685c838a888742dc221449fa16a110a141d05905050a0682b828087a741541e9849f20c10f4e1e9906c898b3f2c252c1f31f6909967c3826484bf3e1412f42499f060922250cf7f048107ce00384a1094a3df40f98f8c894b12947cd44a189423ea20f8cf4d03e108ae7a5822a84373d2410d42739e8a082a003c5bd04e6001c7a184c51ea5001e0038f608b7b3cb42dccf190b6f3c0c2d7ceed0b433b7c253cec9093b3ad412dc2291d4108fe72481e48453122c24e825b047e39ac7238228893b3a4c74a448b9c62) (ReplayFast.packedGroup 6 0x15c26981ac91cb1e2c2a248e3890213845c147b38f66341431548e19e8222f479f40e781ce3ac475d48df8d7218da117c0dd035d01e61178079046111b6107846d0325202e347880a91bb255457b8bb717222e1a46bc1bd01c50e461c88c7891a71b0436181aa919b2bfc1c78bfa81bf19ac296405f94d2351c535405b87ee2b4c206404f80be016c02780de912b0c8444a48cb98de189c44948c3943a0b22459cbbf170d0e76541839c913f1fcc3b687be8c532b5c1fb8406808318a40208c6c913b1e345db8b429137245434a4899855e06bc4928a72912f10746414895882e1032449cc6f11b2079a434c11110d11ece33987350df11b8e85284428b9f3c541458f168b97173c2e58f151e2e3c347808cd31dfd179e5568a0b1551044637a81110de517962c98c0910190a1614285e685070a0c2f342498506179210dc21b049107ce0f98ed281cf039c76a45e78f66179a132c7b32111097e12f86e304ca3f1240bc25f1f811f7e12f8fbe89032edc6374307860e1f7a23fc47f0902205a424cbb716121d3a3acc0a71091178e63988cf0bc510a6058842881c7038c3ac4335928e0cd2382c9530e091ce635988c30e7208e2320c64118e517ee40d866d0bf51ac64ac86b08833187c20c41cf839e31c2004cadb0011122e2e2848a912331b405d81388f1f1e3c638488b986614da0c7cb99031d222648b8b911335221e606853488d711ac23681a8910b2074299488398f20eec298487f8c0e268216bc3bb05ad0a06823828090ef0f9463a487598de2edc2244869831e06ba433ca0318f1184e2ff86128d63187c3584865831606ba424c09d140224ac424420596122ed410248638fee1622430c0670275217e60c854290bb249436b81ae8eb71d6c0d5446588ca119c0d448158bf20742207c439081d1d6e050809b102a1d6a42dc9170ca1216614285e48c5318a4637405398da04e464d80c2809f013c02982328f6f40d41e9c7b7208a0f4a42bc8af1099019637481dc80b7016c032823280bf015402f823290ab1bdc68286f88e5b1fdc39646e9904a208c0d5401f8042007c00c82f50dd1053e7228e43029e1cf4636483f80aa20fa428c8c918d9213e60b8542909b08846988566909310ac4868582908f12e463a45b79fba339c7ef427f8b6e09fa420cc73118e14e20c8c957032120fe02f823090731b2436383868a4731b456c8522906f2c345bd482d95622aa2415cc7303ba347429c45918b2234942cc4203976a080a19bc337129e31d2045c08b0359205e1e38057845e015c11a48119e123c7a1bac60b06e91ba615286e885eb09dc17a456d873216042b6480f98de1fcc3c08586901b31e42cf82130ac9202e63887530262047a18fc31f18e1202650a8a1903551cbe282872e89773c9425d8eff1e110ef61de8c6c900f30cc15a48058c4a200e2ff81d09003079438181ae8eeb0b043ba47ff8f66421a3f8c673035d1fbe36486c7035502ae05586790be104d60998ca902691fb605f8a688fd72b4c53447e98ff60a9a060c0c118e51f9e46484b28fcb2d346938b468fc701841f847e1915619dc37945bf8b7e31ca3efc367060612ac4978b428fbb20746068bfa8fb70a943ebc06102751f560bb822e893705ac24d84928fa724ac2c1427195a60dda136cc7104e2329413647d1852e08ba3e7c17709191f2e5db87c992aa1d3a3e3cb99170d171e2e38c7285c7182c17145bf918e16fa3e2caf90eeb30cc5fd45c7918e171a146c5bb0519065e63a84b91fcd036e4d180db032e06ba3a8cc350a751cc6280864e884f1cd42134073845e01cc119472b8c4e08e20a3c145028e320a309c77117261ee21edcc790af60f6a144cc79051211d430983ba851331e42c085a30ad6085c14446138512184a350c57d0e610a4614886a08e37072c27346958ea2292226cc4d90e55178e35984e68ba7136434a42858eea178a13fc2850eea09fa1e9c77507a5171638d85c484e71b8c13942498dc6092212fc6e304bd082637185d283e71c6c10441d98e360762073c71b01cd078e38d86e303c607ca003c1e30e361b8c003425b8e36078c12d44118e36078c208420b83c61c6c371820b1ff108a60f1871b0451121e0f1871b090e3cba11fc71b03c608fa0e3c71b03c6071a2e4c00b0b91170626c85c081f7136407d45c389b2170a221c4d90885127e26c849e8bcf0a142f345e5850a1792140c77505010a0e3ba904d05051ede14290788f670a1483d47ad8d6e1ae40d547ab958e150a3d4c6b70d7207aa0c9c19302d50e2e639838b119e06ac36081dc895f12bc63946b18d6218da3d3c3251e4510a663680b30c3210a23cec4770c0a1fdc3ce4453835e18844918b4886e70dcc2298c828f4b233c450433592520cd23d1ca491a6a292a3d0cc6d01ca04e23cfc7c10f3b348c3dd432b98ea189c5e28576864f0c9c19581a88f371a1c536479998e230d43c6859a8e7b391439e8e4286eb22dc3dc437386e60dd4641479792c61e565698aa8815b02ac0568a4684f3029413c82368e4f163c393479386f23f447d98fba8f233f9c7f483791f6613123c7c58d1a5612ca0e7c8c9104a073a0d0c947129a06aa0cfc19f03422d2a3bcc94b17011dde5c88b848c1f163c63c839904260f6a005c71b1d6208240054285a0e62c3c83a41e383c6183c1424775a0a2)))) (q (q (ReplayFast.packedGroup 6 0x17d24e1cb9112962e1a2d2ca030b492706285836a8f233f2463a8fbd1fa21e424dfcae10a7901a64ff806882db06140b649bd922e291a4ddc9af134b226c3f84815921a291a236c17308d914a678a828f1e2d10a621384290c32345c29446178c2e20540d5498f82e605aa37cc0d10df2033c06c85a681a3034406e85a68ca731e41cc86528e0305fc105429b85361c040d74059940624ac3824025804a01624adcb5d16c63212307c60f035520a624c84948097012c63944f3925a2b743478c3d00bd0ba627982e88adf31e42b785970b451d662c98c1b09191b9e49383a28417164c604848c8097012c501820a89b3263c26c45d3931e174a2d0c8290b41176e41485da87cf20a41f3400792b61b9c003425b92b61b9c12d441192b61b9c208422992b608a2243c95b0dce121a0e3c95b038d0dae373836a8b931b9c2e4400b8dce002c7748efc872f263c1cb42e9931e0ba2328c8291ff9151e3738ee6892f1b9c772435390523ffa105c353009605fc27584e1106220bc49e8497055213ac270820a86a7012c0bf84e109d62c241a9848d181230cc5fd449789022bfc5c88b8686a7164c2be8532856b2e4457f894b06a5082e5848c330a6e0ad42c9848c80d32584105404b98f2012c1d484eb09c213b42a38c7100d2125c63a460f870e1e2c5a1449798f212040bf857d0552083424b849919f626f22a3c04b18f20ea427584ed0afa15aa225c2bf0aa1012e3ac8c790096112c3ac860e8897269463a404b98e201a463a894b158231e427584e10552012c48b865080d331c427584e102fe15f4154849719f6112a025cc7909d6138427884ed090205fc2be82a9092e33ec2258c75137626f44578c7909d613bc27884ed093231bc10685a3118e085c15b84e70bc6012c0e587ad18da01a42a349bd987a2bdc4968b4c80d31e1c03449bb98f2085437485310aca06c41d383a509320ae40d4816b15ee0754101444b89d6138427784f109da12043b98c6f0f1a2bdc49b42c388960b0c1ab405980b2151a2b5cc790ad6334429849b7987e017a4d2cc7909d613842768481076e0e440bf857d055230fc24b8af7125a26924dacc6d0872100a307c4f109da13ac27784e10ee631e41548af70c1d26c62028caf081926be3c18b57126d26b601e82b691eb085428a460f89de13ac27084ed18de31e42788481072205fc307857d04260aa461f84970a622d6449b87e503aa1e243c1892502d61eb415b81b1035622bc3358ac1122e04a430380390dfa038c47a475989c213ac63c89ad0eb20aa2348c86f0d2105d60ba816a935b029c054893c935330f444e403d809603bc01e49a781ba16224d2cb5916990aa60bf857d0919052e154814b1121268e0c2816a932f1444201420b95621af43ca41e38dce20a44ad81e30b4226441054995864a3bfa289cb0909f1022e584851280c7018c024808a82db05b40b549919f8e16dc7e4498fa1de30fc87848299fe6281c7fa47a783961acc35683ec851f0a3c14581ac8dcf3b6c10a8edc87b731c47808f0d0f4d08566398829042a31c211ccc790b760e641ed41d184721b9c0e84877813631d43128876927731e449d85608923125465e8490923b42948109093206a24724c5c41f12dd260e3ff909692c725744b181aa92ff2e645c04635837a18d24bec4a704e525ee2d7827e830f061c0cd87e492f315f411a497788ba15f437f440988163394204497188720394203496f88720394205493994da352c53548098d7a24e22c1c1ab1012160a43bc8770aa125b61d4840292cf2acc564840c847f08fc4adce03039638120c1c183032a1f924a8c62715ba27724a7c7df1fa925162068ac30cee29124a1c57b08ba0f6c668856a9283051c1f846ff8a121bfa49fc41b01ca102249ec95312b206aa49dccf508751cf640c881b035508fe11f81c70e7a38ba49cc8af044124de5a48d3f169524d60898310886710cc20a8406926706f40dd82b68c9331c446c8648926331e4234880c912f104c44b46378d7618da491cc7311561452490cc73103a145248fc21b1e3e3cca48ec3d3210523863c68b4e8bdf05d4246421b91c2086a139c8e104e508ae470822a8ba323842e841f191c207c20f1c8e103c5001e47080068417238410544d9a11e099484b84d90bde420c2e9907f034642a248dcbbf16f51c46560860b0de5150663c8c0d1406150225dcc79142e14ea237cf23097613443884117857e11bc304867081b7045c51b8a3101b5218e637861d10c5244e15c859f16891ff663787830ffa161a386cc710e1a3464385490f98e2231c37481ab0f0e0f7a485c92114f20d72484cc6f0c4e233c224465d8cba236463645798af215d2482c9630c4a15da481cb431a9e2d12480ca7d020629ba47fc8d90f1a21aa39fcfdd1fbe031439f45a598121f12255c5a50b0e010425583628f7f1f0468487be91fb02cc05b865691f722944588c8491f318743fb85a691ef23bc0f048f5884e31b2479c005035d130e29384c291330abc44c8687058d01d603a84948fe31fc4158401f814a007a449c61f1125226e53c889a91e318844928b4c91df09ec13a8c82802f005c00882b691db02ec029418d98e209dc0c6826c83af31d41b68c9b03ad23ae45188c10a7120865c58bad170d207e40f8821035523a67ee83451fbd239e4638c7280af) (q (ReplayFast.packedGroup 6 0x22561cc889494a7187c038489d987a24ac585889c94a3249448a857e91b331c461e868f11b21e3e3c6878e8ca33fa43284a438d6612ba286cabb0a1922ee63c81eb03d11eae5ca88bb0f5528fe72281551c8528f624a8cb9091d28e62c9857b148d28de1c384f49467303463c484597222bdc5c144dd8c4a0e1a253c4a704e511ee84f90a10192137426d847a800f121400348439086211452545b784ca425a253ca0d094d035e06b86f2832f19442db819694633f445144851946203944284a31839607722d8cf3704550a662d8841d053125e60bf8978945b231c374882a94573b3c24b4a299fce1942513c217043206a24e7c94b139d28964f690a09447209c4154a1d846232dc1194a1386d63bd2506c36b0949022e0458c7894173ef47e84a09a04227f67f3865120190dfe7ee837f1fbd1e463c88650937b30244de49fb8daa1a6a400c529000a20024fbc215042631c44f9cc7313e3231c41549efa0421eda432cc0917f5086e799821a8eef2bdc3bb4579925e0c0a14cc2990af114662be817f0a321194246469b8e3221922e9c5e90ffe1a6c2e949ed89b613740d649d78c0e26724e7caf7176a1dda4a1cc75055e1a8c0d782bf1a7624442bf48f998de231c3a14885922e3024376461b95fe186a420c8f918dd1f1e58487c68ec32c2c19a44ef922e2e4427744478ec21dfc2a242c3888e0b0a3e7c685058d1dbe0a380528db715f43e7465d955a255455446439832305464240db883e2e4460d864309c619b449e80da8bf71a2c2fd44af919e12bc69682208b431c7c38b80b309f5001e00381e30b4217961bc8fb28b2b195c68983fa8aeb108c2ba4573961230cc3ee451d8b2e15cc2d144ef8ede2cba276c4c50b4111de48387d288b330f4637885d11390e5605782af0d0a0e52200ca7d0f450ec648a8b2e826b04d463641e998f23034442412f854a0fc2049cc790732250a03cc7890595016e49285948097275c63c805b039613ac27084ef09da31cc35c86b700960ea415089b5041a31d403c859f093231bc63884910f12273c21587670a8901e64eb8c7909da13bc02d81cb18e613ac02583a9041a0ae44da8c750d72280435b8481125a183c23b404b98de275c63c840100960854109884118e1012e36d859309da13bc02d81cb13ae31e463986bd0d6631b402584f1080213ac27086530b46024c15c812f0a4e147422c85e518ea0b6c3ce8c710d4e197403c412f93ae13b4277805b18e613ac36d85930ca6012c20084e1090227b463c81cb0b26168c15c8b9303d2304c60b8673025e27241d883f7137527b6246818105dd26ee468853c8db7275c63c84010db60854109884118e11b6e27689d718e613ac270865313761b6c22c49bb89da13ac4eb8c730ca631e402584e113da016c0258401137527b62be848d03020bba36dc04b0902016c35c86b708562e4c5c384010f3a0b6c4dd89a50a4e1b6c4f649bb8d721adc1c38481158226ea4f6c7b918ea1d9c1f249bb8f3a26ea1d8cabb0db60ec24ebc05b18e613ac2708c6f14061adc35c8059071e1eb43ba82ab0302082a485c1810f8105be0b789a2905331cc40e85668f8f252c3e348058f0e151229bc60b1732054216dcb93113d016e02d88af18e5016e02d84e109d6012c40285370416060416d453780b62c246198a030a6d201640288af18e5201602d84eb09c2012c2408c73004e14544188805127a27a2402c57d091a060416d479b87ee2b5c25844fb83f231bc0d7861909f5016e02d88af18e519761fb89c88b2b2d945a24525924a058a25acc730e7a248a02dc05b042a159a02dc4ed09d631e402d83a90afa14c202dc05b09da13ac3298c79009613842408c6f096a07a43398ac1025d12d62be848d03020b6a0c1ca7d0f35016e27684eb18f2016c1d4857d0a61016e0258c6f09da138427584590f3a2e4c44f82af0306149c63a865d0a4a14744eb865318f213bc27880790c161ee40c0876700b6164c34a890d18e6037c402405b8b460ae425a86a702d6016a06fc82501bd116663c857d1052168a03ccc791726227c3ce82af062219e433b8673035e199c485889b07ee2b3c56d85931826305c2d185310b2a12d41d2845902d601e44f64459875e11624f6c511112e101a0c1c4ed09d631e46388183075215f42b5418398e213b427583b7030520161f2880488ef31e427684eb18e215f42b54183809631bc27684eb0ca631e42708481158227b4335867303d20e442be82b90a62123424a818102ee11dc15b81b1070e276c1578183035d27b60258c6f09da13ac3298c7909c21204097857d091a060416d41e99726227c3ce8af7035e24940f44183924a2d940c181870afd201640281aa93b71e0c5b38936825f2e4c3ce812e80b72b241fb8add00b6272463680ef056d07a663c81af0c42226c4ed8b4c825f2bdc18882af16ae1db449b812f03d127a657b861a93af275c63949e78fee18143dd49db8572164c2d149d793ae12044aa8af70c35276610a856693af012c4578c7909d613842be848d03020b6a4e0cb650afd1bde75889c118dd035e06b86f6886b10d4209840693ab24b44d440df8d1a037a4e0c2291381274e1578673062126d635986bd1369273e35c88230542273a4e8c9ff0d4d273e411882507ca1ba421585f481f303e40d549c995922ac420345f5921a) (ReplayFast.packedGroup 6 0x24b44db4b7386661e9a4aec95d0fdd2dbe00c801b003a0f025b5c21503b92a661fb84390ca91e7e304879e8d4b18d428784fe8b6704c435245859582182c378450592922a6214ec58505fd013e13b804e849f14142d9829d049d1f460bf87d082f7182c3dd412b9582182c095890702f504ae45787ad02561ee20bdc17b1335148663c82c10a412da656489b096c716ec2734b6182ee049a552c2a11549133e26784d5028d01d603a848c80ff0d9c03f8362965b22bc59649c7925e271c1b14b5f856e265a08fcad7023d165e1f385dc84df31c4109859704f609ba3a9cbb111f5047e3a9811e87030bd41c088ee956f235c0d445439162150a202c63f08090dfe497836e818b28a455b837f018a14a44be44418b3a11040e44afd95f62bf25aec72d0f752d663fb87bc96ab289c546485b9582216a5a9cc3d030514961578525035d2d1e63886e90fcd2cc663c881d181a2cc2027c2f5009e06b21a2c1510689095612182550469148661984448a2f148468f851696832b04305839e941322bc5044231824e08c433c871084b30964125812694131eb42b34543957e150a2f3c6c515ae06442f3488798f2207444343d387a6282481a480798f2280c4034543980a150a119cc8311de0a541194073820e01ca4b4cb8d170d22fe1fd82af12d1215645f85388c6718cc0fe867310a92cf62c685991a6231c234cc2190131139e1998698814b0854273404f814a013a59bc8a90e7a159a476c07d01060dba408cef31022086a3bfcc6d028223b213bc277166d1b763bf86dc967701f404181d6932f10e44cb4b398c162e6449e899a966f05f40934b1196220cd2598c5351aae14ca448cc6d02822242596c6bd0acd2b8e78f822a946f256451b48f390f223cc14749958fbe2b8a06cc0d90b551cde30387370de91f8635c87e086a73fac1a944d192fa13444ca425b932a096c268897c9237245c1544893912631ba3c0c78118e913764b084dd1235062e6378c710f1a1b54259818b0b351e6663a8fc7097213b21c6cc71186a31bc3c6838d0f321b540c5c10903152ca620f89b085fb24f417e81b50a21236e39f81b711d11fc65608601073d162e2c587f086f331d47e4837914611b2e56a8c3b11b614f22c5c9110d2915d63d6892283172d2c0c5815d035d148e3658522849f162c2ba4225849e0892593ca6f1a7629b2592c6c514e11e0615f87809647164c606856a8cb731c446388130cb515b6109856c8cd331d456e86689643306c200432b98ea24b456e832a963b189446f44018cea1002214c0b108510c36362830c83cb07942424b1b81ca103a529cc6f119e294a58cc8171fa921be109847507760adc54947818c3a0a7a32dcc710f0221bc32d4b05960a31ba58acc75057e1a8c30e8550926b24d42c643df98de231c30f81e685e734641ef42b998660ae41794b138a22103a24ec673093911b60dd846c868b0d144cc4ab79f9231d47de8ab71fa23ecc1bc8a28960b06ac31288c703cd2bf648687d284cf164c6048530847708ec1334abd8f1a2af257ac78316892bce3358a4695e303440d7465b87be346432d4aef81de101a3f0cac10c021f82576c6750d0e158a575c65319ee0bca574ccf70a612b9e58085f495cb071c1204ae39faa2b7e7f5854695b30e6420b89b085e70e6417949f188b627c23becb0310461d8c3be8544959b3ecc55b4abd987a24b44814705924e1c1255bc4a11452194425c8fc909892aae2c9857b0f45203622b857d10192a9e40e87a91245290e3638a98932b3bac208897d132a09ca516cc6d039612ba4f8c74b037d25ae40989f092d3344c526406f817601ba30bc6bd12d625a425a40df8d6e037a2edc1af055e158a2e8c6b9012e185a1c9cab10725111e5868819088d097e2e8825e83e307c412f42098ba208221cbc1f10411093e1cb824e84770e5c11d435386a6176a2a3c353202107ce0f9854681cf039c2a3422b9e7208aa24bced1092d12ae0ff84aa936b28b4639481f839626d235ac81f0d69255e5218c72895f12bc6394905903a31ca3e3cbb50f8d17d650085f48a3b147463c47a78d7a1e9a43bc09710ed23f605c88fc8a37241463a42998a360a6231bc9570c6d238e5cd88e28e0b283c38247398e7231b21a7c82315fa1e2c1a744d789aa135c1524aa5870e2972550cc6f0c4a2a7e463869c927f0e6449f4a9b81020a9254ccaad0f292a5e49e8b7e8f4331b40a387a0952b31c4412868d118e0c7a3f1cc6d02861f8a3fecc6f11821ff20e1cb61038517f630a85fc9527027c0704459987a1162548c399083619fa241c6f111fa120a4adc95b21412a3e56087e10c021cf23f3cc710d1e1f9a546c57d0a61028e05180bc909f23243a944d9958a213a243d0dd09b109ce243827293170c8420f898b151733b44b84a89916a229c1e74a25944a427a4ddc96116f51e3e6388c3d118e1e3a450c8c710262282210cc3913750e4e21083931391052e0a58c6c89b3409c26c4a8785ea287226cd03905020a0c26c83d3206a40648104a51855e188452881ae950b0e3c2d2442998da02cc214420187320802541c9a11a862662540c57d08cb11942984a7195ae197222cc71908b129ae342856293bb279430e89dc94c342840648b3103051c262be870894bb24f423b81aa893b29f4526436b86d612721cac0b50729))) (q (ReplayFast.packedGroup 6 0x229e45388b519090d9e020836693cb2edc5c34137879e04da4ebc7f3054d146e63a892d178a146a3f5c92d0fd5101620d84048baf15f422b85a28bab17542eb89911fa91cae3958c6c84af1e1c5a3425184a2095c09948cb978a232a120c23f04811d663ac8a4c8e672b74399475992321d624cecc7512962c52351cc7512961a8a3a0c2bf13ae1d0243fc87f13ca181c4ce482d93fe20b2515cebb145525765878bb7170d0f3604d80a1015220bc1e645838d8e1b244ae858297f32c2427c429d9866280c5fd4095812a23bc14e4bf798e6233c1964bf593fe293a0c7c60b031d03ce4aa8b9901e528fe569892714d128c67868f2282f72e640bd4801947e2002434cc751f8e12e4518453795a61a9a079cab30c1614dc079886896972bdc5db8b4a8eef0ccc3bb46fd8cee1bf2470cbb711c11f3e15787cf035d2e965d28c7897e7263c0b9825489b322d426c4bf181aa155208fcc6d11921a3c08f4691835e1a44343886a826331c4464868f026129ae4d78c6e839314ac0e44a658ce629aa0e4c59d03911dde19b8776897731e441784ba8e7729943f2452f98da1cec568852e937f233c21446598cb231b246acc3911aa2ecc4df4bef976e26ba29acc01184e14d25e9cb9917a50556030815501112fb661f8c330b452fa6283804b09fd29ae39a8a7d14d52f9605b80b3017230f42924a079406281c091407990322c3403c4be1927a21224d1c95911131804444488b98f22c2444547d58afa1f520b8c1711345064e0bb8192938711a44e14af192122bc2291cc6d119e1b142914611987e30cc3088c7897bf06ac0d08b1c871301841c4836697bb31b419985bb087228845d88c7317da22bc28a499d9a6e26722cdc7710f710196463806483af00840118c7506460a1c17b852703ad04262cd810909652f6e0c0817f0f712f6661f8c3312752f5e63781af0e5a03542c4495198de18643fb82a68dc32b7449686e114d20afc34581a112a12bd65b38af495db1a441578aed035d2f56585847697a725545dc4bd18082019c1388c6e94eb1a1c53e8a74979f084c09344d789ae051a2c1c1ab124e160a5e6c215103a0af2330c661057d270e28789c2924b31c4637831f0d0e30f43c6870d0daa06bc3108925169d270e191877288572efc2154025867a0092215c42b13852f0e23a82b6977706a427e8174974f31bc5db81f8974b30cc4458d2f0a751e5e3cb8c7286ef18941bb4b6f8b760ccc26a47978d92285c55987968e4f085440e872696bb30dc4324ae792be2b9a574cc7915d210ea432ca0315fe2192546cc3f187a0e44638422f8b560444117491b9232246a169ca4f173e0b4a26ac399174d0bfe6378627178a0b3213dc27b09aa0bfa393c2970e4d048e5468c78821b048c086858c96ab1acc3398ac10e6a2cb630588af0df925d60d5861f0c7909c61388c7483e707cc76280e703b23a7c6648ec692e725cc488897516b922ce4a588b29623026c5dd458b9582162a521ca05148529761508a5c95d710e41fb892d06391a8610986a0818b031463a4ac796aa31e2504ca0918e52a065408c788f0302c43c045758aea31ca538c9ff14e113be60d84ee8ba302742e8440995a610220e2cac703892a9e5968c728a0b27fc282496b95d631e22b9caa718e510865e184208ac325ac6394477940211da29fca030ae50f8663c83e10ac114ce63c853f1a9a14ca2c8c59118e12a4e5e68c72938f2fe463c42f398e20bcc2cd471d84461c722a1cba50a8523ce1fb89c68a2f145c636484d909a31ca43ec87d11e5283e5078b1091af084454943398672235a3d5cc070f5520364068c7881bf281406f45fb940a17ea1a6cac90699222e4458c7895b316ec1948ad891d72ed44e143c191d631ca1b6c36d006a0d8a0c6c621035e24943f2406f831a2dbc638806f07812dde10a859317ce14c259bc72d054d288e5bb8c7891e32cdc639477b98e6009c1c78a088ec7304c60b8c84825b30cc53940f9825a03e22c7cc79144e194a1e6c77b0ec61afa170c58f05c20f32004c8d100110efe5cc860b077d0dd65cc837488130fdc56e83e30811201605b80b3176e23c2218cc6d0c3e1b0c21847af98de1e1c40287af0b0d1d965118c7286eb1d941ba444b98ea2efc2254667857e252c4eb8666964b27fc5924235842623bc11a49bb976a20e44dd4bcd844234b40ee4bb997722dfa5e5cb0f08ba2ed43bc4bc9987a1a1c02f479d915e1e7216bc2d7035129be5698c33125a285c370437f97222df218bcb0d176e0c5a12dca6f06fe29b20f2c25b03ca25f24a8cbc512a11f265db8b090f9101b663882f5035a049c036826c978f2f1448142ab905e0aaa459c1eb173222ca55bcbe7087d0dee1bd88ee86630cc455b45ef8a1217ba5e0c8c111a20da25dec29304692eee3c486be879b05fc1e64bb99aaa2df2237cef307b63c3c2374abd978a2af24b0cc7515a6258449685769763072c2014bad8b7611125d5c60b17461f0a5d3c41b163514b640d852c974331e42be84570a612e7e081810d0f4512b625681ae90ff279443f42739e0209ca4adc95b213d2e7604f87d0971f2b0401c47999f661e622c2c6730b090d9663a836519c60c0a5c6c50b18dd1c7605f871d02651d4663c88270ea12dde413853a96eb31e450b842c897731e461984ba838b22d460181c4936f) (q (ReplayFast.packedGroup 6 0x10e43f189711592262c5b1855f002e153c2a98bdd035606c406680c7019606a44cd89a117362e445b68193044622443ee814700d9064e038844f03aa001417a826c828f05dc36d80870925049e63a8c6d16c6154c04a85bb12e2108c2af80170a9e10e421980a1015206d44178b110f122d7c03382d107e20c1c47b837d00e5024636486c705821f2a046c2f5179d0206463801f18da03c43e38c750b76072c35e8a9112e22b24584808d01ee113436b8080811b31d42dd8c6d13162e644b88ac9118e209c5db822714ba1ebc18c4081974e0aba03bc6bd186631c44138489061e02fc34388c70f1a007c63680f10f8e31d42dd81cb16c62f74199854f002e157c03b8c6d08722a442128971017202cc00288bf00e604ec1458067024e05dc5af40778e5a2edc2c3401f98da03c422e87c718ea16ec00a81cb12321af45488b6317ba0ccc21c854f002e245c48882c518de007c497827300c631c4187878d118e1a1c255401f98da1f1c63a86bd01e216ec22e83330396005448c8b63002e245c2a782c518de25c42118911120e10cc2af843917ba30cc00f80f10b7611743e38c750d7a0ccc0e58a9118de0054636891916c6005c48b854f058a25c42118911120e157c2a9843917ba30cc05f8081011a060424782fd0e5a17d46368c7508720ccc0c081e1091e123403b8091011e137c14f8041054e088c21b87a0811b03f400a80f10f8e31d422e8b63002e153c16285bb0666072c5488c6f1316157c21c8c33055606ac0d880cd018e2d7c035848f091a2e6c26f82f90f7219c439688bd11520e240db8b9f08fe27b45f187e4810303f400a80f10f8e31d422e8c6d12321af45b180170b76072c54889170a9e0b141998c6f1222241c2af8bdd18662edc5cc808101e216ec22e87c718ea1af40e58a9118de31b448b8b630a9e10e45ee89191866060424782fd18da03c43e38c750d7a2d8c2a789190396245c22e8181091a123c1998c6f176e03f405f8015002e0b1448889070abe10e42fa81e109c2212403b829f019a25cc020888f08a1020615582f903561cb40d88b53173e2d7c6388be302ee05ac0c98646803f29a4536830f14fe29f43f185f504ee007c0d6808103020aac3d6408198ea123c2468bcf011e020404688ef0a560dba031cc750b7631b41998971084610cc5b1855308ba025403181470db614044774273981a10042fa414798da31d45b1854f00c605dc5e74095856610da031cc6d18ea2d8c2af854f04ee16ec1998971084610cc00b855308722d7c13980670a56147c1f8836509ae051c031809485fb06dc5a98b9f18e22f8c3f189ed078e1f9217cc2ab0ebe1ef216bc21304ed09ce63a836300ce09ca162c5ef06610a7e636813b15360d8a139c1a9002e0b5a0d9c41f0652101a0c1c9670d51046e6378bc5108207e40d740f1961213d424040e188ce1b6a060c4d104e502f63c584b280e70a9407f8072813f102c2ac840680532d8c6364015874e21f401481b3002a02f4070887d039600a419b80cd074e12c41fb8d1f013e06cc16080c1017e1a62060c82f14060b1c16240bd85fa31b204fc0e1074e21f4014833709620fdc0e581b31866234c0d088c318ea027c05f80c10a9500a607886c318da032c070887d08ee145c194887d01c20e9c07886c318da139c63a892d08ba032c0638a03002a003461981cb013e289c34c80bd0fda02fc638834d15b62b3c593818314f600a46388827018e30cc08d82f90f0a223c2cc815302b209f43e0857d143900a615f82af053e26843728baf1232245c48d857d0a8623ec24680291215145e58486fa88ef0e9c00a80130962265c63a8bb515d50b1636e8951055d03c60d982c101c20e9c501887d1866072c34c80bf08ee0e3c0d587750dba1f6c16282c718ea28bc51a82af0cfe107c36686fb01aa03c45b185168fb7072c1fb834d085e2ec437d833318ea2c9c53e8a350fb503863628c6d002a0034513809f16a20e9c0704b5183962d4405f83a70d312d461878c6e966300540068a27173921f62dd8b0909f231ba3edc2bf0d990a2e14580b3000a1f6c43e44ab8e5a12aa58acc6f178a2c1257dc63517752886043848c8e0f084c38348cb8b762cc2427c8cb18dd1eee63688d3109d059650081648beb1cb445481f7035e182416a87bb03022e6c246433598da187c467865882f32bec2fa81790669259e5f885768ca331d44a48b148ac719d44388a7d0ac50de63058110832f0de40cb8a28878b259c1e24049987e2c9a01ac03500920fc22adca2118f11316514865113221312060cc730ab6157c10a8337103e0302325cc6d0e32192c0d74a6792320bea4c7c0a7012e028463987ef00c90b7e00a82de8a33086451382df85be14620e0cb5103811fb607687ed0a9521e623a898e90af31cc35e885686570cdc199832a8e77299c39d48639082349443143e1987e30cc1f0427d90f209f4638488798f2280c4434c138752280c2984c11915e31ca607c99b0def142437b4c0b9f9231d42ea85d90bca1f7a392c33706fd04fe391872500e101860a18061027d301e1be837a980b22bc6394c039232266a399c6270e652ffe20f832112e11c062268a4b12321c025fecc6f1d62142c515443b88de16c2175c43b19f20baa15ec21f05791bde22e891a894b1bdc25248b58c1622bc42d8b8f1279) (ReplayFast.packedGroup 6 0x6ba262c4c5201917466388c3d0c75173640e8c788a8b3c042a28c7084d70b1c1f7826a829b24b45da8b4d029a080a05dcc6d01ca02ea2e4c14903e900ee35e803a8ab3207c2ac45c7882e0c8458945c596320dc22cccfbb095515665b486f280b3280402c4545942616621b5ca1306d513d60dc829089570d3425544c795821512061cbb5106d02ee63680bb0282030a01dca1709e900de019803b07e100be017803707e10e065cd850916f9027604d809d0701129e63787f7098d124e6388f01064a129a226c5bb0125055e2268c72805b31bc63981b10b9206f463781b118e615640ab8c75155a00b401585c5119e31b435e843907e2124c2e345c9952a171e1c387ca8b8b202463941938afa013a0abc9ff155a11746378949178a064c569892d002a27742dd85c518e2171c3f981f90f06223c0ab45c795a627fc15783ef0629055e18a87bf02ae244a2e2c8f9187a1a9a1b8cadf0f260dc22cdc325102116667848569864a247a2b1c9ff07f515765d1889f0e5a1e7c0d7455998de1f2463c454f92a214922a6cc730d8a12ba2a5cbb512c1151e2c98ae88a8b22ac37e42698af615aa130c04100e104ce13082690265150e63c8a2712d514f6050809b0c460be2196c1cb0659145e47281aa8a032ecc61c853c83ef22a40fb44fb9592101a27acab30325139e7de84a088cf119c63a44e18a120aa2082cc6d0c4e041439544d7958226f226ac32916510a4639f884681d303a414844d18a162b9450644b3813e2e72255cadf06e226447e8449798da10e43f144938c1622bc01c866b02922cb2248ca1115e5122e63788cf09f5122663680ef10c1120e05080a71062282222ac455092111fe45e82970de511f610a822303b911de40985c688cf2b4c0c1444f987e167c5a6444d802a24821d8c1af0c420ec2022cc6f186601146398b091092254c4ac838f175911161b5891f04360c941e3404597322c245be8959008a31cc1c78c33088a00543bd443b983629220a3cba3028d0e1625e836287031eb4457847c86f70dec1c282f486f70dec1c04437848228320a3c603028d104650c87ea881731d45698650879b09f42a643c79dfe28321cdcc71118e12ca02ac05503590e262498cd7091d0df66398015104e07721bccc711e020c947848ae2838f071c24b8eb115c90c660698bfc824f1724093412d861e0c642e583db02590dde3258c6e86e33fb42a3436f902e17521a6c8171fad0d263ef85d484573c84115421b9e42086a0f9c1f31ded0d160f98ef8801707cc00540e781ce3bda18cc0e71df10c3e073800a847f08fc2e241c7838e122a186cc6f013602a40508bb708a1036e20d80da836f2e8c0db418f816a063a15ec2bd18f10bfe4128823160901960328c7285fb234c4ba425b964e096a17cc0a916210bae4a48a4280b32c2c02c42df86661c92168c86318dd06ee0dd8878859b285451f42c58bae31e2155caf711d50a7e1bb8c748517115c3504287815e1e0213dc61718e509ce04d85d08183030463c406d80da31ca031c0ed00c509b6343856284670bac63c420b80220b7a103cb0707990096077802483e3254c5ea41ed94022bf20f0c94d163904160828af0823325245568119061906de3b88621122e306c597419392921e520c7c72d0ed61f0a0a3c8a90b35049e2e58126825b16c40f84127887607c2078cc711e020c942e640d3838e1712066cc711e020c9451840c78d1e30f447f40c196121d42051c92d0259027e2c9857d138d02562ce88ee812331bc46782fe810b088c15340778822030203ac379077e063c0d7406d915220a2031c39b01450146560822e802b0054028405992be1f4a028c7c718e9005635b86b9002a16ec16084f918dd005e4638764802b1acc63680150d7a018c40f801700ce2d7c0da86b70d722a9200ac0150d7a018c40f855f0a9e15740e586b318da10e404f87a707b2016435b86b905823474619806d00a201d429f8c6d08720fc40bf8ac91812024403b8223010a0abc51d86070905021659382c714da23cc49788e3060607b43808569012901d65fd882f1549014600a80630f4e1acc35e8c6d0872072c03683f1103e157c2a785530aba027c56483d900b21adc35c8d1d1866021403a8aa50c161f1c5cc882f09061dd45208a3b012201441a2857914d9025633c8a8680eb2b246048b93134a279c637405198da10e41f88ac905822f9c048809514da2c9c497892b060606ac01a834906e20d0c17a820b00ea0604028862d0a8902561578a3b0e9a1814378409198da1c7403b40858e8e161203ac287069201d2040cc6f059a1e242c380d30d3501de5f3882a80db01b41118c71104e20aa036c1cb0d6631b421c8133017e0c3c63740638d6e1ae4160833706661bea02cc6b70d72016416081ab071e1b7200ac0150d86347c637806d071e2544031406d802a347c41540639a3e30cc10382af13ae1c3c38988c2803f142431a84fe802b31bc61980f10b761f1c63a8c6d003e0054199806d039601dc0318a1715462a7426a8a7d12022932031c1b7015e02d46368c750b762a445b18bdd12e210cc21c85530a9e157c56484230fc629f404a8885117e293413b8679020606b4536892f00c62cec042851f04f608ca036c6b71612072c619801501e21f1c03b8091024e31d4040801f00b216ec22e81cb18da))))) (q (q (q (ReplayFast.packedGroup 6 0x85410c82170e1a042419781af10ba0abc3b48911138215fc5cc8b35170a256428b81810712182c1e4412b858a128c25b84bd17320e141b1833706422e140958387147a1804601409d97a6410407d8c6f0f1a231c5db85870dae30f406f8ac10996400c2898c79216241fc70c823f1dd6039c3b5846f061e423c3cf8fc906e2092c77f809d0a2631e407d8c6f118e037c3cf878d00ea2edc13081f1187a10e42be83210696044204ecfb309f208245878387140e406453082291816253c1f385d315be006c04e872c870b07843bc409d8ce60272125c51318f203ec63788c701be0dc40f886d7176e2b042be824b0a2631e407d80df187a31bc463879f0f1a01d45db826103e210e42be832106960442125c4f9161e2c341c38315127a1eb4300824b025628744bc867908fd0446637878d118e2edc2c38c3d15822e6430588af174e04445ed822f08b2016c58783888697072c35c84070c1e0d2c2bc437193ee31ba13ec68f18de231c5db878d187a0f7c2c3858d168e0564157816484d312dc1c242299dd638643b58ef31e1208fc073846f15c608ac13e87030a4a38ba0cfcc6f176e231c3c68587187a2274636868f11261acc46a852f0dd20e1c06389fb033e21ec45387a4827b1c6404082a10a4903ee637851318e204f407d8c72827b09a458784f881f7182c5cc8c6f0a162b0426585131c3208fc77580e70ed611bc1878ef306f2097c7808f09216201d475888af17a600e45ed9041203210f47958fc9115e400c6388291211e31e410983250afa41fc7758e19123e0dbc1f38b1906e203ec2e98791213e42842498b6509b62d9c09e8485000608a417a8e2f0d6608c221ecb9903c20e1c36143cb961e2d0a148c3cb18f1078e77584ed0c8e0064148852903c510de56f83710c8e0064294891e86b30d441ac848c829f3ac421b8c6e818b3bac70c8a29018a006c2528485029e13d20f1c14f03c50dce21e883f06e5144e2898c6e8b9712140f143d5915e2b045c7891107aa2c3459c413d9c32400c09e85c50ba6427c85080c916ca2d5433240fba0fe400c2e2900d0b96408442c85e1050203ec3db84ca80ef3bac70c8241141a01da03ac07518e5162e4e981ae8a2305e463788c715ee0bfc492422b9dd638643b58ef31e1208fc073846f15c608ac2c584a480eb01d41558c74876f40342ef848686b71c2c2ea40758ca21e842888ac118de31d40f0894b0cde01d463888c701be22bc3c2878b0c16241c343835b121d01d64a58bbf1582078463c85bb08ba084c1c883b7089a281c61f8761125a0c5c0d587ad0cd623f403a89770dee1e5203ac8af00e91a9e16886a68a2331d43288c790f42144406f845d0afa11563cf8c6f177e141c3c68c3d125a2a841c388e1099a11541c489190302016417f86be8a231e843288c7918e2084c22e857d18ea31bc4988565187e24b418b88af0c1607845c78aa4804b0a640bf83290b76084c2be81bb15f61444012843505ea2ef464147a198ea0c2c637412b958222bc5cc897f025601d23bccbbf070e2e643bc479f98de275455083868f2b2bd409447478cd6035a2c2c7470b0910de74f850b086d065e0cb900c8ca331cc6378c7503c2120c459458b8ca220020f2c2af0b1501de0f280b300ed1e4e48b8ba316811e2e4a587430d9d1e165cc8b408e671acc46786850e6a1cca3c0d08504c91dee31286da84030ca4100477587320a2a160cc37178a24b43c682c1169d1dc663889f318dd01de775897d100201da3b5c23f17f90f6e1a283da8ecb23a4514466192fa1d920cbc1970cc11d464ff87508ecb23a427643b18ee22e4c1d84751987a1d4233fd0a9201a247411d449fa162127a2bdc41f0cfd11962bd84648477110c11d46e3a10642a484986e3047519ee4a5867a84771bc411d475f955e22e442f4751925a2b4c53a40fba0fe03ea223c44707f51d364b382ae8e7f31e461388868e57260445f45ef83e217ba37dcbbf1339125e63680e5092d08ee372823a81f7420c07d45d38bba1abc42c85d281f741fc37d8729093e1b9411d80fb0e4b17b42f583ad211d1c0684186fa8dfb3f1c63a84b90bb116e62dc90a684cb099484c45eb8ffe17aa37dc7ff21311786813903a8b9740942f0430f861e172a005c00b0b95170686d85c08b87436c2e142e9a1b60ba2379d0dd0b811bc686e85c28dcb43741744105820a31ba28bc3870a2d03a61078bf28027004c074418f8172063a325c8130c950dee603837a8dbb20246394483890631ca17cc0a105f11b6e35c8802889b113463c447788ee31ca00bc01718e506ee10b81ba84e7259413945c58b8a14b2361cbb50ef11aa64568b9510bd140656d88d10a011a865db8b828cdb2a2c4b746619f6619b22a5c54b18e917466388c3d0ba21982134cc79073209a2079c6bd01e503c600580f08d373ecc63a8fc709722652336cfbb10d119962428e2f04511946722874d1c8514b67e38c75163214b20cbcfbd1fa2065a325c8a310a909f678b827d1e29191e0118021052118ee05780b111d1006e05b80b911d1006600c801b052118b615786048a5b12e456f40d58d02199429640cf81aa033c4cc45d3850243742e941c197522e240e04425866e109230bcaad17e9104661e868d082118163368a050f4517be3f785048baf1884470454198f230cc2a045d58212) (q (ReplayFast.packedGroup 6 0x5ac00f8c7118e631bc4a989590dd227ca00fc37f08d2149c1998ba1074e0e9400f40cd904e2d72062c05318de25ac00b8c7080c729f4095405380a6001c1558c7480a7001c63980f9139e3f24858806309962b04801819f1f66386411f8eeb00a6039c0c380cd041231c41928f0115ee31bc3b588dd17de3bcc82083791e120d244a783e71e56247c21b80c51f76177c7178fd1090e1acc608900d0c561d92062ceeb1c321dac7798f091f920c9448f8437018a0eda07cc1871e56018c5608007122e067c57b8c731f6631bc46e8bb717de410480c81cd01f238bc3598c110d62233c3158737151a04f20e6cc6f176e07c456089171722252c0f08501039a21fc33389e313c226e4157849d0ce62814522845111821d8a07cc0070346423c26590031c3208fc77580e7019a16c463883251e021dac7798f09123e1664357805304120d241f385dd05020a0c2f48af718de2fbc7e480c5201a40843db85b7215208ec07c908504fe15f454680930b5e20141d48485093a12943304063830e31c40cf83990572001c57b8c7318de23745db8bef100a1ddc3d3806318da233c2138429035e2a641e24063873210e403183ed01de11920cfcc73000e2b040f889a31509061e0038c73069e22d20bdca0309ad05c63f9876d175505ae5608b01160606ac49e888882ab31b456b865482a31204535414f800e31cc1778767116904ae3398a448223090c0b540f9a11e068c34440f390b6245c5608c09092224f2052c3f70872060a04ec831143e14ea049c5bb08ba15aa03dc38f0a4101de63881ab0dd21e1c179405b84ea2ef202acc71104e31bc63888c70719014e073830e8073104c44b88ef1779001e6398c6f000e13e45db8b0d0c1622bc5cc8b8f152d001e01c8c790b76001a028c04100fd00e6022800680630e1c27c40278d0a0ef2003c09d000e009c0498239042a1dc2013cc6f00ea02740038c7316e6006e013848317c1001e003809d003631e422e857d18de31cc35988cf115e25445aa80a50246168c1d48c3f174e149200cc21504261f9a003c01b0062027463c8c730072006c00c829118e231bc63988c7115e3cac8018e19047e3bac073876b08de0c3c7178c6d1dfe08ac12f80311f660d241f3860b1de63c241d6809d00ea149c2858c7908ba15f483f8eb120820ccc80c8b990996177442c805107520e9c1d2801f1d3e053c03b821b1f7a2b342cc900d0d5e408414087b70bd6420c1328729047642942de8c3d04fe16bc003815113ce1a7444c89cd1f910146574881f014900c600c801b052231c442b807518da10e400d8019052231c46378c7301be231c04e8c790afa117419185270f1a2edc22a826106c612f409582c4804b0f0c1e48b448033027400d8c7918e6006401c801900a20064012803080a3215c63840398c162ac445780f312aa2e64607403198e61af44578c6f0ace1b7430582e312aa07c45cc87cb01f20eac36d4025803602741c88c7908ba00642be856b00ea138410582e50061006670c823f1dd6039c3b5846f1e5616c40938c7318de423c2858e2f18da006c801907f00ea3bcc7589041004a3a7c120844506de0f9c00c8c711dfe01dc7de90190956132c54a85dd0d5e216414089830bda00e400c8c7100ea027400d8c6f18e6231c61e8a950f1a31b421c833318f215f45db889d0f3e09841a5811080733ecc566900d20421edc84190930e521e7c11d8fc90b72001c4bd4019a006386411f8eeb01ce1dac2378f2b0b62049c7798c6f0a163ac40128e9f048211141b783e700ea31b421c904118e6423c717801b013a41fc19283912032132c2ee8859003201d463780250036027463c8c7318da084c21c8333115e11742be860b173205ec5ed87fb03a60d64172834706aa101c0e582310b56055417a40199f663eec2cc86af0502260c2f680190f1a231c30588af176e2e641df817b04c20f5402881cb026500667d98e190482423c83f8eeb1e02124c5668039201a006431d902108f61edc3714039a11e41fc2508039211e41fc70c84a11452403481087b72106424c394823b214a16e4850827f16ce2d942e585ae807328a484f867e804b02746398c6f18da006c63c845d12ee13845db80531232021c637807518f211745db88af0afa084c1c8856b0ade281c61f807b12660e9c01c845d06661cc42ce821302fe15f414c802504aa090c1498a1d190619e421a81cb0e2100e6560860b1732127401c899913362ce45bc878913b6061a029cc71118e1e342c387b518e21e344638c79176e25dc4578c3d00b62274396868702121634411811d0f5a16aa018c21318da11742be843912660e9c1fc803d056e2bec0b8824304c6097450e80530062015200dcc7318de22bc0cf80150c162e3c42480271279001e7758e1909da078c00d81b90b9e001a0c3c18717ad03167dd80c4833f182c5018c6f18e622bc5c78be1105e10b2062cfc91fa2031207dc635007902766398513013a31bc63c89f70452194a04ec0fb18de231c28980df013a31b40cf86b3101a10a413e4229961e13e2095c2150afa04ac17788af03021c6c1ac8406825715f40bf851906b22bba04ec075087203ec63788c7176e1e34130809d18de03ec46386d7176e037c560851318f215f403a880d08ae04ac22b81f118de231c36b8c3d0f1a2edc06f8ac10afa) (ReplayFast.packedGroup 6 0x17fc2ac425f98e619dc45b81e10bc6299441980af016a233c19783a904bd0bce60d81e10036031419181af055e226c48a83a912890a6e1cc85c683c331cc63c853e803f31cc00f8c71102631bc54a82f918e631bc00f88d918da31c446388130f1a0bcc0f0865b16de27fc5568c6f18e6231c4098539107620f436b829a85f313e42df838683c331bc00f8c7518e631c44638813177e078429c8a93115a1b243638c7515a6252432d8c711026102c365813d0d0e21c4616890f06ae1b9a00fcc7318de007c2a68c6d05f231d427c81f110722a4c21c80e504460d5217cc505003e26ec639418f961e13e200fcc6f003e1534636401f831e27fc556801f18e631bc0ca89550d5207c454987ef1072206441082f90a720f041b48842838730a40e1437592662f320e4c2b30391063e00f8c7315260054226401f803e063c637435598e61af425a86370c0201042e484c6831f07c46398955115201e45cc87ef0ace23c42fe86310c061f340c787c3106a0d52132c5c513222b7a00fcb6f003d055e2da852b0881028e758837518dd007e6398c6f118231d4496827112922b4c1d189e113c6007c468861d0759007e6398c6f1182234463a82710fb22524569892d07460994226892d15a62f146398157142e028c1dc88ad003d099663a894918e631bc569892d0746278c4f082710c3a23444608265075b2ab44ff85ef0c86111a132c5bb08d2167c2b6423f847e1c5413240d198da31bc30c80d10cb10eae57b85d6873f08fc132c2650dca0892146c28d15b228b21caca0b056a17944fe438d80821fa21c4cc7507de0a7c150419b987a31d44968bbf0aee0e8c3ae862503361a341c388e0870b31d44a181af0d9e2afc01f41b387ee2b4c0d94287902631d45e2878d187a24b43c782f30ba204f4143886d10e60e8c3488943159e2b6c5318b5b0c86118c1fd438198de233c2a7437f942e119a1bccc6f178a2bdc49243759d3e13421b8c9ff07290dae56989d0834327340d043598c121fdc34f8358840f2b94103405395ee014a1acc60916b10d56556856286a731bc5db82aa869f2b4c4a48aad0ea224b45e289dd0d9d027604e8c6e85770aec44c434d98de23141d9434b98de2f1415586e0868f31e458489050a81037e637878d176e2a8446386d501be07fa197c2af0f45069633b81cb0f5a27240d2432187ca186a0b8cab102e1068e0d1907e801707cc005430f868a002a10dc3190689081e1b58569078e086a0fecc6f176e224a009c28100250316062800715ee13e4637419595aa10820adc1fd0a1a0f3a06fc0df070e30f4409801b04061d2422b84cd02b61a440ca8059040e06042be8388818b31cc3f0830f01420312187c1f118e61eb425a42e395ce0c6c3d6410598da2b7408242df81220f92165c92d062e0f92009c2830025090e63a8ad30a3505c635d8170830705340c140138026090a013cc6d0e6a009a15ac4e70989090e83f824285630ac4157875884871c043928229048608920cbcfc7032d090e372823b04860eb4847871485271c4c14942ab88e2342c0fc42938e1e0b1a13ecbb70c4e2b9c2284275977e2422132d0a50481097e00d83210f662a64561840c802716dc2f68229044a1b940d1823a801b00340094255a156170a125d0ab0de1090e855849e848342ac221423fa1521bc211dd0a9093d08c6842909284573ef41a64229a1621bca105d0b10b8108261a985de8073107401c412b902604aa018c03118e501ee03d8c78840f1ba428b4093812631e20a8c52702a107a66198a8c83c72e5c3af41e18c9631ca0e9c1270df9073631a89c2838b27fc4b641a5983620520d0c9cb00e1067e53b8acf157627c20c5c90d0875061e29a8c7882f722dc30941718bfe1932079cc7503c231e44a587ab0ae600240798533078220844938c0109520d5c56783a281e722ac28a86b70d69007e0d28356803703cc00d821318e6007c63880df0fc207c43ad40f398f2280c00f8c731156006c10a81e90f52145204ec60b116e2e640c7401f98de006c4fb8c6f003631cc0038c79042a2bfc2998c3301e6027449e8b2b0a79006e00f801b18f22fe4637401b98e6006c003801f18f2303440e85730a6503ce5c889e4808b31e46198af91812280c4e3401b803631d400f8c79056a31ba00dcc7318de22bc0b8801f18f2006c0bd87f717561d9c079401b8036007c0228c78803731cc5b98c6f003e006c63c417b940630240f2406386d2018a0b5cc6f176e062a0a7c1ab0342237a09ecc710d0e21c42c840c3883206aa018c94b0c5e078406180311616206c2ba412b987a1e34463869081f32f1449689af0f062c3c1f08bc6803f007c63987e103e21cf463785750f122c3416540cd86ea2a92062c03118dd018e3218a4a80a72d5c277401f803e31bc0038b9115ee16ec350401f80c6031463a800718e6014c5738b91122e2b041cf801f0fe2167c162817b071e1b4c3758566818b014c00f859f000e053c6398063058a2b0448b8aff038a05ec6048a030cd6293c53d8c6f018a254c4ac893d071e2334103882b18622694460860703de2a0a062c2df17220dfc4ae828b070224cc3b9406380a61dd400fc00700a631cc63880c5003e31d45c889170fe2252c56080df15ce06ac3be8741093a018c1d48a030a8d007e6398c71000e053c02980cd01be))) (q (ReplayFast.packedGroup 6 0x269c2d54055803603146398c6f004e0d5402c803d000e00e457c8bb700aa169403a879d053210e400a89f7065226c42018ac9082603b402d88bd111a1be433c870880b7100c6398355136200f4003801b018a2b642d28831105e3024501879d03c600544fb8c3315f220145f78017176e16a432280d71182234433c805b00022a142fc8615045e1bd431e81c10e962dc426c8bc1026e299c34a405b803603140f181c9007a001c57c8c33075a1a940dd851f009607544778343040a0c1c50e81210a920b6202ccc6f007a23740034027807a001c01c8af918e631bc6198bef00ea063402c80271406302415786730f45016601e88dd000d00e66378c7301ba00e446386d6807331cc02c80dd007a01d40618c6f000e1e7406680c503760e9400d8329074e11d4352804b0a56143c499864f02e603bc001843918e2061428e801b007a0a642be82e500b600e41b981ac81bb01646378399075200f40038af717de03140f4880501272b042c54059807a01d4061843900b231bc062801b065231cc00380dd15ee2edc0498c71187a26a43c688c7125e27ec36b826101be0d8c18189b10686012a077c0c50036086407d8a2681bf27fc558803d000e02d405b858a81bb00f403a80c500360ca40618c6f000e105c2c0840f01de03b41dd82890b1e15ac61f82dd05f631c43c68bb71205030e6378c7306aa03746398c6f18da233c01e800715ee2edc06c80c281bb00f40038c6f07322bdc5f783a901ba02dc560858a81bb00f4637800715ee2fbc06281e90319036601e8007042a084c49240c3818a021622e812280b300f40038af718de31cc01e8075000e021406180590c3a02c4057819f178a24b406280dd019a06d40dd8ae70a0207543d68b490b122a2406c40dd98e631bc01e8075000e2af463880850186016405880af033e2f1449680c500360ca440f8ae700d2140413981e3136208345648c3f089e0c5c54487470355016602c803d000e2af46388213018a006c1948af700d22fbc0f182af01ba0ea41d283a7019a1a940dd804b03aa246410186950b262fb206ec05900d2078c01e800715ee2fbc55e8c7104262b9c00d80c5125a0ca44d8820d04ce2b2461f89a5062e28145ef40cd818a006c49989ac818731bc01e807500b2001c63683550d662b743998627119e0e0c31087390d162bdc2808bef04fa0b7c39d81d10199016601e8007157a31c410980c50036194c02c847308ea0a6c1aa4085807a001c6378abd18e22f14496807518e61e7402c80c315ee01a42808bef1726136406e83a9010a02dc560858a810b0abc01e800718de2af46388213178a01d4229818d14a230a44dc89b308b60ebc042826a81bb10e445780c500360ca401e8007103e26c42018ac901de03b431983bb089e0832061cc6f18e622bc5e2803d00ea001c63686b315ba1ccc5fb809112120e0c5288101135607b40614059807a001c55e8c710426031400d80590572194c07c8b0f08e611d40c6829b01ba009a066c03d000e29444d281af08b627ac3b14093818a018e2be809280b3031400d81cb0d7a080201ec34718e6018c02c8155002a00f463a8c6f05c6037c1488c7080c703142dd8c7318f230cc4434059868e055401e8c75125a031463980150d6e1ae46378bc508ba1e7c1c38c71029a31cc01e8c7502aa031400d8063065231bc22e81cb02b619dc49683f7176225b41c980cd12662fa448c8059149a1eb452b8316829b07a42be8213072205341658c130e9a0fba066c1550d721adc066415b82b631e46198c73110d056e0aa81cb00c6031400d85bb04010556639867711561c42031c03d18ea01a4639403d98e6078400d80c50646018c2dd8c6f0cee11744ab8c6d0872056c0e5881f0d6e1ae41c9896d074a0e9c0aa8bb712660eb40e68561070e2fa401e81b518e2246410f8afb0f5a28e43e981d517da17ca0aac1e100c603142dd801b0646056c40f83a508ba31bc0b8895718da10e40e5896d0726141c33b88ab08ee31c40aa80b5015e1274158891917d201ac5af80670b0a0fc20aac15500c6078463780c502e216ec00d895718da10e4191815b0396101c4b68393018a117433b88ab003607dc1a888fd0cae17d44f389931471056e455851503e22a3a0aac1710cee31bc06281e100c616ec455801b06460c6c60d819511ea056c53e817b02aa078c06285bb140e1e8a0bdc17102b629f400d80c50646078403185bb18de0c6c0ca8677115605ec12f82f9031612d20adcc6f0036031419181e100c616ec0b8831b032a22ac4508c71034a14542578c6d03c608e40f0806318de05c40d2801b018a0c8c2dd831b032a22ac2578c6d0872088446888c111ea2bdc5db867717de0bcc06b8ac3158a0e4c4d8815b01de03b41d2893703aa2bea11cc3751385078e06285bb08e611d41d641a595ee306c45582db0f3a0ec20cac81f0d660ea46368439034905c663780c503c2018c00d8399051901b64c1823e80c71af40368677156227fc0b881e318de2edc0ca86dd04f623c4460882d16162b2c4b4806280db1af445589d900da08e40624155815e02d46368735065e0cd41504027818a006c5b98ad9112a0fdc01340dd98da233c0aa40d981ba03621d6c01b018a0c8c4cb8b5f126600f21aacc6d0d6626fa12fcc6d0d66097c63742f98036031419183a90542) (q (ReplayFast.packedGroup 6 0xe635e8c72806731cc0198c6d0d8a29c2019c03b013200e42c98045008e00cc08c8c79003e0a5c6388213009a04640728757067201042a5404d856e2f0c0748564806700ec63c804700aa34643438c6f118e04641d280330072164c04c878d009a010434e404d81d60adc5e18a2703762edc2b284bf15ee27ea023c03b18f2117401d8c790072164c2dd856b16ee31bc63888c70d7a0772022c0390232164c01d8c790b76039402a80bf18de06f44998699077615ac5bb8c71118e20aa019c0390b2600ec63c85bb18de117401989330ad62ddc63888c7105500ce08c803b18f2007c22e8027013216ec284817f12ee00e42c9829713fe015427f804d07d20e94019804f00ad00e608c803b18f2007c14b85bb13fe015404c804712ee142422e84e11232016c0238119007631e400f845d09c224642dd803913fe06f4499863515020b8410a80450be1016e27f804d074a013c0558708809f007c01c8c6f0426085c6388331118e34640378c74809b31e42be8c6f041a15ac0918c3f093231c410a88c7131e16fc1c3816a808f046448b803b18f227fc023804d16de01142f8404d98de31d428282eb0d9210aa023c9ff023200ec63c801f122e02ac14b82150e11011635e86ef0a2900ce14b80e5009a1b740ed80330e3900ee01d89ff00b600ec0278c33007601144ff8046809f013c63a405b98e230dc511882718de231c0ee85bf0d8e07aa027c2eb0f2e013a023cb75013e011a027ca0f00f500ee01d855f0232007c14b89ff155a1bdc3848955090202b45cc8be3170d00ee637813900b6117463785090232007c1548919026e10fc013857d052e084c0278497007631d209ccc71118e0df209bc119003e0a5c4ff821517ce02ac384405b80b604643938aa680b704642dd80e513fe015404c8c09122e1a5452c805b0202209c4178beb18e204e458d8c7512c6160c5588aa880b7302434a8a5f10c9015602a8c71026e31e450b8c330fd631d45ba8807013e011e08c881d052e20c44178215008e013c2f3849680ab04dc63c882718de231c02a8aa303b9015609b8c79142e016c61b8a6902d231bc4138b170fde015209bc857026d055622e857d02421424154817f12ee16ec2c782ed0352289c17881bb093625e4269819d048a0662075c1bd01d61d5a09bc1370b7607a209bc1371436056c09b8119003e31c40aa8c6d074e0e944998213052e31bc24b833102e611d40b68279035a2374013415b8fd631d20aac13714362b5c38b81890902122a09bcc7118de055408c8c710b76026407289ff026e04e458d87eb18e905566368ad70862018c56b8c6f142e29a421f892b071d05366378753091504e64ff8119003e084c14b85bb18de2ad41eb845d0e0e15f44bc87d10dee08f412380ff015a2adc09c4137823227fc46b82130b761fac63a8339150102666378119067a0fcc19d83dd07fa0ccc63a80990a4604dc63c814d023231bc1998c750132148c1f98155036a208c3c385f711ae30f41cd4155866631d404c8411187a0b3458a414d98e221bc204892d0c22017a09bc099066631d450b83dd02320fcc20483a081330ccc63a8c6f017e2f1409b8101013229bc121814d08161e0c1894099826e085405f83ff07fa0fcc19e811901322a0209bc0bf066631d41ff83f30232055409b8c6d07d60ffc637833304e2010438e8119017e04ec0a1814118ea24b41218bc5066e30cc1bf81b9035a056c50b804718121f120adcc71152a0574160415598f21a642fb81b50bdd053610a83ff07fa0cec1f9833d023202642fb846b08da31c44138ac6826f0ccc3348c6e8233001c02280e38b76005a023c13708ba31cc58784bb026e038c0168007067a117c230863f0eae31cc0238c7503622f446368118826f009c090859313fe222a04fcb09013d0486284817f14421bfa071c007161e117427e8c79042230cc50b8ba50965011e284817f052e0ccc01680e3008e03ac6368c6f03b61d5c467838c810f021c637411798da1a3c3dd86e90b6504363388425133103ee49e80fa815331c4054825681f7198c17e40f994ee2b4416340ed98da31c434780ed08620d7a077cc71187a0b3c5a340ed98da31c43478431168d039e5db844881bf188439681af0f060f3206ec10d18e20714343893481b331bc3fb80cf054d035e36780b3022e06bc5b682d0819b203c1578c6f125a1e345a9835d069a06845678adb0709030e1938341067e0382043c8e70d3901d66378291058a31c461f88c70e861a9a037cc6f177e1d0c168853680b731e461b8a2280b3071c6378eb10a16081a02acc73118e0772021c0e708de2e3451540398afa2cc2003c03d000d009e4bb808709c1005e639803d000e009c01c801500aa154c2af85a5105e20c46378017176e31cc01e8007018a006c4578043064216a463681d7044601ba02ac039004e31bc00b828b18e100e6062802700360ca4639803d000e31bc5db803907520e941d380750a4e07343ce88af05b60a446388c3d0f1a231c44c8745008223cc5a983aa807331bc6398027007a0314234820d0b3e31c44638bb7000e2bdc06c8ba0804f031400d832918e600f40038c6f00ea00e46198015176e009c1aa879d00b22b640f18a03181201541d283a7019a1a940dd804b03aa24645a589030d2a24ac52a8a77150a108454485f90c2a) (ReplayFast.packedGroup 6 0x7c01e8c6d01ca31d44a5866f177e03cc8018f2b18e63ac42a8805b07b616c434d8989130a10bc0d988be805f31d456783f7009200f4637866918da039463980110a02252c33780f3034a2efc84f90a1019211ec4ad8b65028600bc01b80350112230444080410aa2169c038815f1666176c5c08a6300a7261c395404998ea252c6398c6f0cb60492004cc6f002231d44a58bbf16fe2e2c6398c6f0b9a0f040798a33034a31d45df88670012061c1ab887706d2181445d401198de00443348c6c802301244338c6f18e600440fb8101009331d4008804918de252c63981f700c60492024c0f318de004463a894b0cde06cc6378c7303ee0bbc42581e4802303d463a8c730022075c637865b0372252c0d28bbf007a039402985010ffa117402485510d2e01041fb83f1004e0a92024c9e313c20b0c1ab864306d2070a008cc6f18ea03d44a58c7301e62efc334892d024a1404098801113c627840318c73034a31bc0d98401182a190c460804900820ebc2d3404988ba164c0d983a5126600f407582b7043e05d40e68bed04ba098c0528134802331d44a5812501e631bc33782af177e00f42a8869710ee01040758011056e06cc5e181b5043a100455281cd0d020122008c92d18de00f4008833b09ee18440c48b23062e18b4552413198de31cc63a850103e2252c33781a5177e112c4ce81af12861894567873d078200fa092c0f318e631bc63888c7050d03d643380f5020303cc519840118ea0afc6398c6f177e252c33788770c5a22ea07ac0f3146631cc2e68c6f18ea221c39f80f5177e252c0d2816d07820d5c43b81310c0a295c52d855481e731cc0cf85cd105631bc63988d1033e17341e08c75129600f449181c1029a1b4436f88210a6604040798c72820304040928357159e06fc1ce808e833f31bc0cf803118e9067e639818b18e2204c63788c7003e16ec01e8c751296213c636893f07ee174434b417798e23c042cd408f8df631d203bc8db09960f4a034c8c700ed015e034895500ad016e54f8c6e80af2f4c0cf89ff18ea027c00f865d07ee2e64637895d14e231b402b8c6d02ae039402d85bb042613c428f857d010a056c12783a5009a019c08881a880af23b403f804100ce2edc636815701ca16ec10989e9010e15f4042815b049e0adc0bb804501c2123c11e8247011e015a088c177022201120cfcc7506662f4a05dc0bb013e007c63682130afa064c13b88bd035a088411180e50efd02ee04f801f042615f40c98277117a06b411082230a96010405d41938426064a09cc2310342067c0d185b90481043683f8fb30e4203044fe80af00f611ec036400d8b76038c00685bb01c60e642c0800f0271006e086801a81b7036c01e41d784ea31ba0d2cabf0d51067e0d2819f04a906760d2819d0415045e55684fa819b1b5406640e7822e31c2054c0e718dd026e04d80a8831f11740c741c5838a0f6463c41d1855631ba0e6c2a3146501d603a80e280b7016c07140eb867a03aa0abc2b302ad07265b780e2838315cc63c41978426005428e4153872a065a0a6c7ab18f1038e07180c481af06cc63988f901ae1a1c53e8c3d164d047608e877b136904765df8b0b16f503e663788e70199030683f8fb309721c844fe807b00da19ec064401780721412003c017074a31cc18080c10382001a060c017074a31cc18081b30c19005e00b81b3018231ca00bc1b307ea005c0728c6d17ca31cc31f81b5039607c463780c70f1a2edc52986e881df31b4464895118de209434780f917ca30f4429811d01de24ac0d3816516a62b8453d82af0e5a05340a987be823b31bc636861f066a0a9c08e872c818f232463780c70f1a2edc1ef85870dae06ac0ac84ac838f17a40ce823b034b069411241c190a231ca0dec217056d06ce1d4855a834f30f416441a585d200543724075802a01d2042c015010902b600a80ac813f027c63c404d802a0132036c01500d9018e00a8062834300541cf4013802a004a0cfc0150495067600a822883332fe463c4195802a0a420c6c0150a85062e00a844c8313005415e4185802a08ca0c1c015058905ee00a858e8013002463c4171802a2a020b6c70518f105ae00a880c82d3005449d415d802a24c20adc015072104e600a8882826f005414441318d6a31e2092c4a918f1048e00a8124823f00542b24119802a0c52080cc0118f103d66188c78810b021463c407598de31e407a857d00e903d622e8c7880eb31d463c85bb0aca14c40748bbf18f20e641d48c7501ea31e41d485bb18e601d207acc75129630fc639892d0d2e0a7c4db818314e626144c489e3070e03f407a81010ace077452381a7178103a656e83e30365030e63a80c304e20bac26e40c398ea273c3348c6d00b6030c074841f01ca252c20383f70d2e26345dc40e9883e31d44a58ced061216b44c68696815b203463840ab8d0a03e204fca03002a31bc424895312b20e3c21640998d0a29f412d407ba032132c4f7406f98da202c638405598da1b1402a401187ee2b4c258400f801e004419e840480b70e9c46b401598e6005402d8be7115e145202dcc6f18e6016c5f58831105e2edc49e874e80b72c2414e401f803e00f202bc26f0edd00ee01d8c6c80ab31c46368131023d013e01c8504809b31b428e8940808f29e423c4045841e2d8201dc1430fad)))) (q (q (ReplayFast.packedGroup 6 0x1fc03e804a81030104028845d18de16ec0718333006e189c4e289b918da03945ff8b63087219b421981170846035c3668c711232055c1f884cf028a12540cb872e80af31bc6398c6d119e00145d381ae80a331bc01b80050b7631cc071805718ea0ccc04e80a503660e6448b805101ca10e4336811708462e4404080b5015e29f409483110206044c163808700821c8c03f851f0a5613ac0f88227005e084c026408798de015c63a8333014a16ec0718399013a06cc040800500a210e40728117122e1bb42c980b5015e04a45c88af7176e021c1138c71154a05743c48b1f126d020607185bb00ae31d4199809d014a0e9c1d2805101ca00dc219866d0366001404080ad0a3e14ac0d780e3084616ec21c833301ca045c48b8c731722033c02d808318e20cc40da80db012502b60028057013a029402885bb18ea10e419980e301ca045c04081af006e19b42118433036631cc03f804100ce0adc5e181b51722020c49984ff00b6036c2818c7102ae024e14b81730afa08d2041c91703be31bc2ae872d0c12036445888a50aae23444fa81ef13f21d8c53d84e28103015c63a833300a210e4040407d80fa020c1b2408198ea31bc57b8bb702a201fc020847080a3015c63a833318de00146398c6d119e02041fb8051014a00140d98399012501460288c73015901460d78af710ea054402840ad98da31bc30c88cf176e07c418688d301a1024e05780b50125029e63788cf18e20c7c0fe86e8814322a42ae4081814a31bc6398c6d119e06cc00280a1014e02042dd81e881031c5c57b81f106ee020446940a7976e31ba050c16b014231ba052cc6f01c6015c63a803716c60ccc2dd84b107ee018c050cc6d18e631c454a8c3d0d1e03b450081a6813b00dc071805718ea262c6368c6f18e600145db8b55091502464a887ce80af1e4c6378c730122038c3c98037000a31cc4c5817900ad024603a8215042631c4463837880af31bc5e28c6d119e02444698104809f31bc5e28510807b31bc4678371166d00de24080e313fe00e40028c7300ae31c442688b1114a31bc61e878d118e00f40fc86d7006e1cb2007c0390a090006009804f0b760e64071841b001e00044d8833b08ba05ea000cc6d0b760e64071800f026e30fc637800104260cac006400198de2f14639809118e21e340e78b15000224a40bd818d0795025e63680670269023e6398c75118e2f141a781f881170b1c4798938811308b466782368027004c63740498b26047a01acc7103561ba405e4031856e05c2009c01306c231b2009c013176e2112009cc73061631d406284f916162c3401a8c710026125c46788d3115e0882009c683033200d4638803118e60c2c63a80c5131640640b5908f09f22c2c5868f2b1f6641045db8337146e19b420d9003002631cc27c8b0b161a233c4698c050441004e71783190026206c2ba4013a0fe132c01a8eb101e20e5c1ed85b11816165c42c8fc9129e06642be8c751e0231c40628eeb05ae19f40bb84370e421abc1408013130601dc0e380b108f500c61858c75018a039421c8c73061631d401a8c71018a13e401887e3009101a63d680d480a731d44a5844a8093031441c8010806b00d40458c72806b00d45db8b99146e2ee201fc269030500f64638586806f1fe415d868710f6163201ac03518da281405380a118e620943608be5018d00d63468a05187a00d463a878d176e0314072843918e6231c4128a9504c21b5c2c3886b02b20abc6398825014e025c0508065031e0e2c07b825102662aac08f403592960474639403198e62c92017c06918e1004602b80ba8013002400885bb18e6004400488671195004663a803118dd002604e8c75125a03cc01b83f718de023c5e4894b0746014c0798c6f18ea00444a5866f055e01243348e2f0632034c63989cf20fe24b480c84cb0012007c82090031e5612e47e38c3f0b3e0c5c847838907ee00bc63a8009009231bc4a5866f055e167c4968c3f062e0e2456783f7007a19a463680e503e231cc28081a5177e0104312873d154a0a84536871d0d0203f44a181af0ae2228c01f402f8896016c01a812d0d5e17641408597050a260c0e38675005d014e33782af009200240568213023202245e581b300a5022663a892d18de2f640b48317071100de0248009003e00f4637866918da039463a894b0cde0abc6398501125a40642659041034a00dc02083f10292030c14086af014a2bb44ef8911033615fc567803f18e631bc5df8088818700f4637866918da0124072803700820fc40a08c7318ea050c51281490a02252c33781a5177e030c0088c75139e28940248c6f0cd238bc18c80d30012007c83f901901e6132c82090031e5612e47e3826d025a17642cb88590bd6067411d8983032a423a061c6a3128606bc567803f011203cc0088c6f18ea0124004801f0cd238bc18c80d3139e41fc80c84cb2082400c79584b91f8e04b42ec859710b217ac0ce823b1306065484740a5809231bc3348e2f0632002400880f320063cac6398eb1007a0f6c2d880c30d3502263c683b4806f00440248009003e31bc3348e2f0632034c6398c75139e41fc4969019129603cc2659041177e400c79584b91f8e112c18e805b006a19d409686af005e17641408597050a17ac0ce823b13060654847403598de19a471783190012) (q (ReplayFast.packedGroup 6 0x56c12780630b3a0e9c1fc83e9002a24644888917005a00c40da804501c20dec12382f509be00ec1a583670079005600f800718e6003c637806307d20fe41d385bb02b61674071824f0afa07a455689ff04260ccc00286170dda29e4396802d006206d4022837b048e0bd401d88cf069600f41c081fb06cd003e22e80150996406400c80070012084c03a90031e563bac63a8eb103e631bc3348e2f063211bc2d8869b0d5e3f1c0058fb3072e12e42ec8597178a0c94007894b208219bc1408283003606cc5cc80f91e0205dc39089fd00f6008413f85af0f3225f4051885b1682246427040218f0205ac84785ed0271006e03180068033006400d8021003231cc19985bb18de233c5db800701c6084c2be815b00c6281c1d28111004707a431f862903a21682010c5bb06661cc4003800501c632ac20a84230042006c00c40218426065c2be815b00c6167404a83a719060114018829500ba064a00dcc6f18e601e463985fb03e203ec63740198666001c00285bb18e6038c636849701ca006c05d843316c619b421187310031006e636843901c6039419985bb00722ec4219866d08461cc400cc5bb000e065c63681570872038c072801b092e001400c401d922e2b2405780b3019e020a00dc213000d0066641804d0296019c0d6816f056d00560c5800798de31c461e800718e6008c638801b000e31cc6368019074a0e9c19985bb01c6039421c81c50f1a00844638117003a24cc0198297176e0ce45cc898b0daa203c2c3826111321ed4012812b0e5a2d4c06e88f3002a055200ecc73115e008400d8c6d01c6007401c83330cda16ec21c80e5022e07146398a9518e21e3446380270fe61fdc157869d0082032c08586d90276293405f89070069009e153858716da182c182402398e21a3c44e80a6803b31c463988c7044222bc63940198b76038c63988c716c600e45b58084800f16ec00e85bb00360ccc0148c710f1a31cc46381b3000e1a3c04d8649094e2cf40118be518e6006425384f30872009c0548041007d009e0488525027e2cfc5a9402381de234c0b281a7055e1c4c054400798e2001c2dd801b066631cc463800501c631b421c80270072008c0dc88f901520a9402081f508fa00fa011c027003631c4636843918e62a5401081f1007216ec1998007022e06cc2938c7308d2008c01c81b100c9008e15b81bd036a06440d58b150c6217f402082af06c6022c16984bd009100760118039003a0212013c5bb00360ccc638800718da10e408b81b300522e646398a950042231c00280e30cda00dc0d881f1005e00d405f803b09120a3c08382a501fe06e40be8027011100de00d8c6d0b760ccc21c82b7037a06d40f88c73152a31c44638b15007e010434e402998e62a5400d8527066631c4071803303e2016c02080eb00460adc0da81bb154a2c5426081fd0d5a0d8a011c01b01c6008c014402798e2204c1ac813d0b29008e639809b18e21a3c00d83330b76231c071879b00be008c2dd82150109008e011801b01c610fc5b1402388620a8407385b300aa01bc0b081670c321d5434986ab03960ab42bd899e8043006c1998c7318e2231c2dd80e307320724636868f0f3610c401083990b7630fc091402181360a840d380e6803731d46398c71118e16ec0718bc5003601d410a892d18e230f4074805f09e631b436a870b0cbe0dac0d984d4803731d400084cb200640647588c7109e638bc10d80091dd63cac18c81d30b2e034c02185b101c631b40728bc5125a30f46398a950f1a3f1c46385bb011e1a6c02790410d5e41fc12482810c7207fc36a8625003631d450089470199006e374870b02120d6c15f82af019224442bf89c10bd625dc74f80590182423c59a86bf0d462e643d883f7003500766398c71118e2daa002c0050b7631cc637802318ea15f44968bc503d2014c00e815d18e2231c3c6811b06b62d4c50082fe803b008c6378c7518e6423c02b801d00420144512907f006e410426586471e56008c0048eeb1d6207cc22e80271d3e07645fe846f0b623f1c0258e2f00b22c640e98c750002400c296820910b217a4109901900ea1abc140810c80af31c454a879e80a7008c6378c75016202bc30e80528097008c3348c6e804715f4028845d0242012c03f804b18de31cc01188c7176e079a011c04b18de008c5db84708047014483f8037208216ec07190190996015c0e490031e563ac474f81d917fa0c3c5ff8fb3072e0f6c2d883490b2e21645b181b3009631bc2858c730c8e001403881c92006038c01b8b63074a06cc2dd8bff1f660ccc21c80e5022e19b474f81d917fa31bc285901918e63ac4820800500463cac03b806918de31cc46782a716aa1cb2034ce2f15ca15143908fc90c1622bc08a810b021e0fc40338b99056e087c17389e7036a1f540d78069029d01c603882810d5e166456f8545129e2b947e48e2f15ba01f2038c05120fe00740108a250bd6038c01b805716c60e9421c804b08ba31bc639806d176e423c17b859f0992130c08f81d5049a094c10f8071119e025a03fcc7318de31c44638bb703cd01f6467809080af012c6378c73000a31b446782a716aa1cb2025cc6f01020104025807d0c32015c0258b5518e501f66378c73119e16ec01b80e30666001407284390e4625b424081d10121012e1998c6d0872) (ReplayFast.packedGroup 4 0x1c0028c7301c6008c63684970cda262c5d1801d0032164c60d808c8033245c5648c7301c6138c02386ed09ca0abc050855d0cf2006445e80888047007c6378c73004a06cc1cc800f119e2544011800d0666001c00285bb01c6009c05a80b714fa02441fb8add0afa2f3c17a81e902c624bc278836c804f31cc00f802503660e6463788cf12a2008c00680070b76038c2be81e9179e006429240238bf62c84011402580c6001a011c1470c4606da00fc00f000e24cc031400d803e0044199800704260034007806b030231bc00285bb18e6038c22e81e900c6281c0be817f074a0adc0fb863f005622a43df82d50ff21fd401185250e3e10040558ae10c85008e6368439025d007e0088333000e084c007806b000a16ec071845d03d215f40318a07074a0adc31f802b003e001c03183a508ba084c19985bb140e31bc63980e308720f4463688cf176e008a00fc407004a31bc63988cf12a20d4c00f402598da01cc1f8401f8666003c157871f02c613c44794015800e16ec0718153056a3f247d980e907dd0046003818b001e00542c98011005a001c109801f023e2f0c0c2401f98de31cc467895115ae27fc61f83530e3d006605c876d01bd00460038c7301c600e424b8010802b003c63989ff000e007c1098333000a16ec07181e90afa))) (q (ReplayFast.packedGroup 3 0x18a41d7832d106a1efa00ac525187e30a461c811f075e085400a82a6801b001400f8c6f18e6000c0fb845d004a0e640d9800d001e0fec68984e9056100561498640800b007c0018c6f17320d62001c01920fe00941cc84cb200606cc0088eb1003e3a7c0ec8c6f0a1628ac1a2800d20820ccc80c800f000e00142dd8f2b18e6038c7758bcf02b605740f4824f024e11bc17a859d04b208f4123908f0b62000c24b837b02ee0dbc2cb8859003a38b45728493045609943578281004601ec0a980151f920abc5e28908804741fc4c185ed00da13c404c80c8803b039421c8060803300941cc81b3003e00340088c6f0666) (q (ReplayFast.packedGroup 2 0x1abc7e384b91f66002c1cb85d90b2e2f1400782810506252c337801b036624cc74f850b00b203e45728721092627f43cc807b0b5e09fc01040038afa00340128399003e00446378c73000607dc00282af08ba06cc19985bb01c62b0c55c8abf0cda31b4467801518de233c45481f7016e10040488c1515c2) (ReplayFast.packedGroup 1 0xc73013e004c0018c750002005c8204001800631d400084cb2032001c004821300ea400c7958eeb1d6207cc63786691c5e0c6423785b10d36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000a02000000024002000000000000020084000000420400000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000a02000000024002000000000000020084000000420400000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000a02000000024002000000000000020084000000420400000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [46, 53, 58, 86, 91, 101, 157, 170, 173, 205, 213, 215, 231, 235, 250] 0x400088000a02000000024002000000000000020084000000420400000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 23 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 = (z 0).1) :=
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
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j6.mp hpred)
