import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14ce92522)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x2023fc70881))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c69857)) (.fork (leaf 0x18622c41803) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x14f8ee)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021c437831) (leaf 0x122894))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15e6b5294)) (leaf 0x1722dc54839)) (.fork (leaf 0x1b617c2d84b) (leaf 0x19222424809))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f636c6985b)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3346288d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x10c145) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844e899) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x15687c)) (leaf 0x1161bf)) (.fork (leaf 0x1c61cc35863) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b22844c889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc39857) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2b45282d) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 44 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 49 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 61 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1488e0)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc21642b849) (leaf 0x6a054))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c23646a899)) (.fork (leaf 0x15626c45883) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21c434865) (leaf 0xb8569236))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1528f4)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619c32863) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e639471863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233464851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x124898))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1762b45582b) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1656c3298)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1ba1742d84d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a224447889) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3446788f)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x63e)) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1d239c63867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea35469895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e22c456831) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 51 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(finish h)⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x150e9a28c)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1ae15c23817) (leaf 0x7))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19226444809) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1d234464889)) (.fork (leaf 0xd219c32849) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e2844f81f) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x173ee02a0)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023846c8a1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61cc31853) (leaf 0x123896))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1722a452889) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x161ebc296)) (leaf 0x1f22e45a899)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1da1b435865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023c4778e9)) (.fork (leaf 0x15629451883) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x18ff1862e)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xca18c22825) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c71867)) (.fork (leaf 0x1b62744d893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 45 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 55 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 50 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(prev h 63 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x15a6ad292)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe1742d84b) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2344580d) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19a32c4684d)) (.fork (leaf 0xda1ac3184b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1548f8)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619431843) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13225c4a889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d432835) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2b45582d) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1696cb29a)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x10815d) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c237c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x121812))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1ce38c53867)) (.fork (leaf 0x13a2544681d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2022043e879) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762d459833) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 48 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 52 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1468dc)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1ae17c2b847) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x13224444809) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1a232462889)) (.fork (leaf 0x1ce19c23827) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1be2844f897) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x150870)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1be17c2d81f) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x116a2b)) (.fork (leaf 0x1aa2744a893) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61d439853) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a453889) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x14b866)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1b616c2581b) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21b43582d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1181ed)) (.fork (leaf 0x14227448821) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x15787e)) (leaf 0x2023045e8b9)) (.fork (leaf 0xd219431845) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13e2744d88b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc2b837) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 45 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x157ea8290)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21642b849) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2444688b) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d21a432849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1538f6)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe61ac32863) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da39471865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e234466851)) (.fork (leaf 0xfa1d439835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x14d8ea)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16228448889) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc35867) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1de39c71867)) (.fork (leaf 0x1422744d895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b235462895)) (.fork (leaf 0x1021f42e83d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x110a1f)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 47 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x15369f28e)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x5702e))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23646b899)) (.fork (leaf 0x15623445883) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21a433829) (leaf 0xb6565234))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e26c4781f) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x176ee65ca)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842e851) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ce394718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c234467891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x14c868)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xc21742d84d) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1c23746a8cd)) (.fork (leaf 0x11718f) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b43282d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1662ac51883) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2b9)) (leaf 0x1c632c61883)) (.fork (leaf 0xda1a432845) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1762744d81b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ba354698c5)) (.fork (leaf 0x106a0b) (leaf 0x12789e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822c456891) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(inc h 46 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 56 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(start h 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14a8e4)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b61742d853) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c6585b)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da374688cd)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da394668ad)) (.fork (leaf 0x1822844f891) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1558fa)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619c31823) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1da39452865)) (.fork (leaf 0x1422644a889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da2c45688d) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x16bed029c)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xc217c2b81f) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6789f)) (.fork (leaf 0x13625c49883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de37c6788f)) (.fork (leaf 0xde19c2782f) (leaf 0xce595242))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63cc69873)) (.fork (leaf 0x10e1a5) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ce31c53867)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x20220438861) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762dc59893) (leaf 0x14be9051e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 53 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14d693524)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xee17c2b847) (leaf 0x2023f478881))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c63857)) (.fork (leaf 0x18624c41803) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c31827) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4b88f) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x16fed829e)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xbe16c2781f) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1aa2644a893) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c428831) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15eeb6294)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b616c2984b) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f636c6585b)) (.fork (leaf 0x13e2444788b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3344684d)) (.fork (leaf 0xe21b435865) (leaf 0x11e88c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x10e1ed)) (.fork (leaf 0x1822844e891) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1887092ac)) (leaf 0x2023045f8b9)) (.fork (leaf 0x101163) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1cc33857) (leaf 0x12689c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 44 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 54 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 49 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 61 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x156ea6290)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b21842c857) (leaf 0x79072))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21a432829) (leaf 0xb956b236))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239464869)) (.fork (leaf 0x17e27c4781f) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17aeee2a4)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xce19431843) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234466851)) (.fork (leaf 0xf21d439835) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x10f1ab) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x165ec4298)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1ba1742d81d) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16224446889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1a233c4784f)) (.fork (leaf 0x10616d) (leaf 0x120890))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1b432845) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba3646a895)) (.fork (leaf 0x104a07) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x10ea1b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 47 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 51 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1478de)) (leaf 0x1722dc53897)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x4e01c))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235c6a899)) (.fork (leaf 0x11e23445883) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a433865) (leaf 0xb5563234))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23a473869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1518f2)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1021842f85d) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2744a815) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e2344678c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722c454889) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1626bd296)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ba36c6689d)) (.fork (leaf 0x11018f) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1b43582d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x109147) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c629451883) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2b5)) (leaf 0x1c631461883)) (.fork (leaf 0x1ca19431825) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b62744d88b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e22c4568a9) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(inc h 50 7 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(start h 2 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x15b6af292)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xba16c2984b) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2744888d) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a23346288d)) (.fork (leaf 0xd618c2582b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844f899) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x181efc2a8)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac33863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d239452865)) (.fork (leaf 0x1722644b889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae35469853)) (.fork (leaf 0x1ea1d432835) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1622b45288d) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14e86c)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc217c2d857) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de33c6388f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ca2b452825) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de39c53867)) (.fork (leaf 0x17a2744681d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2022043c861) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62d459893) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 48 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 59 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14fe9828c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xee15c23817) (leaf 0x5))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19224444809) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1d232462889)) (.fork (leaf 0xe21a433865) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4781f) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x172ede2a0)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xbe15c2781f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023846f8a1)) (.fork (leaf 0x16a2744c895) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61dc39863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a453889) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1616bb296)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13e23c4580f) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1ac3284d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844e821) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x18bf102ae)) (leaf 0x2023045c8a1)) (.fork (leaf 0xea19431845) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc33857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 45 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 55 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 50 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 62 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1498e2)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b21e42c857) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2744688b) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1da3346588d)) (.fork (leaf 0xde1b435863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1161e9)) (.fork (leaf 0x14227c4e891) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17e6f52a6)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619431823) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ca38c62865)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ea1d439865) (leaf 0x12581a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2b45588d) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x168eca29a)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x10315d) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a22c448889) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de37c678cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1aa33462845)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13a26c4681d) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ea3746a895)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128820))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762d459893) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 52 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1546a128e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x5d03a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b235c4c859)) (.fork (leaf 0x15623c45883) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19e3346584b)) (.fork (leaf 0xf21a433829) (leaf 0x11b806))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1d239c64869)) (.fork (leaf 0x13e25c4781f) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1776e75cc)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1021842c821) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e6394718c3)) (.fork (leaf 0x16e27c4c897) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1762b4558a3) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x164ec2298)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xfa1742d84d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1c23746689d)) (.fork (leaf 0x14224447889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1be3446788f)) (.fork (leaf 0xda1942682d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c62cc51883) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2bd)) (leaf 0x1ca324628c3)) (.fork (leaf 0xea1a432825) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b627c4d893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ba35469895)) (.fork (leaf 0x1021e43a869) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1e22c456891) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 46 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 56 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 51 5 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(start h 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15deb4294)) (leaf 0x1822e45b839)) (.fork (leaf 0x1b61742d84b) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3446684d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x103145) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844f821) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1857032aa)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe61ac31843) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b22644a889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b635469853)) (.fork (leaf 0xf21dc2b837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2b45288d) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x16ced229c)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16626c49883) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x108a0f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e638c69873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1a433847) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x12622c41803) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762dc59833) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 49 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 60 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 53 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14d69328a)) (leaf 0x1e62dc59833)) (.fork (leaf 0x1ae15c29817) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be3646b857)) (.fork (leaf 0x14624c41803) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a232463889)) (.fork (leaf 0x1ce19c31847) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x16f6d729e)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16a2644a893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c436851) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x15e6b5568)) (leaf 0x1f22e45b899)) (.fork (leaf 0xb614c2581b) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b634c4d85b)) (.fork (leaf 0x10f18d) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19a3144684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11e80c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1422744c821) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1568fc)) (leaf 0x118a2f)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b22e44c889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e635469853)) (.fork (leaf 0xfe1dc39837) (leaf 0x12681c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2f45682d) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 44 7 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 54 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 49 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 61 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1566a5290)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc21642b819) (leaf 0x72064))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23646a859)) (.fork (leaf 0x1962ac45883) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21a432849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17a6ed2a4)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe619c32863) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e639c718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c234466891)) (.fork (leaf 0xf21d439865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1656c3584)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xfa1742d81d) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ba3546685d)) (.fork (leaf 0x14224446889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3446784f)) (.fork (leaf 0x10216d) (leaf 0x120810))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0xda19422825) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1d239c53867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x102a03) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 47 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 51 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14785e)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x87))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1922a444809) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1d236464889)) (.fork (leaf 0xd219c32829) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1be2844f81f) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x151872)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x10aa13) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2d44e895) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61cc31833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1d22a452889) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x161ebc576)) (leaf 0x1722d44c839)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x10d18f) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b43584d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x101147) (leaf 0x2023c4778d1)) (.fork (leaf 0x16629451883) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2b3)) (leaf 0x1a631461883)) (.fork (leaf 0x1ca19431845) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1762744d88b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xee19c2b837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822c4568a9) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(prev h 50 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(start h 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x15aeae292)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b617c2e85b) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2744888d) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da344668c5)) (.fork (leaf 0xde1ac3184b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14227c4e821) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1816fb2a8)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619431823) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3a472865)) (.fork (leaf 0x1422644b889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d432835) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1696cb594)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x10915d) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13625449883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0x121892))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ce33c648c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2744a81d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2022043c871) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1e62d4598a3) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 48 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 59 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 52 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14f69728c)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x20238460881))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be35c4b857)) (.fork (leaf 0x15224444809) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b232462889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c728c9)) (.fork (leaf 0x17e2844f88f) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1508f0)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe17c2b84f) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023846f8d9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1cc31833) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a453889) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x160eba296)) (leaf 0x1822e45a899)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e27c4788b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b435865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844e821) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1578fe)) (leaf 0x2023045e8a1)) (.fork (leaf 0xd219431825) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de3a4738e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 45 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 50 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x149862)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf21642b819) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23646a859)) (.fork (leaf 0x15a2744688b) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1da374668cb)) (.fork (leaf 0x1d21a432829) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1101e9)) (.fork (leaf 0x14227c4e899) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x17def42a6)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619431843) (leaf 0x20238440861))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea39471865)) (.fork (leaf 0x16e27c4b817) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc32835) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1686c929a)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x10215d) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1a228448889) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19e32c6384f)) (.fork (leaf 0xde1ac3384f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca19422825) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1422744d88d) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ea3646a895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1762d4598a3) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 52 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x153ea028e)) (leaf 0x17e2dc53837)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x5b036))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23646b899)) (.fork (leaf 0x13623c45883) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e3346588b)) (.fork (leaf 0xf21a433849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23a473869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1776e72a2)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1021842e821) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ce39471863)) (.fork (leaf 0x16e2644b893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x14c8e8)) (leaf 0x17a2ec598ab)) (.fork (leaf 0xc21742d81d) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c23746a89d)) (.fork (leaf 0x12223c46889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1b43282d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c62ac51883) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2bb)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1b434865) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17627c4d893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822c456831) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 46 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 56 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(start h 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15d6b3294)) (leaf 0x1822e45b899)) (.fork (leaf 0xba16c2581b) (leaf 0x12222408809))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15a2744680d) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da3446688d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x102145) (leaf 0x1da3946686d)) (.fork (leaf 0x1c22844f891) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x184f022aa)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xe619c31823) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x104139) (leaf 0x1ea394628a5)) (.fork (leaf 0x1722644a889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc33857) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1da2c45682d) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x16c6d129c)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xc217c2781f) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a625c49883) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de33c4784f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xced96242))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1171a5) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x20220438841) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 49 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 60 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 53 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14685c)) (leaf 0x1e62ec59893)) (.fork (leaf 0xbe15c23817) (leaf 0x2023e478881))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c4b857)) (.fork (leaf 0x18628c41803) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17e2844f897) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1706d929e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1151df)) (.fork (leaf 0x16a2744a893) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61d439863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15229c52889) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x15eeb656a)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1b616c2981b) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e2444788b) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b43584d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x10f1ed)) (.fork (leaf 0x1c22844e891) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x188f0a2ac)) (leaf 0x2023045f8a1)) (.fork (leaf 0x10a163) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e2744d893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 45 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 54 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 49 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 61 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1576a7290)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf21642b849) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b235464859)) (.fork (leaf 0x13a2444688b) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b633c6584b)) (.fork (leaf 0x1d21e434865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239454869)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x153876)) (leaf 0x17a2d45689d)) (.fork (leaf 0xce19431823) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e639c71863)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d439865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1161ab) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x165ec4586)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xc21742681d) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a224446889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be33c658c7)) (.fork (leaf 0xe21bc3582f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ca334648c5)) (.fork (leaf 0xea19422825) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021f43a85d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10f1fb)) (.fork (leaf 0x16e2d459893) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 47 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 51 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x152e9e28e)) (leaf 0x17e2dc53897)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x5602c))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235c6a859)) (.fork (leaf 0x13623445883) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x19e334658c3)) (.fork (leaf 0xe21a433849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x176ee62a2)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842e859) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce394718c3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d22c454889) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1626bd578)) (leaf 0x10e1b9)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x11518f) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a233c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4768e9)) (.fork (leaf 0x15629c51883) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2b7)) (leaf 0x1a632c61883)) (.fork (leaf 0xea1b434865) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1de3a473867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235469895)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x104151) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622b454831) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 46 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 56 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 50 7 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(start h 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14a864)) (leaf 0x1722dc5a839)) (.fork (leaf 0xba16c2981b) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19a2b44888d) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a23346284d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844f899) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x15587a)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xd619c31843) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b22644b889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21dc39857) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14e8ec)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xc217c2d81f) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a625449883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x19e31c4784f)) (.fork (leaf 0x1de1bc3582f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f63cc71873)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee39c63867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2022043c841) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1762dc598a3) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15069928c)) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x85))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15226444809) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b234464889)) (.fork (leaf 0xf21a433865) (leaf 0x11a804))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d239c72869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1736df2a0)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2744c895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61dc39833) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1622a452889) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1616bb574)) (leaf 0x1722d454839)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1ac3282d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de39c6786f)) (.fork (leaf 0x14e29451883) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x18c7112ae)) (leaf 0x202304588a1)) (.fork (leaf 0x1ca1d432863) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239c718a7)) (.fork (leaf 0x1762744d893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023e47a8d9)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 45 6 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 55 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(prev h 50 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 62 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x159eac292)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b21642b819) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44688b) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3346584d)) (.fork (leaf 0xde1b43584b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1822844f89d) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x154878)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c61ac32863) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x10d197) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ea1d439835) (leaf 0x12589a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2b45588d) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x168eca592)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x10615d) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x340580a012223846010) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce324638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ce38c63867)) (.fork (leaf 0x17a2744a88d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea35462895)) (.fork (leaf 0x2022043f879) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 48 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 52 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x148860)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x6704e))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19623c45883) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21a432829) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d239c54869)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x152874)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124818))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x164ec2582)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xba16c2681d) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16224447889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b42682d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2bf)) (leaf 0x1aa334628c3)) (.fork (leaf 0xea1b432845) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239c638a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e434839) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622b448831) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 51 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(start h 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x15deb4566)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b617c2d853) (leaf 0x15222414809))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b634c6585b)) (.fork (leaf 0x19a2b44680d) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a23344684d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x105145) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844e899) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x185703604)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xe61ac31823) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1722844c889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc39867) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2b45282d) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x14f86e)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xfe17c2d857) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a626c49883) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c437869) (leaf 0x122814))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be3646b8d3)) (.fork (leaf 0x14622c41803) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x2023fc78881)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(prev h 49 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 60 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe3e4748b0b15810e364d789b304fd0e2e2ca838987c60f8413e438788be30521c2c983183d075e61089f303ae27da1c1c3bf078a0a0a1c0d0d121c10c861908f2686ff0c84792437d86423c8a1bdc3211e410de61908f1e857b0af471d4377857a38e21bac2bd1c6d0dce15e8e3486e30af471942c3858638b21b7c2c31c550db61618e2886d70b0c713436985863892170c2e11c1d0d9e1708e0c86cb0b84705436385c238221b0c2e11c0d0d7e0058dfe86bb0c546d4435b862a369a1acc3151b490d5e18a8da286ab0b946c342fb85f635da1a9c2fb1ae90c1e1838d68862f0c1c6b342cf9ab20c5c1678d4a86a30c5c6a3434f982619421a5cc130c9d0d1e607864086832ef447e8afa867b02a419dc48d025d0ce64dc89c30902112a19bc3dd04f90cd64738b0b15850cbe4738b0b12290c9e144868b13761a02192cf391e760c8e47f834f183d0c8678d80011e390c7e4d189a718610c760f98c18804f04bc01381348613305c3e68cbb0f950be66bf8d8105e31a5461042e19c060a2c70242c39c42388c0c3cc19030e1e1460d42c19c2231c470942bf9c7a38fc0dcc1b918310af671782ad1c61039e36c80e7183904966f78ded1b8631a46e240f9824a3762005c00b1bd23764093800b061e0c546f480f91b3236a46dd800b062a0b946f480f91bd637446e98dc31b8a36dc6d3831d1b2d049e6d68c671b5d03e66ec8d8f18ae3642005c31f01f20c546d5830f1b3a0c246c682fb1afa049c15f82c105860b8415e800b21be4374686400b8016346a15ec2bd1a510b861788d3285870b846a042c18586354215fc2bf1ac1049e17c8d6e81f30c5418782e505f60c1c6df8dc11b5a36bc6d48d991b36363c6c48d771ad2049c16782c11a92352c6a28d3901f234da093cd59024e354a18fc315061e0b946ea8dd71b86371418d8dbb1b52366c18ecd871afe31446c0431b9b8a370c6d68c611b5d0c5e18b8d35050e34da18bc2c11a710c566cf828d1b410c3e17283091b150b96187831505ca0b3c1608d5b1aba35546a48d4b1a8a34e40798d36862b0c1c6b5430f85f635e2184c309060e0be46b6430985f635ea183cd630006359217dcd71051235ca17cc2bf05ca357a15fc2c3057e353a161c2e1058634fa170c2f105c234c2178c2f105f2437486d8d0a85f3002c68c42f1857a349a172c2bf059e353215fc2c3057e34f2161c2e1058634ba170c2e105ca436c86c8d0885cb002c68b42e1857a3492167c2bf058234ea15fc2c3057e34b2161c2c3059e436486b8d06859f002c68a42c3857a348a160c2bf1a560b0416190d521a6340a161c00b1a210b0615e8d1e857f0afc16090d721aa3412160c00b1a250afe69082bd98223472005cc0d1a1d00260048cb900150aee0048cb700150ae60048cb500150ace0048cb300150abe0048cab0015001e0048c95001500160028c41000d0ab60028c3f000d0a360028c3d000d000e0028c3b000d00060008c3900050a2e0008c3700050a260008c3500050a1e0008c3300050a166098c0f18590a0e6088c0d185509fe6078c13185109f66068c11184d09ee0058c09001109e60058c07001109ae0058c05001109a60058c030011099e0058c010011098e0058bff001109860058bfd0011094e5fc800a848b2fdc005423997e2002a11bcbef001508b65f6800a84572d6c005421f96aa002a10ccb530015082e548800a83e32a2c00541e39226001a0efc911000d0776487800683b3243400341d79216001a0e1c909000d07064828006837f240400341b391ae000a0d5c8cf00150676465800a8337231c0054199918a002a0cbc799000d06563cb800683271e5400341918f26001a0c7c791000d06363c7800683171e2c00341898f12001a0c1c787000d05f63ae800282f71d6c00141778ea6000a0bac751000505be3a7800282d31b0c00341638d82001a0afc6bd000d057635d800682b71ae400341598d6e001a0abc6b5000d0556359800682a71ac4003414b8cfa000a0a3c675000504b63388002823719ac00341178cd2001a089c667000d043e3318006821b1984003410b8cbe001a084c65d000d041632d80068203187c00140fd8c3a000a07dc619000503e630b800281e7185400140f1800e184c00240ed800e184400240d9800e183c00240d3800e183400240cf800e182c00240c1800e182400240bf8006181c00040bd8006181400040bb8006180c00040b98006180400040b7800617fc00040b5800617f400040b3801217e400540b18bce0022057c583001102b62c08008813b126c004409b8932002204cc4970011023624a800881130d94002408786c20012042c35f0009020e1ad800481030d64002407f86ae001203ec323000101ee18f800080f30c7400040778636000203ac317001101ce0c9800480e30644002406f831e0012036c18d000901ae060800480b302fc0024055817a0012029c0bb0009014605b8004809f02cc002404d81620012025c0af0009010e0438000807f020c000402d80fe0002015c079000900a60398004804f01b4002402580520002011c027000100860028025000d007e0028023000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xd4c18b858106a2350c6238d448be7175460a8dc51b92033418341279b8637240938306819b36b40668dae8be3088418082d0839b073460b45ef81c6037c13e45e9982a226c34983d68bcf1194527844e8bcb30640da817f0639178e5f0844a8bc30c2c030812e8bbf12b413e45dd944228a461845818b02355a1acc3591bc115be2b790a48bb715bc85145d586b2378a15fc2bf1b0515a62b48d92851f306c054830b051d174e61088eb14c627ca2e7cc2108ca23ac4fd45cd9f1a0f1c7c745cb9d8620dc76245bf9fbe285c7f045bb9d8620f476245b585f2124439381308b6325444a78b390c7a305c0248c148b5b009c141458f9e020be477f45859da23b4c7618ec51d6e324475745839f1a26447c74575944630c22a8c82118350f3e2258c5f08a90ede2ba8b4f183d0d7e2b6853686ab0fbc2a882848637039416841fb83f6306218aca13141e30c2189c573034a150a187c62f12910be61898c188487307416e82c68483090c120827c85cb06b416342e182e609c2161c10f0236251a160c3b7183d0af6143862482e705cc3ba8c168273306c3c088311049048e4dd89b704fd03e60998c55027103be7c683cf1f1d002e1608583057a0b0c17d8e1f05c20d5417c800b05ca0c3c18a8dff1bda38046d6831b01f236bc6d68def1bda35fc6c080ef0dd2305207ccd871b3603e46d68ded0246363a07ccda91b2e369c6de8dd101f2379217cc2f91b6e0d7c0928dcc86ab0d7c09283551ba2379c0058e008b0706c472442c19cba396c2c18e4b058239322c1c2fb1c360dbc1bb83678362391a17dc3670b060d646f382fb06aa374a2c1cdfd06b237846ec8dfb1bde31ac6f6435985f6373c6e6831b060f0b3c6d942fb859e0be46dc42cf86b2160c2c282fb060e16041674585857e36122c1c5691b2916066a980691aa915fe78680071e1d15f67a380051e9115ee80a8491202515de83b8b3b20e915be85085af213d0d7686082bb21850d6e864800921950d5617c8dbd06ba15a41878d9885f30d6c17c82bf06a90be62b48d96857f35fc17c8c15012a36020d8ce3d036238f415f8c1d0f4238fa0d8cc17036238fa147c28f183515a66c780ab1b21158e6f68def0e921d0c142455d92c6256458241f78c561be20f9c92114aa18b44a4406f983207cc03781f68ab30d24194455191ca254229aca5f14b230c2299c83310620fba230c9930a6500d660a8461006a0f5a299c999050914c6364862b0c4914be38383d68a4f2b0c6748ac48a4b27c461045239836141c290c0a105050f667ef8fe11456308219bc3d9066d0a6614c8c1a81071054041841a8a3f1f2460b41b983721e8460e451d8e5a0a1228dc5470aa630ba28cc557035214e228bc6ff1829145660b81a5182e05ac10081d2844b0894045406980d23062289c4bf097a09f2288c5490aaa30ba287c9a113560a12286cc2111d6293c4dc8b990a11142e61089f719d227e2284c9f31841141e147829500e2140e15082828a031d143a38c3089fb2c345848b0716160a1439f8741186113ee82c8b0f20b513e65138a2d050909c61388c4f04e913de5358a771861111e2e4844689eb1d2c3a68c3089e71a2437c44f19832307c24d857308920ecc0f9808100de0a0a1ffc9d107fd13be60e879d100a221a276c7f90fee139e48f827e89cb429c2eb90a889c720fc41c8c3089bf307445987fb1115136e44f8886882f30641fc8577076b31d40fc4037908630c201ac68f184100ce1f7894a80630ed460f40299cf23a3a012cec3054a3b12011c033182e2ce460c84810052008c24d80250062305401b80350902105c26d44dd94f2292a26dc4450905133e3c184ce89b312d42b5853689af27ec6104147828e05dc13f44d5896a13462b68536858f0b1c60e44cf977e0fc4266caff19da2c0a236c46d182d132e3b4875e899314dc656853a898f4224159908a898b416482d8b1d163e0a12261c28511ca27ea260cc53026512ee7d88fc6895f407c1579020893342ac24c44a787b6112a252c4b50b29128e4158c1a893b307436b8be11115126e60f85730769110622090b489331104859449796122c1c618449597722ec461844938b3e32242ca42c9983a0b2464382c48913305444f86cb0df5120e4758c2088f320c4415447397ba2ee445c8bfa831b305c3e4818d0f8d11c657e8d01160111b60c9818f0f8911ae363868088d31dbc1424453844e166a224cc190ae60fda223c2270b4111164a48cf1128d110e50d8c30888342bc15c90b0887f201c402827e887b2224671888e8877305444f86cb0df110de653844c886b307411d82c483fb07f460c443193162634618441794d229542274403844e100a209ca611841078e0f182848813307c4bf8cf112f9101e60a889f07f910164758b99157d02ce23480b30ac10f2e1e58c20880716ac2ce42c5858a3072200cc1b0ff62efc41043ff939e09fa1dcc3b9183d0ff660a8a550dae1be20c2cc19030a15b418e43fb8f0609fa1fccb4f07ef07dc60c43f3930233b44c243f195462a9413f43ef931e262414243ed8c6e263c4a643d78dfa30521eac4b507a7171c2ca43d18b962f2c60d43b194220ec21e6c3e707d209f21e5c1d713ee0ec650a8284875f1c0460a43ad81460a3a1d2c6970d26305408f83a1827a04fc141439b991e20321c8c5c90b29) (ReplayFast.packedGroup 6 0x177a38cc03901aa068c30347179166306a38ac5c90b2a08fe11f823d04f91c4e2d582330b2d1c4617c82ff06b11c3e45888930c410bd616e82f50c411c360bf860c8e13072c63c81cc8e0f0754380c201040a0a0a37fc48108ad1bf617f82dd03420b42112c0a70122089226fc2eb05ae137a01dc03b0df706ec30346f98db617b237bca6318411bd654e8a9f04fd1bce218883907dd1bb647b86308dd73fbc7e98fb51f7d1ba66108a4f0a110dee817900b06f51b867f28ff68ceb3eec7ea46739f763f3a338cf931f510c961928f7c8cdf3d9c7be457f9ece3e0a2bec57f0af919b67648ede8aef15dc759466b9d3a3aca334ce9d1d710dc61b88e8e836306c473546579ca239aa2c7c1b11cc90de67288e6486d70d4c33a8f9486a70c942c78f7e864b0c941a9836b06f23cc2192c3251ed10d4e32b83530ce63bda32bc6550ce23b8232ac5d90cde3b2a2ecc5770cda3ad22bbc5770cd63a7a2bbc3710cd23a422b7c001183e23e44c3893311b50dc61b483711cf50da60d883691ccd06c61b081b11ca500be1438063005d133e05d80b7099d0e06544865686df2fa432a433f8bb20cfa167c2cf06dd0c5e1678ddd062e15dc6fa4361859e0d841c08dde898f131c2b7467b898e19ea33bc6770cf51b6682b90668d8f415c83246c5a0aa4192361d035208d1b0681a90448d7f400c1bf46bd9fba3fca35dcfdb1fe51ae67ee8ff08d6f3f6c7f846b59f623f22359cf891f3d1ac67c58f9e8d5f3e2c7d046ad86ea3dca190ceeb06411aae77683208d2f3b0476a46959d7e3b52340cec11dad19fe74b8ea88017002c743437780163a121b7cddd06c10b3e1b782cf1b690dbe6d88dca86b742dc1ad4367a16e42f2066c0cd1cdd0d460668e6c801703340058e7085f70d4472a40cd8cfe0d9c1bb836f019a0bec70e467f86a2396233ec3511cad0d6e85d835a888342b4220456fa13a15ba33dd09b0add176e84c85da8cf3425c2ed44c7a0e6131a33bd071098d160683785808af741b42c04569a0d615a21bfd01106fd0df6807837c895f4034257857b203112be25790248ceb3dec2c7c3251ec90dd679b837486e73cd41b9436d9e660db22becf2f06d50c961bc858f0afa3cb41928f3c8afb15f47a5458f9eaa3d62190cefd06410d8e77d836286af3be41ab457f9dea0d4a1bcc67306f215fc779858f1e0515fe2bf8f108ce73b74338cec70cdf3ac4336ce9b0cd73a34334ce7706e3398c1b4c1b11c9d0d866f98316836315dc0d8837106d238546f88360836306c472045779bb60e066d88dc6857f351415f435d9a860afa1adc38106b60d74863435b86b6433a1c0c3810aee0d74862457786b64332263c4c7210e15dc83e44c7898e42422c0c581210a15dc83d4581898e423a2b4c569210615dc83c4569898e42321bfc37f0af640721bfc4af20510df61be857b20350df6257902686f70dec2bd901686f712bc811437586ea0dec1928f4486f715f47a943759eaa3d821b9c37306ea0c947a143758afa3d421b9cf551ebd0db61b68373064a3d021b9c57d1e9d0db67aa8f5c86d70dac1b683251e7d0db62be8f4c86d73d547ad432186420dac2c78f0a86d715fc78c436386fe0d8c2c78f0886c715fc78b435786fa0d5c2c78f0686af15fc78a435386f60d4c2c78f0486a715fc789435186a20dd40668e1906d90d460d88e44862f0c5c1b9836b06c6385a18bc1b11c850afe1ab8569057e0d4c18b83510b0118ee31d866780923052332d07f076e4202331ca9f0ed61fcc30045078a0e306a1c5c5c5071515d62e4838a82c30a2c0da817f02c10f667ef8fe107b215d2330c001124623e446d4243983a06b4121465f98422e642e7465d85121a14340408b85120244045455980021562298c289018a028c0454501850e14c2265c28b09950896144822489fb2c1c584850109f913ce1578a21152511ce60a86cf09e511ae144846a80130024239465b85f222fa1f2c3e507210cbe002832e8cb31b943f683268ca7107c62a84188597305437d8cc5075d074660e82c718fe0b2a0e7cc17039e31b40e844c1898204da21ec43d1839030e14680c28ca320a460d464f904a306a322c827183519064118c1a8c7f1f3c60b46318002236a159c2b316bd0ae615c8bd28c4f001448a45eb92fa307a15dc2bb0bd5189637c8c148c471bec60a46219116307230fc8871839187614686c48c3727e4610461993ea3082194c0010651185e4fb8c208c2b0abc54943f387e6307a309c987183d18464c28c1e8c1f260460f460d8516058224fc2af093d182e156879a8c130a24045411f823e305208cc1191829047608e8c148c0f0a1c01741f983f230620fac1f5183107560ea8c168c0b073c60b41cb8396305a301c1d1182d074e0e98c168c030a2c3af42938526306a14ac29518350a461488c1a8633001c18c4297852e306a2ffc7cb182d17f63e28c168bf71f3460b45f98f8e305a2fbc2bb17e90eee1dd8c1e87670ecc60f45f580122fea2f9c88d18390b361668c1c8bdb0a2434045d5911e30721b2c88918390d664428c1c860f00242f64127967216bc55f4049809218fc60b40cd86ca03346fb8def1bda049c0668df7024a37b46f78df90e6637646ee8dc9060e36b40738dae824f051460a40cd8baa0d646ec81270be6175406683071b9636c41ab8569057e))) (q (ReplayFast.packedGroup 6 0x21561568284902b032c0728c1501ce1752332cc21118618621aec66510aa22347ce8faf1f2e205217dc35d1cc2306460b8e4d11120bec7348e7c9007199440146bf90aa1afa1bdc88d10aa0dea2b4c6650ad112be42a84ae8cfb0d7433e457d906e15f21b6c83706d90dce41b83728d5b20dc356435186ba0d4215fc35d05f506c615f835d036103361ae80cc86a70d7441b82bf06a50c9615f835d106e0c922bbc35d057e15da2ecc35d057e17621b5c2bf06ba20dc1b58fa88b1f0afc1ae858e8cab0afc1ae86551dbd0da61ae82bf06d10d861ae82bf06c104961ae82bf024919fe005867e8cef199433b44c78cca131a33dc6650cf5160633285808af719942bd46c3911a1b0a360c88d0d810df642a837c86ff2154802837e923b22348184915911a40ca489c6cf0da609fa476c8ed1841244660a813f0082047a429c0251da1213e429884f0509243e142873911e62c02486cb4f0a6d242e47c885c8c2f18646728616921326fc4e0827e830315b40c0831c8c7f305c31f8cd50a3d241e0fa8c8103f924162b981bb0a6d231652888c488573b0c15a8ec48847108c2158c2e88a7172422947339bde1ccc6f649038e722a54266427782e61dcc13b4901952a1ce456248ff983a06dc17f82cc914f23a414243c3914e17e21b8c2bf06ba39841b843c187820f0c61748f7924a23c65398a4a823b02542844119982a0464627811c91b717347c088d99ec63daa167c8b30ff20b3a469c917123609fa115c21f04562c0a0e8c0d705b2074221bc45f086e113a1bbc49114f20eca005c35d06ee236472f88d711a6002a46cc3510015235e4448e4a911b40ac54d902c86bb38440b98e12857f0afc4468c150c7a0d7241bc837184123565348c1491a70bec06646dd8dba1a8c2f648d182e20732467cb7d16e22bea04ccc210d2228b4292405b80b6008c303408d8132023420d48cd9bde05146f6485b949e216a031c063119700e430341df850a1d4447381df12a1232660a872d0c6a1f2c6618622918f1cbc3988c308f971f2c60a48c58d261422461ccc509ad22fe4a789510c7a2cec0e6446b8d4611aa45ecc1d036e0b2618182c88387252c0e18948917700f430348b78b6e1cde2d185a08e6b1cdc39a8c30915706b4454c54f0a71228e23e83ce90a30fbc42848159f5a3f147eb881491430fbc14288e712a121364268950905b1aa4416489587920a0a448c545185d084673982111ce9223e76188411d890c5e7e98fe8859f1a8c2a84125859e049418b488d86ba012415f488b9ed63e023ebce730fae39d2444ce73041239d2443cfdf085e3f82442c0a9025d220e47a828490ff02ac2a8487d86ce0d6a43dce991d4121e62d585a0908b3b0c4228ec489f33f7c27c8fe090eb05a40ae861690e319140c5855090db135c0af850890bb237c318485b91da044a307cc1f0c1e33ac1c248578c92183a42ad0070dee402241bcf2911da3caa40ac6bd0dd61afc7ff86c106fa2052417c82f106d2146142835511ca213665f894e90931dc45868abc8f2f306c418879684731a2c13f419d833a08e46184843850a0ec44788a0c907f06e460b483d860604ba41bc835186120ae7e188299fae3fb2413cfed1ffd2096144827c9047307418181b7058915ae2b585409043019438c4435860210d240ccc1f07de0a144788612902b1b1481988032082202e8289060901312141e748038cee15ec220867906ce12641ad47f590660a123f9c305185d1fa67508eb68fc3252c672894c8fbb1a2c2f647db8d42172460d47d98d2227f23eac00104fd1f4655f8191158d1f3e31482bc8f9b23ac089c94902262542261cc2107960ec434884c28f9718d439685168f93153c29c47c78a9e0c4a3e2cc2111d62eb428447c38c722ce44a447c1982a298431c8c150d26229c31247bf836e14da3dec1b70ae614da3dcc0e5060604d23dbcc210d221d6208dc11b0226188a3dac7390ea11ece34e8c1a870f30845d685d2806b0e1c22f872b00691eb62ca85c918351e8606880d504f91e6e1db853a89d30edc2b985ea89a7134c274859e8f330a4c63a82948f2f1e0432846fd84761bf23cacc170c0a31bc0ea44d1834a13423c9c8e915791e462e484928de70fbc41f86f28a5f3054344852f08d51e3e5cc85af044e166a3c6c35919b618823c5c62d05791e2660d829f02f20a623c3c1a904f91e1660a84fd0e7218cc165477d8902032c22b477b85fe0b423bcc4d518311dde3cf879d04fd1dd631782bc844b0f7406882248ec705940cf860c8543306c15080a105251d86610868b175a1d623afc6e3182a226c395868d14aa0f5a37fc5ef0dfd1d765d688eb15811d6e3ce84ca8eb3308447586e88eaf3054347872b07ad1d563718c1514a21a3c395889f07ad11e660d878108f11d4e14283ef11e6184a3a8cac7158a239c3b8828483b32b140ec8abe8e9f293452984968e9b2a5c54c827e8e9723843184747836e069460b8899037217523a2c54d0e391a7634e873f90661cf62518cd90c891c7e54b871e8dfb035c37e473b85b2035c11082d08e732c2c58682848d331a6432e4727836e069460b81b909b51986470866085e30bc460a43f785f20bfc3104045982e081402281ce8533306c14b8c5905310ed660c83b507ed1c8606a803a8e3f238c330471d8a7232042a045df8956) (q (ReplayFast.packedGroup 6 0x2954525485590aa0a0a577c34306512bb62ef854d0a852bae20d841909220c8c30944ed81c6018430341d9924213b20cbc1d9032e0a1229ec54f0a791dee16b877a95d318e460b4ae7982a298431c862495cb15cc2644ae3846a0f8c052808a95c33fb437585bf1f9521ee76885850b9621ea56fc5c90f06306a3f0c3ef06aa18dc3f049e582be27a44f281dc8b8f0f442e38afc95bb2cec2a6852695a7155c0d6853890fb2b4c67e887c8fbf39cc3ef8e7493373e344cd8f8e95b700947664ad99676153455e4ad78b520aea569c9eb13d22af243ec9eb13d22afa36ccafb19fa2bf21bdcaad209219a47668ee306ae3dac7c08f971f5a3efc7e98fe913e20dd482886d90cd619b42be866f0ce219cc1bd903f209a418c2bd84c7088221f424c85db0ad2417427d48959f1a3e3c07788948ad72e6449844d98ad631f426c43cb87963082568c005050904860498120930b2f8421f8930879726141e54a87984228445434acf97c2250a566c2a3053a30ba565cf8d0a1e3e3a2bccc1f0af2019c1d946018f06180255dc299053e148a55ccc1514fa32ec3ab4ab78152120420a4ab58e8213ca556cef105d63bba066c0cd1cc239a2554cfa507be3e8a193c6d1064d2a9e3b988eb154b2af4550ccfd157d1e4e5d6883310621ce43c98284953b045c1424a93982e012417381d493eb115c231845b185d15ae25a856a80c706bc03146df9582339c56246db8db61b7c13f45ed983e019c24283b28187081c1018c2e80a71a242f6405180a2014c4fa80c29523393432b8c171cfa39fc4448e5f06f12a3e5e285f4886b10d460e4a8d9792171457d4a8b91be048c318477b84421dea50ccfe91fd616fc7e58672888728642214a8989fa0b2a543c8e90cc91936326864b07652a16326864b00610ace22e8c2e845708ac1594a7d982a1a3c3958516914f2e6439c890112ce1dbc4534a07983a039445e491d9d860ac476242c7983a0b1c63182cc922b22cc1ac46978b562762340c6970d023b0c7628ebb1d5e324475648ad949e26e4525415b8c46056c312483785b21b0e11782d08d83004400b8337069211f420a469d983e306c34e83f307de1bcc3c0865115d62b9420445ad866e120404185ac86ff0dfc361436d86fe1b021abc35706d90d461a88e80819b033474146c3922a1b0a1bac91520850bbe1778fe51ff90dce1b9883706ea3dd2257c3731ee10df61b98f6e85df12bc48e40eba0020df2074c0e901d50bae1758c1705de22b460a47538ea6307a278c02b09e123be0678a0691bb23bc46e4a2f85b2035c0db877a921729845174063818e018a3f8c917121506060da81808ef306e43bc47ad8fde1fc43f187ac8e1f1c3c60e46f98fda1a2c37c4661952e19824fbc06113ed185e30b8c20920f241c60c46838fce1a0c34d85ec859f0b3c60d478d8f1a307238fc9b70e3d29be2d78b650b350cce4768c0d06650cc64768c0d0661195e33e865693531f9c4d444b9896e12e413e4a67865209f252cc5130b2d28be3498a20944718d44a74a2191d62eb44fe4a1d8a9a14e250dcfff06f9285e5d687b4941701943034a0985b60b4c61740eb81d609f2503c7390ee22b02502c76b0c01280e58588f515fd280652d8614896312c4259827c93531a2c4d449ff890a115a073c0dd01c209f206dc0db01ce30524fdc8eb0f8527e609a8c4b026d1afe35f86c093ef031c0d188ca93eb012c027827293e7248c49289ec93e324747fd84ae8f33227c4f040558f32306a029c05300d609ca028c05100aa09ca4f7cc1507ae32ec28b49ed8ff21fdc13f49e79bde05246f649e3974e17da4f0c36519be187a4efc8b306c9209e413837c91bb1d3446e863093bb160c60f46e19f1a32947c7437b8dc20dea4edc48d00ce04da4dec9bd1841139e49084e693b3165c654859c93ab307445788970c41274e53c89d194a2292a4e7cc1703aa31240e949cd98363ab42e589cb9d6e3b321e1cc170c720f0a446cc151b8a2232462cb9f1189140e14f850288cf0f0423349c98ede2afa4e1c9c5139209fa4d4c9c90d4e17b2448cec31d8a16ec4238c308b7b152c44845859da616147568eb68583307c1608c9900610c0660d8301054616f40548294934b038430349a38c560af24ccc88f108a0a12427cc1514aa18e4311421d9d86213c762421b843608746174993814a18224c3c0c5018e09f244ecfed20c23ffc828837d093f2454820447b913a2cd42fb44678a8e146c0a1846708f6127a4c2c68f0509260e37386e504fd260604a86e892ff04bc62d813092b73074373895a92fb0c8c32949798836326420c44db983a1ddc26d495b817202d44ad8c1c92eb22cc2a8496d80ce126a4b5c0a9083524d660c89350057307c60c805f0ae600c4015844892cf2e6454a894485e3226c3498624812b0254178495b91321ddc30f49459582335456349438ff62efc5c64941945a1ce449fc00308520a0a47dc8fb0c6124f65cd8b8c926f306c14b8c53052507ee60c81f9189607ea49ac06709e124ce48f874a880f305431c840692632a545de8b8c924f04cc026812e804f249c013892f81060a0a494cc1f0b063e5a0eec951022607741424927827a027c09a460594c2308228ec72b0a3901ce0e680730c09050e0a08143185d230e02a805104d9223646683608eeb1b7c3cf864b0ee9) (ReplayFast.packedGroup 6 0x30ba620cc1f1eee160c6204bcb8b8a2f2a63dc2ad050531de2f7836a98e73b9c1b148558fc6226c310442f885e2152174c45d05d131c673e8ba498df16942d046dd8d161b7234dcf97175d0cf6185833c8cbb1a6c32e4c6d86f200a2635c233046a09f2634c04f00d625e2633c3db11452fae3c88c1a8dbb1f9c36e421b9fbe3f845f5842d084a086a3fcc7f908d531960b189fc98c318d439c4c5f9836088c62ec17f051d14a6294905a98b712042f7844a90631e0458687711062182a62cc5ef1325272e74c89ca98af092412c859a98ab08bc76c4c5380523a8a628c0290cd5313e7f48c4b9fbe3f8444388548bb71204072844a8933176c24c4855945a2152624c68f145a142a5e8cf97175e3efa1e4cf8d07923e3a413cb9917a10dee7eb882706f5311e39c8b00988b0ac4002899886af3f2c75d887b1dce0d8c1be8eb71d9a1ac47c28ee31f360d5c5d08f6b0d6a31067c0835c8a433a8c2904c3f800a158a5b4c3571d463b8c290cead139a3adc5b4441f883e106c1a28520987b3b8c1ab408f811e182261dc151185d30e61a4832890a7305444d885295af16dc2d2859a85d30ba456b4c37844e2cfa5fcc0df014a04ba405c6c5093e202c401452b85ae08bc5fc45298a5214ac14142c9983a03941644c358c6a252a57acc1d05ae2bd2619c8eb173221b2616cfc11fa63ed450c4c2b8f062812063c09f13f100ee03080c700750af636d827f0c960af2614c2fd02651c3611e870c90f3079c18c45598ab209f237cc0a912fd1a961c488788ce309fc1a9c6a50df10c9619283530ce217347b14c2788c60aea612c66f0ce1070646f88fa837f07040df84d69847285430b4c138b5e2e425f9cbff194e2fca608c7890a45303e319872d059530361ed845f0ef9302e117861e981303941b54823983a0394411439187b60e42603c51d05953016475852497fb1fe45fe4309982e2c343b78b1503120c22601c14301f110d636b843497b733645ed410f821e0f5a0f7c1ef025d3006041850697ff29a4528844c97fb1a9c0294bfb8c6a254a5fcc30306350e661cc81ce97ef0bac16b85d497eb0ec4347850a97131b5c5c44bf394d2294422746ed91c61bb25cbc693172d2fc60f381ce97df22ec303863d14c223ac4a44bed950629c424b48ff983a088447f4beb910e0a0c5f4cfdf08523f825f2c2330c1915ae4d8856a95032a042fa4bdb81a603b45e64bd589ee292a146c28d0e0124fe7ef8fe1110e24fc27c4bd3819e03645e6446b8d1211aa5e8c8eb0a112f3e4748b54950f2a1c1e542b19d860ac47624bcd8e722c1426688f30f020a12306c1650c192f2e1ed849297831e0426647378b721cda02bc02300ad2eee192867097733f7c2128fe08dab1b543168624870b307c1c28cc10c252ede19183288f17192c3c54bb18fce11aa596c47708ad15661c485588cf319e424c4aa987b6228a429c6930f822e740e644e585d60b5c30f437b89ca2aa41bd435d955213941ae437190a62cb41b8480389ca200a338caa90ce11ad655486b489772aa425d41b1965a06c2192cb2d10a60c922bbcb2d10a615da2eccb2d10a617622c7cb2d0b1d195659688530ca90da65968368824b2cb4092402990a600a233fc8530cfd002e429800b1d2e3aaa220c4e5088112662728498975f2aa47d64bab90a63a525d2c8531d252e865548fae973b298431e8624972f29843e24b958f062bea5c9c64b0bd5168e2d185b70b3d015e02b86069723167c6468596971f18941fe80db08952e2e365851d0e052e26242844a970f11345c2cc6508a92e0e24280e508951fd641887f482cf059c306403d807a13b25c0c5ef08950dae24084a686a7214c5548b2d06a619c45af836a96eb0094756417d82ee05f455f4b6f892608cc1c44b6b800e30ba5b4cecf1d3219aa5b1cb99184113862d784e111d62b1a245c48b060d2d864758b1c96bf3ddc3708f7889cb13948538bc9215113962728c1a92db3af42c243af92da307a15ac3d7197a0eba158c2b505620a0a5aec22f0d2d1c360b3870c90a73a241148e8a8ffb155c38e423198363abc75d8852845308c460e87fd0452306a5adc3db0b922c8659085949633298458c4b598b922c92519ca3f1466135a5abc49f20a1248e491892504fd2d565858ac68f0f06bc3c3466d8cda15f25a9cb0b12892d4623e841d883a316420f49cb9d42272a5a7c1cd169305cc5604b47967614ea599cc1f091a019c5994b4589521d125a1c27f138618c25a0c3eb08952cfe2e4828e9667307c2b983b2911b307c2b983b286c32cb41b0888c965b36b406d8dae95b73a8c75b8ada96570df47c24b29984229843498524964f032c2284b2589520f6c43c4b21995e166a58fc7eb0fda09fa1c1c4a90d2d0aae1c182ab07811cce610852519ea18621b0c361024a1ccc6ec4b1d9842293c26b4b1b8d52283258cc62d129d2c5e2ab853a962b2c046778b02962705cc0b88abe962306d40dd83cc85cb307416b8c1d045e0b92159c459056521562148a2710a92c3e0248047129d2be61ab8ecd1dc52bde41c860a95eb307411782c68ccf253c45f866695e7305408c811f14ae0472556c221059923164628c2086af2ab41ab457d955a15f21b1caad06c51aae55686aa86432ab41904353955a0d4a192caad06490dae556836a93a71b344e94af18d9a)))) (q (q (ReplayFast.packedGroup 6 0x2ab2627cadb01d529ae7df86eb1fa60db45d78c4f01d5174e59784f6885f2a6c60a82870c5a144c54780a5012a27e430d85d30a2e1d242cd816317922f32115c6d7149e246452584bd097e17bc1ed8a9b19c219840d288eb13da09fc4ea8783085e29dc53585af17462e9c2cd84f70862125c5e48b2f045510be4368b610eb20254547803d09da008c2d8898f085d33760b182b492ab306c60c856d182e0edc2b981a5182a2bd467086d7183e198448c8a4f11d60f6c24985d71a123374114853919a2333c4aa8d069a1330642b98c151836305c0d28af50dae307c48c8a4f1496305c1db8c190ae606942b68c1515ea2f645ef8ce107b6124c2eb86d7183e246452788eb19ba08a411a82330a72334466787e51316263c31e8cd509da09f419483230db22c143c0874d0cba0fba683c6d91a0b1e043c183ef0cba09fa66ec573182a305c0d28af519c2307c48c88eb198e27645b087590d123374681cc17034a14e2680cc1f1232293c4758a7311fa2dac61686130f020fba429c251049a214a67fc88f0ac52a2660a8a990f062f34266863519462a2227acc15131a10c427a8cfd912e0f5a668c1a50a721ff46684cfb819627fa67cc4af1f0933c602081ce90573e6c4154cef9fd603aa298c227097e144c1e68530951f12fc289838913250d767c0903706b91f6650a87d894f72f7c53d8a8e823f047c02487e50a71035e60e80d705c933ae3a6893304fd32fe2f789fe92fb0db465f442f979a1ce421785d712fa2c02672c68f10da186c2d78ce483232cec2ab854f158e2afc0c881dc99cb05a40ac86410946175c114859a96d71a3c5b54ce1973232b266ecccf0e9a279266acc1519463292668cb3b12a1279659d855709c22c344f24ccf9676155c0f94ccd8d1e28544fe41c1952e0702665c4e504dd33267bc8c1f1eda15fc7c08f630b9a1a6a621c4bb1756310a161cc150c6a0b0c28b496b8b9225aa631c27f0e9a1dac55f42cd983a06b41728c630599331e2d78b9913b100b6016851298bb306c2e4823d18b930ce0628c3291c7238c47d4bdb8fc61fd440643678b5e2e642cb435b86ce0d6a487cbdb121d33163c189228afb03a42be4cc3861602a42408c00997f03ac5d74cbb845e0b5c179c0e705e50e2e2e28b6f071527364e68c3c99733054530862d05e10b7616e81a105e532de0928378996b3e144cdcf9b175519be1ed866e87a70f341e9485584820c6a337c5c50b29087634d8855133619bc10e866c996706842954cb19ec615fa657c7f70ab132b654a8ace9867029409b4c2d978e23f436c4bfd9fb23fb2533c9f714cd2e8605489f896eb17bc2f0457f8afe1a6c42a85831ef219ba155ce990bb219b45ba81a285530aac15483c09517036406083ca8d9f1b3c5fe48dd88fa129a3c5c91f017e2a2a364c91b0d921e2a355c0b9017a23721b9c6ab06e50c8619083728d5b1aac356444186421ab21b3c44106cd1ad65d086b498572e847e24bab97423f0a1a8c351175503360668baa86c73ba41b14ba59cfe2e922ebcbc90bae306a607cc21149e21b2233c55308cd26164e3898495772aec60d4bb18dae0f6c61546db8db630725c4c0db17112bae4bc8aea8ab7156c6104827904e30825cecc0f18292d666198c208ddb26bc37646d58daa305221ac0db08692cfe59f8c1a945f2e7460a44e196761382477c22716b11f962ab8b3b11d6111236ec0d911dd08861108a2e8bb7176c60e44b393761b720cfc4b3033d157e54c87e485d3157c1744ae38d0e2ec255acb9718410ad615a8c1494b7296c55a47f7818a2b8a3bac91b0ee906060c08c188eb71fdc54c87830eb50d2e034834a95b730b4610452195b61482655c007086123c652788f09853050c6148c2e962b1e0c4ba4531812214c22e9c5af0ba525d660d86a912e920b65e3878310591dfe586877f162932a627e8615092d329e2d58596994b305427e87390d1e0ad2532c0a3025d278e60d8481015207bc2f0823e8fbb0f6c62d41ef890207ba3bdc6a70fb907be60d830b015207bc59f409781be023e04b808e8cab29944f1457d83421dea0d1c6550af900f60d1803c9947229444b84968a5314a482c44b187d212c21ccc397073112c61e684b1033d2c9e1ed8b2699430ec439c868f13f923d61d8873911ea0a1264fc43f0ad517c607285f085e30bc460a4aad983a0b5c55642cd983a0b5c11782cc95fb065457e4c438d6e3f5c35f8fed14362ebe824903709f6202a5b5ca150c3500a601486689523051407c48f591ea23a4313482b974220ac50d4317862e03aa301cbb916d60f620e9c1d31886180a17dc2fb174924565488ba490ab3e645d745db8d9622cc42a45a787b6176a0a6cdef029a37b22adc691145a185a15dc55b0b4e0aea179c30305a10aee23182f305751b6e3f186db122932764728989129d30ee6f6814f829e30ea64dc7b30f2e0a1264ccbc9177e32521abc58306ad32561ed8b208f2b1e540ea8173157d324e31a8bcc8e1b2c2c4798b04833f067c3864c91861604ba647c0a9061625fa487c0f101a603b44874b2789022c9a1bac37520a130ae06d848108950d3e034834e8fcb1f94615410f821e1892636c5b70b3124a67268c17183239844448c6c8dc32ebc3708928991b3e0434d4c8b81b6035c1ac4c8786421ab41ab4c7f9fbe3f84212c425085a) (q (ReplayFast.packedGroup 6 0x160c1f58f770ae2159c64089bb147e290c73089290a420d8c1b986b3048e12fc25e83eb182e0ba41d58c17046a00f428943ab95ae1bfc1d5845916d5091e7b1837d1f0a3e6c35a8ab7183e160c7bb8c17111239346e183610cae31c415f80cd1d4e3aec43d800b0d0214841b183730d663d8c1be8f851f361ad47e58c1514c24254475822f046a162c4298ed90a263a6461e866b1ed625f43368ec3111e21142768c57048e0fbc3334ab795ae14ac76c8c3d1ed625f412a859b17922f4c58c8563156d095660a8a611b8623ac60f8ead183639342d482550afa2ade336866b0aee3a6455b8dd896d7030c0e742dd8d0a0b7460b4685990214e212acec3111e211412c82550d092d0e4dc8b43097a12fc63b4b43990214e255bcc1f14f224644758bad156d2c66475888f108a0fbc58c894f0e9a324a594cc19190212a429c4af588b611d422846d5982a298436a4ab798361f8c60f88b314f61ecc11588490dba2cd43a6864b0d390f4660f891918361f8c1e84aaf8ffa10dc25e84bf0f411f3e31a86228c8f191c3e74aad99e62ca2544cc17183230740d082c894df3e6c35a4a6b8cda172c1554a2b855615dc2e5866c93cb307c7b185831ed63e6c35a8c40934f18d43f2497da06e3d8c2bf88bf18562b6c7eb86bd0dd625f21abcf77183e3ab460d8f6306ad25ae59d855712ab23ac4a447c989521f22468ca4314820d62465c91912b2254236ac6d5024522fe60f8f770b0630921bdcc1f1eee160c3598f851f361ad435b86bf06f5180e66985f288ef116c23b8450885b3f842168602913b2984316844490070cdc4c947d5983e3de42e68c8c8de3023c13e46e985ce2342255c4ab0a711a161f788be8cc3266400182b08b6716cc613461b848206722d8c6c51f7e200c7ec889c8047008c3308c190b621a14011861a8d0b30545308c17044e15cc60f88eb0b920f6c66384930b4221b454a871d0fca3184270437b97560dea330c4bf097a31da30dc3db09020f3a307cc1f131e183c082894e89bb0f6c26e45b1983215b42b98c1f182e069401183b7183616c460a8a610e3a1f94316861b185a061c5f28a07185a1e0c36787d518ed186e2d88573183e15b47bb83b7182a305c530871d0fca18d43fe8f631b860d847fa8cb31db2305c4448e4d0cae31c460d8ead057e03347538ebb10f631cc1be8f850b06002c34086ad0d663ed425d81ef152a174e5df8b59179907be60b88891c9a195c63884fb209242540f7892916d116c61ed8481079d15f661d8dee885f2eb421745178dba0fba27ac32311fa2ada26ec48112d510d61c38b26885f1a44611442590da077426b40d7942a1a1430b40239832008c06b82dd182d0f4653c88b30f6608aa1aecc1700722fc446542dd8fee27dc28942578dc61372115cc1f07de1d4c32483f283df3f2c83481a50ffa14e47b1854f1ed60d7206bcc190ae6307c48c8c17034a293c47580d7044e17241ed8cc70926111c41384d7152a279429c40d7982e293c0118c1901ae306c67081ef07b6124c2db811e84173fa4075411f87b615cc60f85710ace12040658c1705ce069429c89f50fca0bf4101814106322a4c12b811e83df306c60b8a4f004630642b98c1f0ada06941db83db0fee07bc527891901ae33842498bc90dae19840d288eb045208cc29c8cd114ce333c1918d0683df331c3ac86f10fca14e20cec0c905b9008e60a8ab51832008c0ce856d153612a41db8573182e069460a8435044e2ab425f83d10b920f6c3c78c1f097a24642b8856716c207bc60a81a5086a089c5568a9b097e12a41e885c907b61e3c3ac868916c212f42be8c1f1232338422985a9041628ec5ef8bd90849082e67083db097e12f460a8919149e23ac4e98a4b09221bfc2f7842f045507be0f78a7913a62f845ef8bd908a616a4212419d982e089c2b98c1f1232293c47583db198e1e444368b61152a06446814023983215b48348573182e06941db8af512aa307c60d8c15182e22247268dc306c2195c6388e991d423ab475b82bf019a3a9c75e858500161a047bb8d011f963ed4254903718362a6c4878ce1212a24642c181a5149e23ac6598ed918e60dcc35984bb033a08d4289803d09da008c7b185b106fa263c7c289991f363b345d58c3d1fae3dac35e8f810d3629aa0cec4bd097e17bc1ed86ff090232cc60d8ce1182a1b5c3308919034a293c47585d3097a12fc2f7848107b6305436b8c1b0cc224640d28a4f11d62f7c5ec819d17b22f7c1ed84a91536306c6708c150dae293c475878304163054672868f10b2337430d420b8416262c4c783ef151233543b285d714de1b7a105c4bd097e17bc1ed8a9b123206941058a6f179213345e68aaf17f5082e3ac8095151e00f42d884ec833b13d454d8c151232293c47582870c5a2a3c04a86e90c361b5428b8ba314de082c0ce816317922cbc5e689a70c52254a27ac9ed04fe0a243fc868900a6144c37480ab007a13b45d189f909ea16c22e9c9d3149610bc4f6822b13aa0a2434485130dd201845f78ba3174e174a3bfcb2f160e2b1a0f7c5ef03dd10961ed85c9183e120455b896b064628ac2128cab0c250f4660a8c1f1232293c4758a7311fa23c43098bdf17b2262c4c78cd516022c141e88bb316d610c41f788970efe060c36f852714de24ec1e68473050e2d0a556cc1d05fe) (ReplayFast.packedGroup 6 0xb3c0db833311da28fc4db89bb024e048c3bb8393150a1402199c7f906620e7429d433189ce1f0a167cc150d96227c5ce87550ede0a143ad88b313ca0b3c3fc83310e3e0af6491877704fe18ac15e4331982a227c36582cf08fa29442b982c1111a2684191862713d610ec31587a904fe0d945228630859f29044db89bb0eee0d9214cc47d0d96227c47687210f22306c459807f06ce251454b87bd0a6e15040dc85d506ca27b452281f314ce14020f5c4b51795024e04984bf00f62012059c2850e72103c47a855d13420eea057c50f0581024e0888493015e04442b9805b182a1b2c44f88b300fe165c1b385a9012611f422a40af8b92306a049c721173a30544768a690eae1ce455e876f050a14dc2a08005034a0e74198833f08de1594059407f80fe06e429b407f845208bc2ea405b80b6319a028c09300a1016e14c84bf00f61e842b9847d015e0be44598c1b044e172411287890a2606ec032805b00fe148a057c1eb053212a403d84bf0f420f6c23e8333067e159422b845b08c623b40888a9b024e2ce452786e30ae60b3c60d875b015e0a6425488ed0dc607ac0888a9b07b6049c1678c1b1672293c2b98a3910b625244a8862f00ce0dda057c0af148a2524317863b00ce0b6467582890df6144a16cc32311960eca057cb39149e1b8c2b98a8d149606dc11782d905a2246429d8ad705ee0c14288856100ce02bc16042cf87b612a459c8a4f153608842e482250f1e144c4e48425050e291448f81470f1907ae14c84bf00f61e8422f81eb079a11f422b4147957e051c2844299822223b41ed879118360a643ad8a6518190a6608883db0f22306c2b9875b181a2ce43de86e3059e28e451d871705310b3e52783db0f22306c45984930bae1b8c4768a8d148a0a644a48951120a08a411982350c5e09f4000827f0d461974167806710e2143c68282c0951b1e340ec8a4a94cf0e545424a659672278a505c5c1185d049e59c89e30ed21d6c0938a0588a6306a4f1ccf51376048c273830e8b33089c2e4859886ef29e43ad8b390dc60ddc1608323134224cc67589ed0cba1ce4142876f1585122e2e0848a92cf069458b487d8b921e3a14cca4f11da276434b85af163a1d64212876f10f9096660d822713b215d40bf816104b20a62205c40f08160ef247bcbad18c520de44c8b1f0c3d1c5e11482270e2e1e320e0c5570625021606481c080ff01fc04283bc8e432cf42a042e385c62bca37cc48d0df113060dc8536887b15cc48283a30a6d0f16291805f078a0b02088c111106e10f460a86d714a226e444f88ed00f612a425f896719c22e645868c1b13ca1b0424280670bde328426086330e920b2a21ec111182a20dc36b8a5113722f8444f85730f7a14dc2a081b503721c9c21e87fb05f2306c47b8b3b182a1b5c44f8755173a1c8445348f78d82121403389e3000201dc21f88f70bd9279660a86d7113e1d545ce87388d83019c2e4833d01521b042f749e3837606d413e85ef14c920de41b807b0b2212fc40248378222305447685730a6e15040da8b11167612145c3844b14d20e742f780770c7211142f64805890a2e02390c8b311de306a20ec32d15da0e8e0da827c83d70194390411193c6319c0888c1b19c107a623e8456838306dc18188368223319c4f188ed044e23bc5cc8b391302070454d807b0b2212fc2c384050f4205cc3b9826f08fa089422b8513022206ec50541c18ae607045888536838323bc59c8b99044e319c52789e311da15cc29b8541120a06d41d1896719c2070458685c908fa089413e8b59084a01dc4538919111a107400181e903d6021c55d41c196722e645278be11262201c40284e7129207043178c9e93c726e41ef88a2852f2eb43b58a050d26226c0c3839b052d25f6065830b0152120401348cf8bde278a429c89b0dae187a415cecd06c51cf62d28c6c8d0b2c1466c8b008ccf306c5e38b148753199c1d48b848ccf0ea4226462386fa32d22c5c49f1f0a20aa2c2cb0d031e149a16ecf8505b914ae067877117b514861818bf88757305431a872d0c450b767e589e484ab30543698cb8848f1cf460d41ef80c204ea08fc8af0ca1008e1db8c17183222247568c1b1c9a0afc066800b0ada15cc6408023183e3ddc123852d1676155c7b1858311d607bc60c83b71512008c1238c170a9e155c4758573183e160c8348f63167614b41f58f770ada15c42b38c8111123ab460d8e4d057e033400589b9135a26ec67a8a3f212a124c7e587e512a2044c2db898913321a5412a8c1b1832305c1238023076e33d41f5852d1372124c2db811f137623ac1f58ccf02461d341458783151a0c8c3fb8a6684ab30546e18ccf0c7a0d84091874d1cc224a432b828b0f0631c45468ea70a423a8c1918ebb0b0a0ca435683630d660df47c28f9b0d6a14ac2768ed904fa30f411a8f6b0b2e09544be41ef83de0fac24083ce83df30546e1889d06c2195c6388ea71d761a0443d86ad0d6614ac76c8c7306fa3e147cd86b507560b747fa856d0ae63ddc0f743ab87d62424145878318ee2edc46742dd985a1e0c1c642479652008c60c8a890d0a12f425f8247135a31da123c685097e12f463b8fcb182e222472682dd1b860d8432b8c7118363ab415f80cd1d4e3aec43d800b0d02305453083b70ada15cc60f86851536243c5a1909520d2))) (q (q (ReplayFast.packedGroup 6 0xf6c65f85ef067a306c3ad86cf037e199416083970a75102e09383a3182a00bc059889f00ea016c2b984c10c06019c1ed8c39089e15cc1ed848d00ce19344ec8ad7092616a42e0840b07820bf45fc843c889f306c59f844f067919965398923149519363fd856a816701d41d18c15113e049c2b986cb173a156423e83db006a193454d84b51672122445384690b5e166c2eb80b28c9b049c1d18c1508fa0f6c01a889f0d962e742b987210c9a01d41d18c150d9615cc260889f11661ef41b2464d914e2faa01acc150d96227c3aa803508a90fae1f589ad1009113e0bf85ee805f15cc06d86d71712121458883e9089e14dc289802f074e14ea31dc68913dd181e1cb83ae8c0708a460545e58a060a6a2dcc5130f210e8e09385b9097a12fc1d145b9824e016c23e83db08be115c61c80d108790e8e23e83db074515863b48a99157d0a8e60d82270b720a8c14a443b8026005c21d454388be0f3467d451f86220c1a167c38f05090a665e18a80824f12340938c1514c22ce44758639088a251c1d789ab113e016c1ed8b8f0d1e143c39c876f05322af454d82cf06cd10ee25f843c83ff069438081fe83b3018c13e41278a3e2a6c23e8c67149e2ce447583db097a12fc3d081270532115c03387f708760e4c2898a47123213b41d7863b01fe251c2a1850f18361d6c0ec865d09cd156611787168a3f016c1ed8c390fee10f2280c0670115049e59c8a4f11d60c3c4dc89bb0e9a049a226c7a1089912263b78b0d0a4d10ee25f84bd0ce2255460a863b0fee261c28983930c0d0f26348880c878f0bdc3f9412787d623ac09342cf846a08cc482855885530d141dd427793c61092077c69b19920f2407782b10cd9087e18585e483d70c440a141c3952e238a03fc8eb173225540ee862f0dea272203ac3db00ea1be45f08a41146a29146698bdf17b201fc59c8075097e12f437c8a35148a11f41d188eb129218ec3fb839309da144a03fcc15113e0b3c59c84a9182a19c425f84bd153615cc23e807f00ce17bc65f8459037e14ec1d3802f0a2631ac5fc8ad705fa0c4428d41bf897a12fc2f781bb18d62a3c04a840680ff149c3b4876f182a19c444f8b9d157211a414285af19d21aac2298c1b0ff21ddc13f862b0a0210ec542864d13d60f1c191862680eb1be45208a35148a334c5ef8bd917c215cc260864f0a82241429b81a5036a2c4437d8c15113e070c5a285530c06147c21e828908fa1c5460d87a908fa15cc26081a5182a227c0e18b11157222cc03f81eb0926331c39e85d70b8211a43a6862b0a0212242b0843b0c7e17e40348a8511d206fc04a83c1055219941078277144a01d446381f5043e1e123d4c067197e2fe422c82f905fa0c4403f873d0a351e160c386d88a3f15cc29b8b1100b630e20e1cc1515ce18e4427868f031a147c0e18a9c8df715cc29b86fb0fee10f237dcb1100b630e237cc05b07b6237406f80e30a2630e421e467194c227ea327cb3b0a8118c619188fd0bd9180e60a8573022e069429b455d975a15722b2cc1b13da25d22b0cc150d96227c0c6856088d31ce45628bcf08d1158660a889f180d157659c8aa68a8711f403380a9061617bc09d40518a060144141453d94c218e4222446f85f221fa233cb8901ca187a20ecb390ed22a7c202440d9246274a106c20d05050eb618583ac861f248418743f595422b621f1c1b70c061d1a1d1c7a108be115a1cac6e513510dde0d2853c867f06e4264432d982a1a4c20341118dc6044216cc1b915c904463f188b30e8d01de1c6867080b7016c2d584a9022215cc03b8c97065a27642a181bb18d501de1bb805b0222298431c848d0b5612a403388ed13b208cc11a833f18ee01dc16c437780b60ddc60a439383760e8a1bbc7f7091a12a4033857306ee00ec20e437798ce293c19fc8ed0ae6150421e8b3b00ee022a19ac18706390b6624280670ae60ecc2228b3b0a81016e1ed805a853705e414d411b80ce0c2c37c40af915e17ca049d0690af5016e04980af00b6046a03dc75b04fd016e02d807b097e201436b8a51113e019c2b98c0d0dfe17bc1ce8393067a0b0460d871f0eb614ec0dd8513051208d44c9827f012a07da08bc6330596045c31f42cf8f0a13f434789ee823702bc0498c1500761fdc28940af812601ec25f8805153623b459c8299023623b40498a9b16720a6425f807b00b6019c08885731012261c5278127091a1fdc19e82d904fa306c49982870376181c3ad89ed0c76260c13f865d088a02bc4a3411b982a227c5308639128e11cc36b833102b6046c3b483350509024e04981110f22306c3ad833f059e01dc2b985370a8206d41ce86fe867f12342b9872100ce23b45308639088a0ecc03b833f06620a2421e433f8ae612142f6844b00ee037c21e4093982a016c40481110926019c2b985b70b8212343fb809300760b3c03b840d07ea09f44bf81b505fa119c2a143338c82193c66f8c1a859f12340338573077a0e542a040938ae61c844768a4f087a01dc045c3b3077a24644c8895080f308d4045405b8ae6044402d8c1501260b3c03c84a907c610f2167c5ab09521b2c44f8b910b2e306c459807e81270f6c04942998ede2c34561409396720444049805b13ca15cc60a8299153612fc03d89e50a4e23b44a285af08a6306c3ad847d182a29442b98067197e) (ReplayFast.packedGroup 6 0xa245bd8b6d014e124460b8c1b183214840d288590a761004438847d076e1e0c326856f04fd191e5cc8943014e306a01fc5910b2612fc25e87a106ba12a454d8937182e090c49d86f7104e025430480ab11d62e6443685cf032200fc56780a7183500fe01f893d16f62db40538c190a42069442c885f0a760edc4308871092211f43a98647183d24f62c88593097e12f43d0860904862e6454d8943014e306a49bc8eb17322ce44e4864d12750d7625f84bd0f42164449d84bf097a09f422f86f70f4223ac1ae84bf097a24dc60c435d8582252460b8b3b0f0e14ec1ae8c189277120422b49378092119a1a8c3511ce6033415f8e4d1c96320c73a47a39832305c0d387a2868f30540248346806b00d460f42978fd60a5a326c45f0c9909de13b8c208e2f330c60d417782ee1c5a08bc117182d200e0d08cba866b02dc19a44678726119a2a5c9b90a9503be0778c1e8a5703c4295400d801a200a499c91908951cbe3978c14915b227c45646718a9e19c21d1cbbd0745113e134844e84232a5c108476d952e1db20f5c9ad03d5214e4298c1c8ef726cc3bd40d781ae3082217c42f184124160768a8a92032d8461046cf93661b3a1a9c9b306a51e2e05c878a91ff007400c820c8e5f1cbc67e48f1935a23c247dc53718fa1502384c709182d156658685591605238e11485af16ce165a3b2c7650dbd235611485d716e6165241bc83718390eee5d18ba71861035606a85128773307c1dc8c4d0775232646481a50ae614da464c919183d231625487c6915b0bac47f487f92760fbc49c815a90fb1dbc480485b834a305a2f6cc1f0ae617b242acc170ece0f0a427c48500ce249a41dccbd12990a9e1d082a702850cfe60b82e702e20cfc63c81ca83eb31e40fa482f9672305c3c387848fe71534254871c8fc322cc5a68a7a83c727240f18ac68f87306c41787e3048d1efe1758ca3169d1ea60d2853a882b005c00883890b9210523c2cb3b0a711db647088fa8ec328ac67f866c8a07305452a88c888330c8c47e841880db306c281828304e201b449b407f9842293c5cc8b3916c22d6403f429f8fde24f214dc29f05351d5647e8c1e8e97136c60a473d805e307a0fdc98704fa018407c407198320a0c380807103f51c5e0b9817519951c56678828283ff05e40ff46659676199237dcc211372231237cc7cd05091ba6052860886ef15cc1bb46c19736271c498405f983206942b9805e804f306c054830b051e009a355c9191159087e60c857300ce087a02cc9190fc1013602c804d08351a2675082311d7a21ea1ebcc150d2629441eb404381b6112a01fc03f0086112a338cb3b080912ae83083eb8af60faa1fbc1a50a9e12aa149cc1b02f20a7c149829104520fda332cc17040a01043ca464d94c61092303c0cf161a156448145218a422f841ed8481079d10b62168fde8c0706942b385490a75162e830837d0b16414211cc76b047118062b3853a8b1f234c37642dd9eee12bc16e44b7896e13422a5c3df170d148660a8a6111d62e646718b6d16f21484666868f0a9627f44398a2d02d2056426e86448a432db45bb85211732305c60c81a517c22f745eb84d50b1e30545d8458f982e06942c78573087614dc2c884bd1009163e60a8a61182e307c3008b3b0fca2f3c31a858e8c031c742c884bd097e316a2d9c98f1445163e4758ca512060a142acc1831581148660c85208a9730543478c6507ad148660b854f09521c72260c155048d031e09e80c683473abc0d144a194fe1a7c50640a3814632420e9c1d3182d119e13e84ec88cb3764466858e889f20ec379443d894215b429f440b9ec622fa1f5c67b0cf20d6a1e2c9bd137217142cf43bf984226ec3b043a788ca2352108c8f90e9508367398e7518320844106428f983605e414743a3977e175c60d80a901050e5e20d84910bd50cfe3748c1680bf081402f83b485db08a4117878c85832ce44aa41eb923223c201ac789006a0f120dac68915cd01d62a582ed0b65016e5fc81eb186500be0178ae5036a06ec1c4802f00b616ac11484a90b2e1fec4778c1a80b700bc03a85730582016c60a889f0dae0cfc25487bd0c3d023e047827c866b0fc4300408f98d6261c04742d98eda2f6a02dc02f0ae6132401784a900b606ec0da8cae858300bc03a82d918ce305444f83db090a119c22542a986062152018c03101020eca0dfc2f90669049e1e6880481d323a45a94035877e0aa2017c02f006a06fc09383a3006a03a20dfcc1b0b92317c36041b9844e3ab2074c48d00ce3054160889f00ea15cc1ed81b9097a12fc63b86ff037e14ec1cb83a7075e13b438f85130512148407441b98ae613043de89e081d31ddc4f0403587d62a6c1d18c150582227c5ce812708fa0f6c01a840b024e0e8c23e83db07d612fc25e8c1500ea15cc3ad8c7706ca03a40dc879f024614ec3fc840d0c0e1bfa205cc1b10fa2ce423443659372338217bc4bb0d6d03a603a83a3182a0b042ac83db15ae049c44f8b9d07d62a6c25e84bf116611f401a857306ca06dc0748b3908ae11a422c85af0b36170429d851b05ee0b4c16843eb80ea0e8c60a82c1024e15cc39084c1182a227c5ce847d07b600d445387910f7e277c60d42c181b61b5c46e40b3844e0152017c3a3024e02cc2058c15097a12fc63b8a5107d600bc03380750ae6)) (q (ReplayFast.packedGroup 6 0x1aaa253c0db01ca0d6209ac48102690a9642082a5183507d60fa831c847712f440240558476229444b8c1b044e12041c884bd097e17bc28384a71842294402a45079836089c2e480a9183e306c60c805f0616020428340559836089c1c884bf07b612f42f784530b5e2d6c54d85c90152120461086f711d61dfc60c830b00aa096c54780571802299c14c83148def069460c4299969a22e45ef82988ddf1bbc3f244ab893e12aa2ccc5ab0b3108ee60d82eb183a08ec0d682c68277017409d41d18e721d3437b413d83a23072090c13d0241020660f85ed090a019c040849a942b1a2463940ad8a2230bc29f80ad03a5250603981cd12822d220cbc1970a4d128650a84a0939726b461048458c52252a383cc1519aa328c1d5406b9836028403582948d63225c4528c308d5f305453088eb0eae0eac3e882848c7f305c315863e853f2a5414f46538d5e1ac45af8f848c831ce43a68684893b3ed41dc41b99da206e475d424984923764092891512522a0a1d9c0670ae60eca124c2491b8a0d8448a89291505092660b8c19034a2b1417d8a8312520d846e18c191586305c56c89f7157a0e2460b8a9f0e0e194c1178ed9187a092444d8a55044e3ab41178c1f116608a424e87850ffa232432085d715be21144e54249845e3b6461e82271d5a307c53c8e991d423adc7668249003a2a7448c885695bf1e5c1e883b70a6d2b6617d8a8312520d846e18acf81960daa562cc19153e305c0d286f28493305c17382b100820922561c22718351bce2b98536882b123405483490829194e1db8536810f0d0c57780870ca50de61b083788a571aa453f8728889f226c3498bad0a55041e08380f8806f26344c5844f006e1bca55ec00f002e31aa55dc5d70925223e52a8919108b223c4228ab787de30d44504a9f982e2a7c60c82fb150624a41b08dc313ed2a9e610812315692a864738b0b13bd27262d9898f0c6a272254fc4bd18d52a7674c822f044e3a8476c8c1b1d5a3adc61e8c451d990946126825103991c1e1178c1c8493305c761842b04921c1a4e8c9ad13a12a364f3814d18f6158a545ce6918e12a16639822f1db12a0e11782271db22da231dcc1514a21b4431d483f876e20fa540c3db09e906560c481950999143604a850c94f708fc1c84a67984226b426b4a659d763b42519c14d1889288e60f8f770b063232035c04f00d6106a50fc3bf18c5022660f8c1900be022414143b99ec60df41dc4a0b94a22806349870293fb2f642fb47f993761fe21dcd037183e3ddc2c18f850d660ee24fdc57312cd13fe54d83b709fe2c12282ca9b030e141457f49eb804630824f2c7390d0911c639c84709277192449d42b591360ad22fcc5f9182d278e08686128e1b2a54386494d983622cc35488708ec71d3436f45758aea05fe0bf87628cab09fc273894c846f328c24b8757046e19524f0c069076e0c724efcac719ae2b0a346cb3b0f690ee67cd8c42811302241dc42b58d1a0ad24e9c3b70a7d0f0e60b877716721dcc1e149b585e2308242acc170f3a21522fcc6390bf11e564d889b5194d0cae1958aee805b09bc01685a0851b18d431e8285051a1e5241fc8fb107e14da393cb7916fe0f7c5c18809090a307460a80431682037c0718513183215cc39385369393339c4a549bd8ee61aaa4d5cc1b02fe2cfa363c5730a75087634d821d1f1d12ae82886c70955235666d85fc843317ac10c86108e13305c587895116761c2245dca25050912962e284a48c8331ac25e8492835f06bc45d41578ca2055c2a844a38946235432049a98bae2ef4590433981ca0ce2160c62f05810fd659e83f48c3b1a4430e4935926a307a4d0c6a1142a28324cbcc1b07a222cc3cb4271844e09c20e8c22f03a120d625f871c85732eb441a8a2516460ae24a2ca1f14011ea6563894516761ea460b499396760edc29f4991967614e24a6c9c30ed9252602e80f8927b159c2b88c2e9277263c1f94937897e0f322bcc27d0bbe059a1a6cc1f091a0d342bc4857983e263c42b4931949e25520e0c02f0382305a42ec8d310b921f643e8284843b1a6c10e89971f19110e35084431419218660c8861183a06dc16448f1942a3082430c92517c21b9c4788c2090b312a45ae483b830e1e0c60d8c3718311bde2eb85c515be1332374c0230a7d1b0e2e480a90616020c098804d05051aae60b87770bf119365d18b090dbd191e16b86c28bef29845d38b35114a17da304c56d096a14fa0bec17d157e05ec30f45e392ce173e0178c168adf2c4426a4009969a0022297ca790d5512464e0852e883f12d45e5440188fa107a004ca8300110e8e41d895085c311fc18342438b6e282a0f1c5c9083d05b660b816d0402074a0a3c33718b501b60128845183500fe31c889f0e05003625f84bd0f420dac121803f001a12fc25e87a1095223ac5cc85870b2616342c88a9b149e247c48c8a45183e1214519875910da025437481d9182e157459c81e3157e051c00182e1171a24c46348bbf074601b2006c401050e144c25f84bd0f42164c0064401850e0244289435d87de0fca121c4bf097a1e8419c403f86ba12fc25e87a10952164c2c88a9b126e305c121893b0dee209c04a86090c8e178c01f85910b2612fc25e87a106ba12a454d8937182e090c49d86f7104e025430480ab11d62e6443685cf0322) (ReplayFast.packedGroup 6 0xb961ee884084472704235417f844605fa02bc0e300ad084648b8210838726bc0e142b78fce1dea12bc919149e048c12b42758ee61ce44758bad159108de48f89c50ed9086e60b88991379085e2408c8e831f1a040c7421598e60c820c7ca15064105de092867c82df306c75685cb14c9051e3f180bb0f3a1d9c19a40ad9bb223340d840898bfe305a043c02f10b500b610d8215042e31fa015cc19137200ac3938c1f05ca393415f80cd0016376409289151d4e1a044d884810e962df47fa8fcb19ee27044df83df034a021c2e485c50b8216dc2c68c1b1d5a3aec43d87fd1ec61784356906906720f3c47d85390f0a3b6460a80230aaa153c3f28945005a2f3c63988ed018640dc31a8c6313320df44948fb517723a64751837a805b30544dc874b05ca00b45bc8b7d004e17840d28727183e2dfc33887e5128a05cc31e890901120752043c9b909021d2c0d28727183e0f7c043828b097e24242f083cf182a18b43f28538810f26e42a583a713620f7c63b84bd010e12f43a584b707ee23ac1ef89b909020f3c60a80430e9606943938c1f05ca2dc45be8b7f16f233dc48685590e1a14e43c286710fca25141468909011305d4272402d983a3022015c02b12122a24172874b16e22df45bc89b919ee27041ef808918320694016800d0a7100b60d2802d095214e2016cc15150606940168c1f0012009c0568287106a1ff425e8146815b234c53085f70c5a0adc47585b3193a181c1424089805a307c4a28c1509020f3a016c287004e237445180e5183206945338573153e14ec29b8b4704aa19c42c3858d179e1abc0b982eb005900ae544874b16fa2dfc5bc89b90056306c459817707be26e45bc8b7f16fa2dc43a58a890056022460a8c1b11661e0c0ab865119ee3064056816f034a12a429c416f82de164c5764177983e23740bb84a6815b19c459d854f031e2f3c53089a70509022660d88b30f06194401382f51832069405686710aaa15240b981751916198c1ac8af5045e191c04483c6815b00340d2853880572a24172874b16fa26e467b89c1137e0f7c01588a3183e02b460c402b951200ac459874b16fa2dfc5bc89b9046e1d2c5448c19034a00ac459802716fa2dfc5bc84df044e23bc0b7867102ea17c41ac4237983e2374253817782ea306433881a50d8d05be5bc8c1515122df43a58c190bee0694004802705ca33dc30482b702de161c29c402b87be26fc4e089b919ee26c45be874b05ca2a245bc8b7f004e00ac60c80ad182a23bc11381a500121d944758a610bee1dfc13a8587096a05bc395868f056e1cbc59d85dd158e08dc5f6817684eb23bc0d28009004e111c13a853882ef262c30a416f95120024013874b16e22df45bc8cf702ee034c1c7816f120505de3b283ef182a17dc530851d0bd20a143e583ab012a275c44b81770dbe2fb465442b791d61dfc60a8a610d1e1d5c53e872f0c7a17743df8a710e8109d660a8a61167613843f28bcf09fa1c1c31a898b14e213cc14240ad91de069400488eb001a0f3c3bf85390f0a111c23a847f0aaa138458985a516120c4405680070a6900ae4778227183e306401581a50ae61c445a38175080902262d282b704e900ae3c485c9183e11f403581a50056148c0f1834501112a261728a88928b155c59d88eb11390b963a582e5128a30545bf8b79137227044df8c09004e136a172cc1d01ca0b924a2c9b907be12041e7474b8e9603944dc83df0902112a398c73112891d2e60b8b7f16f226e44e089bf06d6032c06d874a8bb316dc63741a38bb2068a10ecf771f02307c10e86e11ec51d064c587410c29028e24280a295d3307c2188c311696184a1d9c3b3183d2a761db8ad918311f1e3e385ce94d724341c98c18834729ac0d140a380ce028a50cc8af0f85228e1ed88a2862300341ed88ef088e2a742d28c170186069454987e503a50c1e18885c1060d009e0138c2093572cec2a78ae908891c2642687088b7b0bf418885bc804f009c06d836b06c91e1e2b883068bc3298c5308a4f164e30522d0c675143115e63c38578804f306401380db06d5009e60d80a9004e036c37186e50dae1b9c1f88c1515de26ac2d087f704fa12042f045a1983617243738be100020f8425e843f0b4216bc5c689b918412bbe1138c1a804f036c0138c150dae0daa013c0db15de2ef45df8c1b044e175c1ed802718312bce1ed897c95df1b8c1ed8481079d04ee60d80a906160a3c03583a102760a0a013c481004d0f964dc83e495db1c7460c4ae7975a301256fc6e317c214ba2f9c5f319a6175256cc54f034a14fa376cc1d019222f20d9ca970dda06cc3f849e393c617aa3eacc150c72056a3d9cc1b0fc622cc3d946e18faa1b8434d47d18fa210922cfc3db0b3d0cf660f85ed00ce0cf41a485ee8de30cdc378404d813e01344fc4a7b81b61b5c1624013802e003c009851314f52b1622f8cfa958719b455ec8ff0fbe311254fcc1d0b2615cc47d8c17005e3082400c02f183111ae400846a953b1dd420e827e93272f1c58d45b394c216ca46ac993158d17fe46a85fe8c4f239c3138a2718412a0e0d28608823f306c01b811f08611d96586876494cf069457248a597321dfa420c015002631623ccc0670891183625f860c8ebb307436b87988def305436b82f08d571dac3ae4507982e02e405a8b390c5e))))) (q (q (q (ReplayFast.packedGroup 6 0xbe40cd4197832e305c04f828b01ca01a417c848117f206940d081f71136187c0718513184202fe07e8a61026223ac5d6834f06de1e943d180bb017e318c3c2428b80d20be404f8197182e069424080b903420f6c44d80f9110a249c2288c1b126a29a407b84991842094660b81a511361a4c2f48a2f089e1d0c1aa82851676001438081ce83ef305c0d2825283af305c0d282528343036c1b5419b87b612042288a6901ee0bc46104197813e12041ed83cf00861f0461040b980d20be405c8c17029102e604f806905f212045fc819b013e169c05c809f032d066e44d83db168a30341b58c21170e2ec40718693175a29a43b98513021e1c7412c8bdb11d20fd205cc09f00d20be444d887310de120405c8149181a2d945bc8c2114d2045c34981d70ee60e6c40687f50165065e240889b01722d146068c21176229a4349802b173e04c4178861f0ee607dc40687af152a065a04fc09f184106660c68032818b031460b417d903e206c36c4107903a205c36c40c9896a0d7a04fca510d26027c60b86d701921c2c01f40c98dae027c60b82f900d21f0431c8569019603e2062c7730bf102ce60d80a90b9202ca04fc6d705f2226c0348c2114a203144908919123e307c0d28107175a23ac04f870b0e361cac193892d18c5031636b8c2114a21a4c17c80c910de2f840d280c50e1622cc38d872b007e306c19380f30c7a17240be88eb0f8a1d345d689b70246318c14b8b3b04a1027e60f848d013e24d20bec3db09521662062c0c9034a21bc5ef86d718422944098869305f2226c03480c5069e05f45d6886f17be1b5c52881310d26226c1a7812307021dac460880d0332157c32d417d870223042408bf90292066c227855f02fa12f425f851308ce1c64517417d82f61c7c13f868311421e120bdcc1f0de5031647581a5050e18b412a8ccf0ad203e406285130a71032661086930192068436b8a510262226c0be870b11661c8c2f48c1b15e2048c37e885302f605d412986ab175a23ac39c815d1019094e25488a882fb16d436b8c2114a204c434980c9069e0e04460848103420be444d806902fa0684254854f0a7105f647585f704a62eb40d086930dae226c4dd812305161dac659880d02fa1d343c28b47071e12f43fa88ce84a7292c510825306ee066c49a88af089e25741d18b2f09ee177445d40c9913603f431680c910a5066e60d865b191e066c1eb45b585f201a40a4456994a21b5c44d874b0ded04c608481308293120401e8bf90a261ff2098c1050e55027e04f897f029204c21bbc2f9013e25fc2da814982920f5a083c4a906ed03de07b8106893304243e7429f96720a7a22aca9b0ff9112624c90690ad1069e47d8a9b0f5106860d381a110a50ff61a783810f4d032652a86d705f201a41fe87030e16051406480f88793069422441f7984221d41e440b987b6115205bc0b7017207da058c0b108a9109e54a84268ecb00ac5c6475d896a311a3a5c145141513ce4cd88db09e500960128af88e833a6432844ab8cea16847f780eb06da12aa1d6c3ad183505b660b854f02d91cce4f3820c8e5f15cc47d472b9136280219dc2f906763062393c00f047e0582019c7d500651c4654e88d4889b28ac205437b88be113205ecc1f154623e405e8c2100560dea2d0c5a118411c360178821182d06f60de8c188e0f298441346f1919a06c43178c7310562a1476c8eb7033a392c2354045982e06942ab80448d8f3f2c56d46b5912a277226fca6f05ae137a352ccb718a119164cd84f305af2d7c7c042d18952172435241ad835a0b5c168441b8b920f6c20d41bf8c8a06fc19945f9982e2ce42fc467d844e0e0a338c13f129119ae61081230a1519a64b8896312a1198e1f7884506a90d861b08ba51cc20de2162cc1d01ca0c0c16241f583ea306232bc5af1736166a306cb0d0e720ec4348860c867b121460f8c19109e24d210fc21f0679194e336820d18a119460148af9091e18de01285588c5f31c446b81248c3329b45268a4a8c2b314446b8474884f2e64015894288431c042108427018518366108bad0c3117c62f88c1c816b02d460f89231725181e34881590bc20ce210dcc171672086a0fbc913113e07da2ffca95083d08c623f82308be31ddc3ae415d82ba05a4399421b8c5e086a19dc0670675163e4758a4f12a1022659c87730c6e042c04440538da2014a2accead18a1125658687d315ed0a7e31c8a55129509a622d8c2884cf3adc41542638b1e09fa130cbdd04ce098c1308269092a0a7a2a5cc6b070504960928ba51cc232da2a0cc210a4723ac5d68aad1569063e33f818e842b11ec23f868102de085227ec47b08fe1a041188214851b0a3460b41d1817607420d8c177036113ce7ce8baa89cb3e7461544df9f3a1ad225bcf9b185512be2578652894f12bc7c3437d86fa194a1b1cecf06c5123e7678c3c86a30d44753400b86a2002a066c0cd1d4911fe0668ea688f70334005437186e219a223ac3710cd511ae1b88ea286c30d8432b440586c219f2092c1250cad0f8e59d83b70a8109d659c827487bb17bc378427b837a0f8a135c26b04c609ec218891910990f1e2e48a8086f702fc42e4117822e3052183c48f060d0d662a689aa86732b9c610433595321d92190c799183106a60d4860c856b0ad460a4311975211ea17ac7ff0669) (q (ReplayFast.packedGroup 6 0x1dcc44c8507167230844758bad096a30542e2866f0056028437a8b25157d04c62b684b511f5045607985e112d503f634580f114222f6a078c68b1366185a050cc210d160efc21a406b819e03c416c4031806201ac01384b5179501ae018806b0142032411487e30fde2c441ea8c1a817f305c72587d70d4902863a380c8806300c45d8403f810e2b92018c06b0062306c3f18747014230845308131017e33043d9803f0aba113c60b828507de23cc07e8c210062306c05080bf0c9600fc53081310f661ce407a844f050a23cc08a82b704ad04567fa83ef11ea3f2c2ae8e4d057e0bec23f816f182e222427c90371cc20f6c03587e30e8e41a42c185cb1d5a412444d897311a60c9c22a8f7704463d8c84a8fb5067a12041e740fd848a08b201fc0a1017e3084018806b18361f8c3a384a9022a306c3f18a610d26226c01f80fd0309045660b825281fb1c1423c40bf80d600c460d87e30e8e308453081310d26226c08a855d175a305c131814501fa0a5c3fb8513017d051624083db014200c460d87e300d6226c40a85d51266308408a855d182e00c460d844f09020284530813100d20c0c072883d029207c208ac48107b602840188c1b0fc6308453081310d2601ac5a28115007e05140aa873e828b306c3f18a610d261f0401f80cb028a24cc4fc821f10a10456254806b0062306c3f1874718422984349889b00d2305c56c826307ee0a3425483db022a186c15482410bd20b5416f88b702a224f2146c6210a42152a10fc0ab08f103f607e83fd069d045618180e501f103163e485ce8143307c0188c1b0fc63084530813100d61d1c017857315ca305c3978b4715362eb43da8c1b0fc620cc303824680633084477855d182e01a410f8031014208941a840a187b61e42018cc2100620454530813111de087c291855d182e226c0628bad11d60f6c2e48693145e17a417887570e720a3454d86dd0efe1d44346887f0a3a2cd449681cf000a23cc1978a250c4e231c3808b4d01422baa1a8c5130e310a361ed8790843f2eb44758a610d2600ac284418594c218e45c588e506b214e208ac3db184201ac44d8069030a085c06f80e30f82144c60b87ad034a094c05f881481eb2a643554031983e30845308693113601a401780870ae6305c10f811b08fa2b943978b4700622a6c55088eb175a1b745c5828d01ea04540f483da843f308460f802f182e15cc0438a610262226c572821f0e5e2d1c3ab8a9b142d0d3e1a78a990f4507c649380ab03e10d3e07e834f0e720dbc36f87a50ed61e8a19ec00b0d2a1ab435984bb0d6e1afc6e183ab06f2131462986c51d6e0fac415858a843f087c60f4327921e2a8459d879a856f29045718cea83e3306c03587e3048e14cc419889b018a01a43fa800511ce23cc1978701074609441fc8b2f166a15444878bc515361f0c3de81f10ea50a5e60d87e3052d0ad6341827e852f20cc26082b485170714233418589020612062c1bd034a031207bc0f71835098e4fb84ed0c7a104c312423b8e5e10ec11d425998362f1c3cb425180d2061c483418983122bf2122c3b70ae6184a116cb4712ce2ada0ffca55182e0f0c42a88e106610616185888481ef0c2c07b418188d6235c629416182ca05820bbc4ff0a7505d60ba838f17b504063f78be10d81027e0ff828280d701a417c809f04521f8c3f78c1b00d606040c281bb096a0f4a035c09f0fc6040473081771cd218bc4358ed909fa08c463987ef212a306c433886510d21fb43f5822905f2226c034806b184229842e483db07222d6c2cd8a9b097a16bc07b80c511d617dc45c88b10e16192c834877f0bd2095c13183d915522abc7fa8fcb093901ae04f87e3183608a417c8069183e3084043806b1842148a035c5c907b611f403584f0814717bc051827c842729744c5894a83ef23ac47b41dd983e0cf20ebccf909e506863eb856281733dac05c40778c9601da0cdce731cea084c2be419798a600a20bec10b020a17f20bdc5730bc504063928dd881ef120460d8c5d0bde221204fc725013d02e62538644813f308407b82450342069404f80b9020207dc03481dd045a038c17c848117f2144c3c2817b122e25a44b78973033613ec8248f631cc2002c6ec81771cd218bc1a8868101ca3b642209037111241a47fa889b175a065c4758e4d0a42318c65b909503ae0adc62985cb02f909166108069013e06840fb81dd113608b4072861f01c6069417c848117f2065c28980be845b027c1b541f78342027c03482f909022fe42a781dd0c0a0fdc38e84ad0bbe119c38c863d1369077606d836a8343027c0348c1705f2068406d836a8343065c610419b897213420cbc63914c21f0439580cb152103de07b8c2082f70f6c2408c1f111a10ec1a4880481ef01a417c809f032e03dc0d0903709022fe40cd8c17034a13544448dd91cc205dc734862f1c9a32dc62980b91ec6002c1a8868110ee3b64220824510de21cc8348ff511361484530813111d642540eb85cb0abe113c2f48255069e0dbc5f38be3045a0e8c0fb80e30a260774485838d02f613ec824895712ca25840bec17d06ad07760b181dc83ef298460b81a5090203e44938251126903de07b8b2683af027c03482f90902306c62e888518ee038c25e82588343075c0cdc19710e6066c06587c11841066e31c809f00d2) (ReplayFast.packedGroup 6 0x16c6108131182a01a40448aa9183e03f460a8c2100b602245548c1f11d62eb447e81b301ae04c460a8c2100b602245548c1f11fa01a438c8077095212c415d89a90e6e2a7436c81870616032c12881f508ee080c49e40d7982e226459c87730aba141c2548b1f02161a2c4d980f101ae203430683b104ea16ac0c9818b152a16742fd883f0b8d042e60b87731132141c2ae874d04ea1e5421740fd9f96085c325815d1cc2305410b871901fa067c16840fd9f6a3714202847b1cd22224638847f0d02305437e8ed9034a0f6c7fa88eb175a1574726837918a625b4639837301fa2a6c25e84bf001a1b741bd909509f241a41dc40fd87b623ac5d683910f5a00ac0138a95017a229413080fd0d221a645ac861704fe297c0b485dd0ed6042a0aecc1711de15720aac573005e021c60b8aa911d6293c120410b9126203207ec7b50f0901de60a8069042e307c0d988fd11d62eb4325835300ee1d34631876b066a03d43bf8b350c9a0ec439c86910d3e14944958939070a2d3439a853510961872044c05b18422eb4044871f077e03f46108089182a028402d40fd982e086c2ae874d095209d41f287b681431724034821707b61c6456f8595044a144a044c05b184230540348c1f0112307c6108a4f11d62eb44d687d90e7203f2044c10b0142003460a802f182e293c4758bad0b9215cc1c883db0111042e0178c17010e1f22050c08711d62eb44c88849014103f60178c17010e15cc3e481a6814300bc60b8087149e23ac1f281c111922644212408995360d443d480a70e7202644bc405b984223ac60a81d900b6043408285e107b6032c60684810215016e60d8c21182a016c0aa8c150112016c5548f770262306c7fa8fcb03b2160c2e58ead184223ac5d690491b8a10144448fb5014204c461081d90112016c0d2858318363ab43d9864b1cc203f4254854f0a7103f66e28405111239a4638847f0e7230545548f771fea11ec2e5869509f6412481b855d01ea39348348aaf06f23d8c629807b212a321c0ce8ed88143376405688cd181a17840ce8c711ec63b6423f821502de1acc37884bb1656266c7eb86bd014212a464c8a9d01fa1a5a0aacc1711321dcc2ae875b0a0e12a403d8696821724cc4a740fd80562a544368bcc81433d8c7bb8ead183613ec81b855d0d7e3934362846b139a3dac7c0869b15c2286c24f905120c20a3482e904d207a27c4363840b1cc228aa03dcaa9005602f4050827e80b7076460d8c210e3e0efc03d8dc5080a076461081311cc239a44448c7108fe05bc8348fb5182a022407e8f7718360d9484a8fcb0b0611ec75685cb0d2a13ec824806907b61c6402d81550216041a02dcdd908ca23340658c0d090206740c086f11ec63b641b9837d1656273425d899b1ed63f5c7c086bd0d363efc0ae84a90576168c64a8ad907ee17042b3805b180607b42bc407b982e086c03d415d9d5a306c81b855d09563934226410b89522a72083c71f18361ecc32584b30e7209fc3a686aa81fb24645278c1b11d600bc043897b12ca25dc60b83bf13f6253c4a880f313221d3425e84bf02ba2792044c1d9184204c46e28405182a06cc7308e691f6a095c6ec8465119a18bc0c080fd021a042c0828e75011229cc122408981121c3411689371011022604485831b8a101460d8e611cd218bc23f896d08f63ab42e58695182a1bc41b98f770d6612ec06588cd0b7e13ec82481a5033a3b644e68cf913361ae408384a90a9e14e2083cff51d5a306c6e28c15206e157435f8e4d0d8a15dc5158f6d043a3efc7ec8fed1436127c8289061051a4174826903d13e20a5c2d040fd9b8a305409881d91836398461081b304ae11946ec8bad00d2041c10f80fd1f6a160c7bb8dc5080a306c7308e690c5e11fc60a88cd030225b423d8ead0b961a5437883730d6612ec2df8889033a3b644e68cf913361ae40b384a9001a425413141678b7e3ed42c18f771b8a101460d8e611cd218bc23f8c15119a06044b6847b1d5a172c34a86f106e61acc25d819d1db2273467c899b0d721c640d2888904b242541318a9d185a061c0b38337194d03f660b88990ee61d6c28380fd04fd0a5e21b840a851b1604263844906b5098e7fa8c15119a3ed460d8e610b7e3ab46e290370aba1afc726857714563db410e8fbf1fb23fb450d9069175d096647e88eb175a00ac54a860d085e1c444f2425798361f8c3338076843f00bc10f8c16820f306c5e388fd0fc623ac5d68a4f135a0e54539860d0986096409c8781020e13344b0874d01e6091647e88eb149e24644a9894f048a2ce44b38c16843f069460d8bc70fc601a42b98965043e061447a41d9984223ac5d68c15183e15cc0178087182e2aa45278241077e07c454d84a9097a12fc0ae87390f5105765548c1b0fc623ac5d686070f66057412381d9130e029419d41f191d6307c2b98087005e305c5278241175a26440f880f3068e1d34321836f06961ecc3e487b4848304340828b4713f6251a116c02f0e5e305a10fcc1b04b220c417c8209079107c60178c17010e07044648991126102260448c16837f2e6c60d8cad0c961ecc1ff8739099d061660d87e30d4220cc0df41558c96306c3f186490f6622cc1e889970e721dc423c85d719321a8c32b876282a31d3c18884968293270c15a414596761822098c131182e))) (q (ReplayFast.packedGroup 6 0x12cc046805f183612cc03988eb175a305c0d28573014a247c4908b4718c502962b9805f0f66293c0398c17034a018a046cc1f14f224643f080af17b2023405289d315361b741f783f30062008a057cc1b183e1f8448c8a7911661f8c3d9810d0bb6008c1f9869d0a2d029660d8c1f0fc2246453c88b30fc623ac5d683d110ae1b74083869c811b1f8c52788eb175a2cec4b5858f10921f340ef82850e9a267c4ce80fb0be6224c6188bb50571018e4758bad168e018c42486f880e7305c2a784a90e39017e60b804307b6032c240805f1842010c24083db079e02c45d68043181a23ac2f080cb0902031c1ed8c1713ee06943be860308c6116c082808d16761e1428980a513f204fc0a0810301fe090c039892e811b1c7c48c8bad11d61f8c2228849143e198c4a8842501f61a4452088d1015e0ce41888a29011904161ed877d019612040638c17034a307c04085730e5e019c3808b4706a22a946198173020603fc0ea405f983617245d0830b0152017c579808302f21df4301829108c60a9a058cc17034a094a046c2f9116a10c40ee404d809a16b2021c043184230540ba405f8ba21e1a021c41f07b6010c11487e3167e306c63a80a90b920a5412e859a8087017c24083db0896038c06f85130162305402f83db00862ec444d8c210d26120422580e301be144c5c38a69021e02340828b45008504163b98bad101a1c7459e879281631e4460d408d8ffa305a021c05f09020f6c021808d0f823082046cf63182a412402f83db212a3fd46e1840508f6226c76c8e4d06c211fc3408441011a172c76c8f631b86101423d8e4d06c211fc3408441182e0694824805f212a3fd4834836b04a6038c06f90370a2613ec3978c1f1eee160c35980b1020a0e42046cc1b18ba08c4054830b0b9202340c08c73206e0df427d906905ba092414a825d0b3502c627d85cb1db23d8c6e1840508f639341b0847f0d02110460b88892092017c84a8ff506ae314c7308378811b12041ed80430b92120418587870152305c0d283db182a12a42d1854f0b3e30840588693145e2e1c0e7808d018506061ed8415100903d613f8777134502263c0849480bf017c1968c2080bf305436b889b14aa30841eb8693021e03d46108c1500be23ac37d405f982e153c254805f183e06944e9843d011219f460d40f5982a30843498a5501ea0ce40b187388113305c2a78c150dae308444d8693145e29540878255034a308444d8aa70ed62a64487808882eb00ac5cb405f80be00bc610406f982a101c59c868703fd017e60b81a50ae6305436b889b02ea306c02f88c500de140c3af873901eb30546108ab50d2603d436a406f80ce1234185806f0d860f7c55a41758fc6305c0d28c151136062c0c08174831717cc17c88b303160c820bacc1514aa1b5c44d8c21156a0efc12a8693175a1b543a6810f02e9062e2468067034a15cc5fc872f087614ec25e828a8303231460b40eb8fae1f7c07541699f961bac0b48fd682ef3f2c35d8fd71f6a02e20b4c4b705ae13920b3cdef0e9237b20aec0a909022dd2082c249020a0b7202dcf77183e33e402d4155983e10641cb41459eda3e0437041318b062eea057c893015d04560f184230841044676282a51d85042e010801f0d69040606080cf159502b600c801b0d69016e2c1899a8047016c1138023182a2b3a031c537168e132454d8aa08047308401187b300c615cc60d8111182a2eb425980c511d6055439c810703e22a6c3d440638046306c60f864b00c6305c3ad80ad184103ae568820c815b12cc38f827e80c730840118c1f0c96192460d81110966018c60f802315be12d42e283db0925018e0df87b30e3e09fc3ad81d1020e0f6c254854f09a61ba2011c05b044e305401180cb06d5008e01180eb00b6305401181a500c602b2075cc17005e3082056c6f3097a31aa011cc21015a008c3b98899183e306c02d8c15175a03ac6068c1481d72ce448c8507149e23ac0be884d12ae26244b08bdb046608d41268c890d161a443208a4f16721a4402c82ad0d1624644988049096a0f1406583db08ce107c03f832b074902b60118c1f182a016c60d806901961c64606848107b624cc6108b39034a1dcc44c8bad149e23ac16087cd109a26245ed8c6b0d16094c0008c62804730847bb805b1bb2371460a8405015a18bc23f816f150a092467c847b0d020dcc2578c1f01d6160c5378c171112393460d85cb1d5a233403485bf02620404730810b1eda3e0434d84e50d7230342058fc11fb209246e28c15119a3ab46ec8e4d182e22240858f6d1f021a6c7e0909509f6412483481150046305a08ad0371f6a12aa075cc21183e016c2c18f77049230546068f631ed63e0434d8fcb1bb2371420280ad0c5e11fc0b78a8519f213947eb86eb08f61a041b984af14de1af460b88891c9a306c2e58ead119a41a40348365212a0454730810b08161b1c075837f175e008e2a783db0196305c0d284a90576168c56c80230ace15c42758c0303ca074a098c1a509a9045638f88eb175a24640d28609028a153c08a8a1e821b294c188410b8aee3154336410588fe06e454240fd821a04144a340f1897602e435c86bf0b61035e50d90951015022660b8bad17b6073c348820910620a1203bc1770e39016e60a80691842016c03b8155183e192410b8c1480ef) (q (ReplayFast.packedGroup 6 0x1cc20a2c145004506064d6816c822b08141008207040604520bec5470c0105b65e3816c82bb05741b041798b5e29620bacc510e6618520aacb5709f605520b7c1b7019105b647e8a73134105862c18a6e82ab1b140aa415d91ae2a2a080cfd302022f42031c12511ae018a06bc6b710521afc06b4155823641841ad857b021905467bb8c1f0b061aca0a4cfe905dd051e7ec8fee82833f5c35d413b9fae3fba09cc67f0d29049e23d86808237425433b410fa12a19ea086d0950cf1041e54d875c81431ddc05040438ba2010a082c01102b9040e49d8c1e81eb1c1c61040f184f209aa053c6d3014d02de05b8c1480a726ec02940898ede0222057c0af06e1031611981a8817702ec17a40b583ae016a057c36108d5020e45986cb016101ee48980f480c706c4638403189761ae2011cf630105002e01889f7001614c401880630072002c018802313ee069406588fd020a24341e68481079e24cc539872f0bd5018e3978c1e806330840058c1711de1572005cc21001600bc60b88eb14ce1c3404385730072306c5d680cb090a019c5e381850062179c031807b075e2d1c55288490ed6143c47a89470c520e343e2868b0472139c000843b024d01ee49989370e5d00c638681c1097e150a005cc210062306c01c84270046425405781a511d602d4824807b181a3d8c7fa8e6109f616fc1299069206e157417d800a80f72eb44d68a4f0fb22f1c60f839503d6043437388310e9a0652005cc1f0b063ddc60d85cb1d5a002c34a8e4d057e11fc0b786ad0d6622247da85411b8a0de4629807b023603c205ac1a509a902be01c8c1f1842306c60b88990ee61d6c0d98507020609fc1c6868b070e2c9a018c0cb06d600e45248a3b17be28d45208bd9148a00c42b98c21085e021c0bd80c500c500c660d803900462f1c3f18c1f11fa041c1f984090432262c0878031015e2a6c2668781021a1a8405a8442815f306c01c8023183e23f42748967034a02bc56c8c2111fa2f1c11b8bad11d60e544d081f71092198a083cc1f11fa306c5e382370fc6305c44c877316721d6c283810719d605243538c0d02722282018c4b509a1008e0188022826b1b8c459878c82372734124819d1db1043e5848ad5023d043660f8a7312320d72078cf6b144603c2083cc1f131e05f43084105847a0582081c71f072a09fa05aca19183502c6324872d0a5501ee60d8ead0b96099a01fc93d0a7500e601f84a9007215746104039807200fc25f84bd1006305a01fc07b007e157461040af967614fa03dc039182e039401c81b70606191a037c061035d00fe0378039036e00fc17f873a807f00e405788631102308403780e51836157c01f8c1f01620d9421b852100f6178448d82c08163216401c40af807202bc110806e815f308401c8c1b084e2162037c3db0072039405880af182e1d1403740b18902112a057c8ab0071029e3cf89a280d7153459d808c80870c341704039984200e403588ef0ab900e601c804301960daa02cc4bf0e4d00e660b805900721fbc0218be10dc61c3c6108a950dc62f844dc80a711d600341308b3b0a9e23244ef861902a1029e3718be10a5e00341898c1e80b3016402180cb06d501660218c0d00722f84057889900d6010c08d8c1f0152308402c85c9014e009c14940af807202bc021806b182e032c2408c2111d6031c054830b026a2a545cd81a50236307c0158b270b922bcc26e83db0bc224cc2ad865f020603fc0b68191128102be60b806b0086046c01c8c2113722a545cd8c1f008624643db8901149e23ac00681910e39029e03580430b922bca052cf63183e3ddc2c186228143217c290406b87b6010c01c80a117c212041e740598fde2efc5cf87651546051c44c89b9149e256c4c183f10f1a20dc34586590cba01ac40880590f562032050cc21183600e4213409994f224ea046ca4f00b100e601c8c0d008500e601c8099011a1724254840281331574610408d9842010c01c808d005e307c2ae84a9159e1dd460d88b30fc622642f98a4f096624643ce827f07b6237c426898f13122aec64d408d9842010c04680cb06d5023601c889918361f8c2ae804309520f6c2d18481019601d41c18493011a092c12685c104f61c7417c8545180627d40a181db0631023625483db0b46120406580750706124c125824d0b82132438e877d0ace116c13489f5028616f443c40839ed6288a039c8b50be9017e17e8510807330840218c0d008600e41ed8481079d00e603988eb175a017c60b81a5149e02340528c1f14f2246401c809915361b7404180ae81330f6c2e484928107293c4758bad148221b201cca4f014a307c48c805f14f20f6c039808d11d62eb460b81a50086004c0588a9b097a1b743d080af01060edc29680990e3200e40f381ce813312f460f89190b92293c4758bad0a2608fc05380a101320552041c4bd0e3e293c53c86e31232292c4dd83db0b9223ac5d68043168e25545528c630ed60a1c07d8513047e1b6c0538481010604ea058cc1f0e3e293c53c86e31232292c4dd88eb175a06943c2890d154a318c3b583c7016902be03183b70455029603988eb175a305c0d28573014a247c4908b47143d02960468a4f00e6305c021847d0ae623ac5d681a50e1a1cbc03185130132029c20d408d80e623ac5d6805f182e069460d87b31166) (ReplayFast.packedGroup 6 0x39341b086890d5a1acc75081e3183222247308379026e2cac537808b178e1aa460f88b30d9602c453f88fd07b627f44d683650532246425089931086283c509878101462ba454d88390722128a045c055178e2a54051819880ab3fd44448f6319663b643a080230352069c7da8fbe8053305461088eb03da017c36581e3013630640d2872f0ae6231454d8b4707b600a460d85c90f1e2d5402a86ae80533ed40f18c19034a15cc5a38c21182a022c23e83db1f963d8c6e184051d32049c06681ed005e39341b086890d5a3a8429d8555118a40dc3018889013641a46598067060e3b64639837d097639841bc802d0052027c6288ead022a0ed2016c1a5005a31fc17e832081af23ac5d18b090f51022e61081ed1832078c0d28573168e1cbc54d88c50136017c1ed847d0476305447586cb01ae23ac0f9823714ea26b42b98a610d9622cc35486cf178e27b403386550116199c3c1882d081e1e3c50185850796147407e40d7983617243c78b5500aa1aba04dcc2111d630540f6805f0d96078c54a8b990136025460c81a50e5e15cc46285870f522d1c5858b1303b61aba051cb0d1781027e35b84fb20923d8c3a08f6b0172035c4148ff506da05541058fd31f7e04b42bf409b984200ac07a405f982a308453088eb03c6306402f809f0146307c0d28c2114c21c740bf87e50c7a18d427683cd184215d42238a95005613845ac873880bf078c60c81a504a640dc6e184051d32049c7b18cb31db2110461088eb1f6a376483481ed182a306c756806318e60df425d805f1f96026c60f8f77014a067459581411c9a013c7b5802302d23efc1b68fd3025e12fc25e8c7706ca24640aa85b3029904be02f8fcb1f6a026c75681e3183232cc76c8c151842307c0ce8e4d009e008c7df8fd3034a094c81b8dc3080a3a640938f630882018c639837d097602940a08f6b1eee2cac0b4836d07b6306c3018a611bb241a438e88fb121a15543f285710c6a04bc56b81550afa082c627836903e1028e25f84bd0bde30841ed85c9020a31dc1ee878f151e064c04a89cb0eb1027e18581a50e5e019c21d8573097a028c5a385ef00ae13b4427863d013e1114040414d8416313c625840b029a0da40e941f183a6102a097cc21152a00ac2e9409b80be12041ed8fcb1f6a370c2028e99024e3d8c0f18c1919663b642208ead00c631cc1be84bb1836069412990370c0630546108a6111d6376483481ed0e5e019c21d8573005e08ec54d84bd0dfe0c1c5a3853b1c9a27f41b281f3011615540278ad706460d147b58177017215f43c58475025e026c2eb8bc50b3616bc3bf8b55085a1984414866d03e1026e2aa81a50db219a41d7809b0a22030c17e832083e30db465881f0825f15cc03381a5030e20ec0fc827f038a0a24233405f83c630646598ed91d5a018c6398c1b034a094c4448c151842298483481ed03ea12041ed81a511d61cbc033843b0ae608ec25e8cbf060e2d1c29d83650bde022c56b841113b604bc04e805e83eb30842df8fb51b86101474c81271ec611041be84bb206e305453088eb1bb2307c052819d0d723934730804f01a6008c2058fbf0cea2ff4105836d02aa2a540158b99035e109c45284d717ba148444b831481fb03f439441b591d6305452a81b4830b2cbc0c241b5913e1d6c0da833083e33efc18b815483db0b340f141a79ed6129c83481a70b7e05dc0b4838314360dfc0f3d03702a9078e60a8c17184206740f18c1f005e30620f2cc15182e06744008c1e834f41a435c8bfd1436069a0f1ca071831069e1bf8155070640da096c66d111e03ba00fcc1b182a295448c812c8033006400f41a19d32392c75684751836305c56182aa803f306c00f82a118ea3042021c5710085065660a8a51034e305460e86cb100e124431040e7983a039c45e406d9b8601b44f38e991b86392c1b08ea1182e19440d080ed01d502fe7258dc3182a02fc0ca41a19d32370c72583611d42305c60a806d034219420efcc1b0ff62efc4a6819994fe23f44d880830331075e2548b90830b3b144488999006e06120ccc3b11325064e18580a9020a0a6c2d6412d982a305c44f86390c4a044401987770f0211b409683328223305460b86390331018e6ec8dc3080a3a640668c150d1229940c98063022230fa057c2d303ad01b674c8e4b06c23a8460b80af06d22be42158e990ca22be403680ea83b70bac13740ef9ef2123c44580ee815b3f4c0568bd083633b0c76285bb1332211c18f4193880a3a64066868914ca064c031404f9d3237640928ea11d6e370c0278af9091e0014158814d08e904de74c80290361013e0928ea11b86305475b8af9091e04440ca404b918604dc027804b04d9049e066812683b308a41138974836b305436881b483af0b6c1e0410b933613cc08580ad05622be20e6c1cd1841074e74c888717d2073432941d194de137c2e688d881a73a646e1837918a2034c60a41cd8222247449f41bf97ea0a120aad04902a906e6091865c836320ac31b8362835f2f5c2fb4145828a3efa0d4cfb500b5069e4dc840c82cf059c62241a385662cb4504419f829a068a0c8cc1706b205c455981cd0c7a1112069c76101a606420cec8eb167214f2098cf770262307a0cac56308e9064e0a682b083233a643368a330345062e7da80a4818f1204063418594e2)))) (q (q (ReplayFast.packedGroup 6 0x26e25d814080f70c9409840778e120022038c1351839003e007810480b3005c02c406f86e60542032c18f02a1015e4d68b40809706fc61040339d5a392c6e180d303360682016c26504be273a014c92300f5008e070806e803f2f1c0514009803e30540048540803f007c00480391831001605f800502e9007e5038c188013306400f8c1f00ae0024610822f183a012c0f28c150052089c60d841f034a008c2aa860320d2231481b8573168e22246e184051d3203340da8e4d06c21a2454282491ec6049c76c844106fa3dac25381d11d5a3a8475b8fcb1cc20de46288307005a3ed404f40238ae614ea00fcc190052015c20f80091b86101474c80cd182a30840ce8e4d06c21a2454282491ec6049c1178ed908820df47b584a702c205dc60e81e51f9622240d2801f004605a48348253206e0db40aa8c4f0816398460a8c21033a3934025891914aa2724004822f183a27f476c82271d5a306c74c8dc306f23144069866d1bb21f8404d401f9842002402b822f183a012c0f281a5083e246460a8a5511d6089c60d82290ae623145a3858f03e619a4465895f003e246460e89fd0dae29544ea8a4b1376048c3a6878301ae2bec5e28430803f012c004822f183a2f7c5ec85731232305452a89c90dae089c60d823504662904108801f034a1cbc5a38a9b097a119c31e8213129625644b189e50d0a328c0ad401f80962464004822f183a089c60d8c15182e007c14f8033176a02242184033982a012c36b891914aa18e444f8b390065015e02580091842015c11383651835015e0048c1d045d012e02580090466306460f85ed069231da025c0291b86101474c80cd182a30840ce8e4d06c21a24004804b150a09247b181270d5a0df47b584a709be05dc02b8c171fea30640d28065004605a450d837f20d2094c0f3406598320f6c60a8c21033a08ec60b404b982a30840ce8c1714c2012c0048c1900ca109c290802b0b2603d4377871c80cb306c113405780ae0d3460c4057982a30840ce80b1182d012e5038c188053002411480a1013a00a460f8c190ae6089c60d8bc7046a08cc6448c150dae295403b81a50e5e2d1c29d84bd0a2601940258c19034a089c60d8bc7046a08cc0ec8187051607e2025c485010218c42f7846700ae07740e381c503920be402581f900e2061c282826d02ae1ce404a8483058501de04e81e5184100a660c809d014202ec11b8009044e306c5e3801f034a305453988fd14aa24644e4823500522cec3c2879b00ee144c6168739050e1e0c35088f113862832014c0090142027405d8227182a306c0148a41184224645e386cf0b1e05b447583ef03e61d3405140298142027460a80291841007e60a86d7182e2ce400f40bb8176307c60c809d09aa021c61040bb9832027405084b5123215b460a86d714aa13540d281bd0c9e305c44f8110816312d42688c188143370c2028e99024e3d8c0508ed908823064730815d001203343448a8506fa089c7568c1b1fea027460a80b1183e3ddc2c18b2b14de02ec6108fb50b7e06740528c1704921ae444481a500463efc5fe8a1b06fe41a4129903703ea077c0aa40bb983202c460f8c15096a30840ce84d1182d02c60048dc3080a3a640938f6301423b642208c191cc205740668689150a0df41138ead1d423adc7fa809d016202ec7bc8b2b18423ed42df802f0976042c60b8e4d0d7223144448379206e314435f80ef1f7e2ff450d906904761cbc2c881548177306c5e38c190ae6305447e8c2114c21b3c475808703662d1c44e866904fe1d345ca40b19832027405884d9182d02c60178c2080fb1cbc03e83b281430024117409d80123074117408b9bb223fc0cf405f860629ea02ac305091500a636b81ea801300a460a8541001100a60048c190072208a004c00903c630640d284d4801300a40048c1b03c630641ed83910026114c30185a9097a306c02183db0166120418580a90bde1bfc12d8acd151e02740f740298052307c610805f182a00240f18c19183617241ed802b034a298459f84f5030e015438b8003040a017420b8b5908e1015654a8a61177a12841a08903076e18d43f2853a801300a460f8dc3182a30840ce81e303da306402f800900aa00a460f8c2100be078c0f68009070640dc0458fcb0b063ddc7b18dc3080a3a6409380cd182a067472683610d121ab43598ea1183222248348cb31db231cc5958a6f1f6a02940a080a115360e447568e6106f21d047b5802302d23efc1b68fd302aa082c0f88c4e814300a460f85831eee3d8c6e184051d32049c0668c151842067472683610d121ab435981e303da30646598ed918e62cac537808b1f96017c00489191f6a02940a08a7902060e0c81b83db1d42069444490691cc20de43a08f6b004605a47df836d1fa605541058c4f1fbe3f844438be909f2312c2058a2d0e021e04051805d03a6175c756859509ea105c0834055983e160c7bb8f63080a3a6409380cd1c9a0d8434486ad0d663a846598ed918e62cac53780551cc20de204dc185111d00264598c19034a305460f819d14c223ac3658a95173206bc05e80090446109c5df87fb01421b245fb827f0f06133c05d8b0b160e2c240c88ab10d5e111444b86b10c6a10c45f68a5b1205022e0148c1f1842017c0f685831eee3d8c6e184051d32049c0668c15033a) (q (ReplayFast.packedGroup 6 0xb2c0d5805d003e0624029818c800b3fd47da80050ffa018c25e87dc800b3ab46ec8dc3080a01fc74c80cd1cc202ec3448c7300ca3ddc27d8c151c96001402780b500621afc362809f06b604340498b5714362ff406b81a10cda022c0b3405d8036305447a8a87050a11844ca83ba80af006c60f88fd001200b622a804d005a2792009c01b001205ec60f88fd182a1b3c365808300ba00240bd8c1f0902305400d8083178e089c1c8845300262a6c25e85af0bde028c5f98057150d017602e8c150036307c04186a914fe1b3c5e388fd135a0a640c089931086283c00f894d0f022a643a689f306661034325821917b2138a02ecb8706d60e9c22c80e301be04a4095851309261ff438e85b7081e170460b839d0a360ca444f8ab9072629ac61689e5030e2a5c3a681fd0eee083c31f40439836089c0048c5d07220f6c059845300862b5c25e825b053a0172054c5ab03ad029e00d88611309026e1c88013097a1f7203fcc150a82006a03dcc150eb600a2030cbd100c101be01a8c1d00163062036cc7d039501861b68fd30d8a082c0304063897e1462030cb57013e024c086835a8073222c7e5803880b7012464e405395360f8a01ac035183100e601c80cf008b3f2c7da8c21105204ec0568c4a80733ed405c888b1f6a3084414813b020213e201ac1b700160b22019cc2113721074273807e805b006c60f8a7311fa30b466289e2804b0eb428940238952287200dcc1900121fcc00d8c2080432be455e80248037006c1178c1d18320024010817b183d0086077871f003608bc60e8227183630545288c19046a008c3ad889f004212f42898393050e09fc239863d09d900866e18405003608bc60e8c1900723a6409382271d5a03bc60d8fb50046034c031802f1db231cc0378e611bb21d6c07b8365001208cc7e580210e3a392c2a9804f00b6026c01681bb16de0e2c2db85c120920182016c0090036306411780ef044e306c38e8553183a00bc1b280391db232240648537209215c403085b70b3d008e00d8c19046a002460b8023007a144a011cc190012305c3fe401b80363082010c7fd0011006e00d8c1f00423064599802f069210ec0734021982e006c60f800913f6306200dc035008a2a6c25a802101de1c7c07a875b00a600cc0118e6101a6376482484bf097a002460c817b1db2370c20280391d3203341b28fcb1f6a03dc00d80ef01ea008401a875b01ee1c7c0298c15113e011425a8a9b00461b5c01683b71832259c004401b9c960d84344806518e60de4036805b01360f6c37f8ad7003611741db857100c227942e484f4809b00242ab81a50f3500ce27c8089014612245e28b3716620f6200dcad71f96370c2028e99019a392c1b0868900ca31cc6ec837900da016c04d803509f640dc004882906da1b1404f835b021a024c5ab820b1fa6120418386ff0bde035c22e80330b9202a400d830b001e0132016c739121e2f341428cd90ede12243dd87b10c16203c40985d480430f6c60c80f50012305c022803501de0d944b3857115ae305c0d280090aae12fc25e803d05d21bfc2f78459151e030c01681cf08a60082022c3db01de03d402280350eb60d944ec80f701a637647da85a90b4a002460c817b00463b646e1840500723a640938fcb094a1e442ca90491d5a17040318c7300de01ec60c87fd001101ee725804f00b6026c73080619c963ab47bb8e9909f640dc7e58dc3182a00cc06b8fd3028e0db4362809f06b604340498b57041633bc7ef8fe1110e07345f48673144e03ac03d4053982a227c36b8a510c6611cc1658109005101160048c190ffa305a01fc9ed037209fa011c0f5182a3064011889f006a1d6c0db80ef0e3e294407b8053097e00fc1c4828700c201144d2405387b630540778a510e3e03d436b8c19004600d41b280d3196603740db85370ae2159c1db89d90b5216943ad80f7113e05bc18185950bae2f34029862b124a029c1658069029e039407c405381a6305438f874d13da18ec029814f015612043dc404584fe18f4239403f982a294438f86d7004612f425f880301ba1ce40228a9b0eb605bc18181b706ca00fc1db8ced01fa2a6c2448b4681fb0a1407485af0b36175c282831d13c201844128028807f2b5c39c82d305b606dc004890f179a0a145e28bb501121dbc2448add166e2cc461882af007d03de60a86d714a21a3c05b89ef02c619aa06ecc15113e18cc08b84730eed008e1818009182e008c0d680dd0a262b4a07ac8231831034e38f8c150eb61fe415e403598420f6c60d8c190b92317c0598035053a02a418582a30b2a166c25e825b0012010c02ec6ff05ca0acc1c9817c808b06dc1794035801200d460a80ef183600ac5cc8a9514a202cc14e80a906160a8c2e48c5f00120f6c26e80e10086000c022805d115a03a406984bd01ee1bfc07a82b3036e05f2069cc150e3a034c59e887c806b307c2b9803480f72a3403d40f5983a30543668be109de0652077c0ef097a12fc63b40ef983200241ed83a90e3900861cf89ea8037008400d82270616172405485e4804b065c0128559091d00d660d8227061612342e4803481c3306c11385c90e2d00167308dc31c960de40028c1881af3ddc0a240d39892308205fc093021902ee202815d18310286830810e81274184049409fa0d2046a04eca6f0281) (ReplayFast.packedGroup 6 0x364fb8056800b004c60d800d000a00ac0128a45146a2904610802d00ae23ac01380391082144a01cc1a509aa2f1c3fe83670f0a14dc21283b700721e0436c402d834a0f3449b856f17ca10ec29b8187008e307a015c9f700ad009e0488179130100960088c6a800b00144d68c20800b015c4fb80cb000a0b9c0d2802508720f341f383e9126e059441788c91842010c0f58121183e0204380802f03a90096006800500ae08dc065801318362f1c0d28c2111d607ac60f85ed010215cc2428067005e2b141918b47093600940b58a4f00ae23ac17381a5055a08040ea802b0086251c51c89a10a1d00961d0843b004e1b3c0f9802504fe27b409989f90f0611ba013cc1f090a020402b88eb13ee009c4fb80cb05ce06941028041122200b40ea80910b5e093c52c40278506023c03e8c1e800b00140d284d4800b1b94373874d0026306c5e381a50caa1e0c01386d915fe0edc5a38c21178e291c51b8a3d11d6268439c8113003600146064027807218c2006c02700ae2f840068c2103d600f2006c00d184100f63978c1e8027089c0d284d5007a016c02b8c2100be01842d789f7002500f602d8c2100be017402b8059034a094c02d88fd14e630844d6803d00ae14c44fb8056807b2324397890d0f0a1ff44f185eb126200f403480f3009a1d3438c882480c3308447589ad02e205cc47e8a73034a2a9459d8b470f0a1e6c2b98a9b15822c3448083b11232278a02fc71f17c2218464f405d80ae16bc5b189f70025016e60f857300ae208429888fa8027002c173805b14b2144c009405b81220fa4068807904e60a042cd405780360012029cc1f0b063ddc7b18fcb1656062c04e404f86aa21441428b3b00b60cfa025c5af0eb2057c48040398ae61d5200bcc0f059d005659c808c8023004400a8513009600e400b404b80121ff460c40398022005428987fd1831005e0258011002a144c47d83b7002e00e46108a4f009e004400a85130e5e3062027cc1f123223ac307838b009b23ac00880150a26005c1e684930bae307c48c8a73135a23ec1db88fd0db2306438e83f7167601343c081831836304c552404d8bae20641d887db141900e66108011002a144c47d80391902306201cc04b0022005428980170712124c2eb8791003630746698bdf17b23b6400082530f0a14e401c8ba311c600dc3798c188073005c0378011002a144c1c584fb11d615242aa90371f6a293c1c484930b821e447568c1b20923f2c7b182e71d322f7c5ec8aa502e6306437988c900ee307c7bb8023131206c42c1898d1c9a04e421682bf08820bec06686b30d121fa417b8c7315f20294445803900c100de5278c1b183a307c3f289190b1e1f344c4811f086200dc3c08783115e091c1428159007e054c07d88d10a15012e5f082cc808f0edc61640438092011c49840299672293c4758469004628fc436402598362f1c1fd8564803f12a43e3813c80370f6c2d3801b140e306200dc01b1832308465985ce8037010c0128009182a30840728bff003e006c0e1822f183e306453981b719660b141818a7b182e0c6c4e880dd02fa22045f0804d1536013c004801b058a13545a2801f038615c4243851f168e175c39c8c17003623f453989ad182a149c57f804b09121da40c38843167e27843538028809f2b5c029404d808606dc004817d045e0c0c18d85970a6e16942b880528087021460c402396722a942b0876f04ed007e1ed804d000a08bc0048c19058a32cc1818c17063605f400f875b1836015c1808052803f30640028cb3182e2ce4004804d004600146108c1501ca2ffc60c822f058a32cc00f8c17009e006c02189b1173224144534043809a30640028c21182a08bc162801f0036017449186cf008501762d3800480af121c2e1878680a70b4c07281a2809f305c017804f182a08bc029871f0b4d014e06e891300be1d6c04d8c1a809f305c05e802701b9013600281b718310096060802480971ce400d8c15160a0c24441400b801601fa018c3a70062308201ecc21149e00c201acbe10dd900c647587d0805b04fc02082e7122204641d3811c8057012460b82e700da2a4a005c03500163072002c3db183a0014058802d1832305c3bc8c15113e009c00d84b50bfe00242b687f30e4230840158b99022e12245438a6314a22e1a016c41f000b001460c40259842006c4d68c1514a20364076804a800b002460e801b1842007c0028a95005a00f40268341030e031401884bd0b2600941b287dc80631ff4004402d983a308400f8005152a2e64015802700362ef40048c15182e227c01780bd014e1fcc074802d0d9e028c3bb81170096298c1ed8b86805b0f6c60e8c21003e001460b8027005e02f45cc80a70036306c113802b177a30545c383a701ba24144818187167d00962c68024803f002460f8081090a00bc0e08087075e305c25e84bf007a31ac2f7827d079a27fc04b87010731004e0bf83cc800b0f6c76c801b00123074610817b00861fcc81b85bf2092004c0028c1d1842010c113809b001205ec60f801b182a1b3c47e8181005a00240bd8c1f00361c7c60a8a51044e1b3c60b875b04fe0a1c05b80951082144c1c84005800a006c60a8c21183a010c3678bc7001205ec60f88fd0dae29444d6871f0302015c60b80dd113e1d6c03d85f10eee09fc5ef80f30c7e))) (q (q (ReplayFast.packedGroup 5 0x14a46108fb5002231cc44589ad136e26ec0528bd10182014c0228fcb09b63f4c6258dc5041606841bf88bf0d8a19cc0a48375014202fc1ad40139462000460b8c0d184223ac1608023024616bc3ad8a04802301ac38e400f8196031c24082ad001e03fc1d0832b08cd003e4fc80ab10e20be433881fb06560a0a002c3db001e12a424985c10bae168c03a8005044e306c6108a4f083e246409e800d0002305c38f8b3911d61d6c3f9871d058214f41f684450a8a00fc027804901462aac065848102860b8c4fa400f800a089c60d8c21149e246409e800d0002305c38f88eb0eb63034160884d01e200fc4c583ef004602245d18ba707762f7c5ea40058002305c09e8c21005e24641ed838316720014610838311d6000460b8b390e3e0f6c09e875b001e23ac0008c17149e24642d78c0d0045003e2cb8a9b097a12fc24487a1001e0a1c0138a8e801f04f40068001182e00fc6068014800b306c2e480050f22114c3c7800f1536012c04c8468801b00440068c1f0002305c610802f1831004660e801a801b006c60e801118361b9c00689ed0e3e3082008c8ef090200340a58a43148e036c0008c1707b6303422b803300210036000801b183a305c0068c1f184200bc60c401187b623bc22987910b5e2a6c59c8030801b308400d8c1d0dce1b943a6801b183a000460b86e514861fc44c187771076132a003c01f184100060008a07183100060008c18800b08942dc400180ae1fdc00084bf0ffa000425f8233034a2f946108cc7149e005c0f085368003015c61088eb000a006c1ed81a5001a117c52b843308c6116c009827d0a2600043c884930bae16dc2e080c3002e001c5d38ba311c628f400c8c1f14ee1c743c28036800f00141ed800d0026144c24985b700ae116c23185c10186175c3c88c1b119209f4008845f0866295c61088eb034a005c5d38ba30032307c48686030486001c3c2858f00e610c200cc57313220d242804017802e308447588c9034a015c129871d0f0a008c55287e502e62a4a00bc72f183d004e4fb8056801b015c1ed877c800b009460d82270b920a3c0128c1b000a015c610800d0b5e089c2e4801911d62a541ed897d0026009460d800500ae0f6c61089b90b9225f400685af003a240456f84290802307a009c283002600bc56f8c1e80271c0417381a50025003661089b9000a009460d800d00ae08941ed85c911d62e64477802b02e605ac0b2897d04fa089c00b834312022b7c2148b51183d005e6108b99152a2b0458689b91836002c17380510006005a015c05700160b9c1388c850a1a09ba009c665002500961b28c2080270b9c0d285150e29) (ReplayFast.packedGroup 3 0x306c2408007079d000e02b80cb06d6308400588ef07b6000460b801b183a015c3be8be1084e2e641ed8a9508be00a400180e11831002e0008c17003630745f08057138e002c22f8a570cbe209c61089e9046e2ce42b5830f087d002e0058c1f00ae00342c48cfa801b002c60f805707b608940f480d5088d002e00d8c1d00be3082003c005006a281c2138c20800b24641ed813d000a004c0028a410016107c824858307b6006c76c80011c960afc74c80cd001a305c25480a90e260e0c2498c1b1d5a08a411a82ed0bae01c417c8dd91cc223340658007181a1df40928cb7018e19c47bb8f63001e1a243f480650042)) (q (ReplayFast.packedGroup 2 0x2e0058c19000e15cc02b87f700760e4c28985368007001c60c8c17001a305c16680070006306c5548365184100364fd80088017001c60c84bd001a306400384bd07c215cc246806706920ef4005802f184100363978c16801715cc60e86ed045e06dc02a80090bb202bc163400780ae0f6c60c8c1f0006) (ReplayFast.packedGroup 1 0x6108c190002015c0028aa9183d000600d8c1d00ae0004001873d182d001602b800307b612041e74003800a002c004800700063064376802f1841))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a000002000000040000000000004080800089004000020000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a000002000000040000000000004080800089004000020000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a000002000000040000000000004080800089004000020000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 74, 84, 87, 91, 107, 115, 122, 174, 205, 229, 231, 234] 0x4a000002000000040000000000004080800089004000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
