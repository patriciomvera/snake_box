import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1706d929e)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1aa1742a845) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x107131) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x104a07) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1822fc5d89f)) (.fork (leaf 0xea1b432845) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1722d452835)) (.fork (leaf 0xc21742d84d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de39c63867)) (.fork (leaf 0x1a224446889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1da3446688d)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15787e)) (leaf 0x1e22c457891)) (.fork (leaf 0xf21642b855) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023846c8d1)) (.fork (leaf 0x13623c45883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61ac3182b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1722d454839)) (.fork (leaf 0x1021842e859) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1d432855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62bc5588b) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 54 7 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1538f6)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1ae17c2b853) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x20220430841) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x19631461883)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x10815d) (leaf 0x11b806))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744a893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e234466851)) (.fork (leaf 0x1e61d439863) (leaf 0x12b826))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d22e454889) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1e62d459893)) (.fork (leaf 0x102159) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15a2744680d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b43282d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe619c31843) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13e2744d81b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be3646b857)) (.fork (leaf 0xee1cc33857) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2b45282d) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x176ee65ca)) (leaf 0x15e2ac4782f)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xde19c31847) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2dc598a7)) (.fork (leaf 0xfa1742d81d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x10c16f) (leaf 0x12a824))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1622a453889) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x2b9)) (leaf 0x1e22c456831)) (.fork (leaf 0xf21642b819) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239462865)) (.fork (leaf 0x19a2444688b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x19231c62889)) (.fork (leaf 0xda1ac3282d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15629451883) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac32863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b22644a889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc39857) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12222408809)) (.fork (leaf 0x1da2b45582d) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 56 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(start h 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1558fa)) (leaf 0x1622bc56891)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15224444809) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ca324628c3)) (.fork (leaf 0xde1b43582b) (leaf 0x12581a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63dc798b3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1822e45b8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e2644b893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1d439855) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x5602c)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e62ec59893)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x15e23c4580f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1a23346584d)) (.fork (leaf 0xe21bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b452825) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ca1b432863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17a2744d895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ae34c63897)) (.fork (leaf 0x106a0b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1736df2a0)) (leaf 0x17e2bc558a7)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021f42e83d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca1b432845) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xba16c2a81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c53867)) (.fork (leaf 0x340580a012223846010) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x18ff1862e)) (leaf 0x1822c456891)) (.fork (leaf 0xc21642b819) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da3a472865)) (.fork (leaf 0x1962ac45883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43584d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844e891) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2ec5983b)) (.fork (leaf 0xd619c32863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1722644b889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3544a855)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11620c05803)) (.fork (leaf 0x1622b4558a5) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 55 6 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(prev h 63 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1548f8)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba3546689d)) (.fork (leaf 0x14624c41803) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a632c61883)) (.fork (leaf 0xd219c32849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ae35469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x5)) (.fork (leaf 0x15e2b45588b) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e62dc598a3)) (.fork (leaf 0xba16c2581b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15e27c4888f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d63346588b)) (.fork (leaf 0xe21bc35867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0x120890))) (.fork (.fork (leaf 0x10813f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1dc2b837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xee15c1b817)) (.fork (leaf 0x1da2b44682d) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1528f4)) (leaf 0x1de2bc5382f)) (.fork (leaf 0xee1642b847) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235464859)) (.fork (leaf 0x2022043f841) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce19c31847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023c4748d1)) (.fork (leaf 0x17e2844f88f) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742a81d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1a233464851)) (.fork (leaf 0x1021c436831) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x10ea1b)) (.fork (leaf 0x1722a452889) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x63e)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xf21642a849) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ca31452865)) (.fork (leaf 0x15a2744888d) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43284d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1662ac51883) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619431823) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21dc2b837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x13a2340e80d)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(finish h)⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x15687c)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1101df)) (.fork (leaf 0x1922a444809) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61bc35863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1822844f89d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1722dc54839)) (.fork (leaf 0x1be17c2b84f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1b2354698c5)) (.fork (leaf 0xea1cc2a835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x6a054)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x16a2cc52835)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c53867)) (.fork (leaf 0x16224447889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3346584d)) (.fork (leaf 0xde1ac3382f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ca19431845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17a2844e88d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021e434839) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc558a7) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1508f0)) (leaf 0x17e2c45782f)) (.fork (leaf 0x1aa1742a815) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021f43685d) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ca1d436865) (leaf 0x122894))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ea2d452895)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1a228448889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x19a3144684d)) (.fork (leaf 0xde19c2782f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x18bf102ae)) (leaf 0x1e22c457831)) (.fork (leaf 0x1b21642b855) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623c45883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844e899) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1722d44c839)) (.fork (leaf 0x1021842c851) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63bc758ab)) (.fork (leaf 0x13225c4a889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea35462895)) (.fork (leaf 0xfa1d42a835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 62 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e6f52a6)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c23746689d)) (.fork (leaf 0x14622c41803) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19631c61883)) (.fork (leaf 0x1ce1dc33827) (leaf 0x124898))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63d4798b3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc217c2d857) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023fc778bf)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1762dc59893)) (.fork (leaf 0xba16c2984b) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2b44680d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b42682d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe61ac31843) (leaf 0xc8589310))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1762744d88b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235c63897)) (.fork (leaf 0xee1cc2b837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1da2b45282d) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 58 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1776e75cc)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xb215c29847) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c23646a859)) (.fork (leaf 0x2022043f879) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x123896))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227c4d897) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2dc53837)) (.fork (leaf 0xc21742a81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a626c49883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021c437831) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d22a453889) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2bd)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b21642b819) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2744688b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43582d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15629c51883) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619431823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b22844c889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21dc33857) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x15222414809)) (.fork (leaf 0x1622b45288d) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 56 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1857032aa)) (leaf 0x1622bc56831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15226444809) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d61b435863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x14227c4e899) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1822e45b839)) (.fork (leaf 0xfe17c2b84f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1de3b4758ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e635c69853)) (.fork (leaf 0xea1cc32855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe214427849) (leaf 0x5b036)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2d459835)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c638a7)) (.fork (leaf 0x12223c46889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x10f1a5) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca1d432863) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3ac6686d)) (.fork (leaf 0x17a2844e895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e43b839) (leaf 0x1308b0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1422741081d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 60 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x151872)) (leaf 0x15e2ac5382f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23646b899)) (.fork (leaf 0x1021fc3b86f) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca19422825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xba16c2681d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625449883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x2b5)) (leaf 0x1e22c456891)) (.fork (leaf 0xf21642b849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13a2444688b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xfa1b435865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227448821) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f62f45d83b)) (.fork (leaf 0xce19431843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1422644a889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x108175) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x14620c11803)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(start h 2 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x181efc2a8)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1ae15c23817) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x18628c41803) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a433865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe16c2b81f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e635469893)) (.fork (leaf 0xf21d439855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7)) (.fork (leaf 0x15e2b45582b) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e62dc59833)) (.fork (leaf 0xbe16c2581b) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3a473867)) (.fork (leaf 0x15e27c4788b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a2334658c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ca1a432863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422744d895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1dc33857) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 59 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17aeee2a4)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xda19426845))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646a859)) (.fork (leaf 0x2022043c871) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xee1bc33827) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023c4688b1)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2644a893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c234466851)) (.fork (leaf 0xee1d439863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1722c454889) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf21642a819) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2b44888d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d232462889)) (.fork (leaf 0xe21b42682d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15a2a4528a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619c31843) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c69857)) (.fork (leaf 0xfe1dc39857) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xde13c1780f)) (.fork (leaf 0x1da2c45688d) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 57 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1887092ac)) (leaf 0x1822c457891)) (.fork (leaf 0xc21642b855) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023846f8d9)) (.fork (leaf 0x13623445883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4e821) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1722dc4c839)) (.fork (leaf 0x10aa13) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ba35469855)) (.fork (leaf 0xf21d432835) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2e45a835)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x14224446889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3783f0600bd1742d05603c)) (.fork (leaf 0xda1a432825) (leaf 0xce595242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17a2744a88d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x15a29416825)) (.fork (leaf 0x17e2c4578a7) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 61 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x150870)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1aa1d42e855) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021f43a85d) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0xea1b432825) (leaf 0x122814))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17a2744a81d) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17a2d452835)) (.fork (leaf 0xc21742d81d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c53867)) (.fork (leaf 0x16228448889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da3346288d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x129822))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1578fe)) (leaf 0x1622bc48831)) (.fork (leaf 0xb215c2a819) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023846c8a1)) (.fork (leaf 0x15623c45883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ca33462845)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844e899) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f22e45a899)) (.fork (leaf 0x1021842e851) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16e27c4b817) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d432835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17def42a6)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1ae15c29847) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c23746a89d)) (.fork (leaf 0x12622c41803) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1bc33827) (leaf 0x124818))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x10915d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1a233448851)) (.fork (leaf 0x1e61d439853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023fc778df)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1762dc598a3)) (.fork (leaf 0xbe1742d81b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2744680d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d236464889)) (.fork (leaf 0xda1942682d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe619c31823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1762744d893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xee1cc33837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea1541a815)) (.fork (leaf 0x1da2b45288d) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 58 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1776e72a2)) (leaf 0x1de2bc5582f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1c23646a899)) (.fork (leaf 0x2022043f87d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde19c31827) (leaf 0x123816))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c5786f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x16e2cc53897)) (.fork (leaf 0x1ba1742d81d) (leaf 0x11a804))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a625c49883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c43786d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1722a453889) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2bb)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1b21e42c857) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d239452865)) (.fork (leaf 0x15a2744688b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43584d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16629451883) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd619431843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1722844c889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1322240c809)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 56 7 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(start h 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x184f022aa)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19224444809) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12589a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63dc79873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1822e45b899)) (.fork (leaf 0x1be17c2d84f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2644b893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1d439835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc214427849) (leaf 0x5702e)) (.fork (leaf 0x1762b45588b) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2d4598a5)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3a473867)) (.fork (leaf 0x15e27c4780f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1822f45689d)) (.fork (leaf 0xea19431845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021e43b875) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 60 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 90 [89, 94, 82] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x173ee02a0)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c23646b899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1d432845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac738af)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1722dc59837)) (.fork (leaf 0xfa1742d84d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ce31c53867)) (.fork (leaf 0x12e25449883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1de1bc2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ce2bc53827) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x2b3)) (leaf 0x1822c456831)) (.fork (leaf 0x1b21842c857) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21b43582d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844e891) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe619c32863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b22644b889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x102175) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12620c09803)) (.fork (leaf 0x1622b45582d) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 55 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(start h 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1816fb2a8)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba3546685d)) (.fork (leaf 0x18624c41803) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c32829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1722dc5a899)) (.fork (leaf 0xfe17c2d857) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21d439865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x85)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e62dc59893)) (.fork (leaf 0xbe16c2981b) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e2444780f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d63346584b)) (.fork (leaf 0xe21bc3584f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x17a2ec5683d)) (.fork (leaf 0x107163) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17627c4d81b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b235c4b857)) (.fork (leaf 0xee19c2b837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 59 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 71 [72, 79, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a6ed2a4)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xee1642b817) (leaf 0xba15426845))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23646a899)) (.fork (leaf 0x2022043e879) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ce19c31827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c4748b1)) (.fork (leaf 0x1be2844f88f) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13a2644a893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c234466891)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x110a1f)) (.fork (leaf 0x1d22a452889) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21642a849) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2744888d) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b232462889)) (.fork (leaf 0xe21b43282d) (leaf 0x12781e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac33863) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1dc39867) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xda1341680d)) (.fork (leaf 0x17a2c45682d) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 57 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1568fc)) (leaf 0x1622bc54831)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023846f8dd)) (.fork (leaf 0x11e23445883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844f89d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ba354698c5)) (.fork (leaf 0xf21d432855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x6d05a)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1a224447889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17a2b44e83d)) (.fork (leaf 0xea1b434865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2f45089d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021e42c839) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xda19416825)) (.fork (leaf 0x1622bc5582f) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x172ede2a0)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1aa15422815) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021f43683d) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xda19422825) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23bc738af)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea2d452835)) (.fork (leaf 0xfa1742d855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c63867)) (.fork (leaf 0x1a22c448889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x18c7112ae)) (leaf 0x1622b454831)) (.fork (leaf 0xc21642b849) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15626c45883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21b435865) (leaf 0x12681c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422744c821) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17e2f45d83b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1422644b889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1aa3144a855)) (.fork (leaf 0xea1942a835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62ec5588b) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 55 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 62 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x154878)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1ae15c29817) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x18622c41803) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1a631c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x105145) (leaf 0x1f63d479873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc217c2d84f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2744c895) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61cc31853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762bc568ab) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xba16c2981b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13e2444788b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe61ac31823) (leaf 0x120810))) (.fork (.fork (leaf 0x10613f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17627c4d893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1dc33857) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x13e25c0f817)) (.fork (leaf 0x1da2f45682d) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x152874)) (leaf 0x15e29c4782f)) (.fork (leaf 0xee1642b853) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2022043f861) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4b88f) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x16e29c4b837)) (.fork (leaf 0xfa1742a84d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a62cc49883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c436851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622a452889) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2bf)) (leaf 0x16e2d459893)) (.fork (leaf 0xc21642a849) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea39452865)) (.fork (leaf 0x19a2b44688b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d232463889)) (.fork (leaf 0xda1ac2682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16629c51883) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f62ec5983b)) (.fork (leaf 0xe619431843) (leaf 0x11f80e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21dc33837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x19222424809)) (.fork (leaf 0x1622b45282d) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x185703604)) (leaf 0x1822c4578a9)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0x19226444809) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4e891) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe15c2781f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xea1cc32835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x6704e)) (.fork (leaf 0x1d62b45588b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x16a2cc52895)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239c63867)) (.fork (leaf 0x14224447889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x19a32c6284d)) (.fork (leaf 0xde1ac3384f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xca18c22825) (leaf 0x121892))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ba2844e895) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e43a859) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb215422815) (leaf 0x14227c1081f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 60 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x176ee62a2)) (leaf 0x1de2fc578ab)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3783f) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd259d338))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1722dc53837)) (.fork (leaf 0x1ba1742d84d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a625449883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x108a0f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x15229c52889) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x2b7)) (leaf 0x1622b448831)) (.fork (leaf 0x1b21642b849) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1d2394628a5)) (.fork (leaf 0x15a2444688b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x10d1c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14e29451883) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xce19431823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1722644a889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x10a175) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x18620c21803)) (.fork (leaf 0x17a2b45582d) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 56 6 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(start h 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x15587a)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3746689d)) (.fork (leaf 0x13224444809) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1aa324628c3)) (.fork (leaf 0xde1b435863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2d84f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e635469853)) (.fork (leaf 0xf21d439835) (leaf 0x12c828))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x87)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e62ec598a3)) (.fork (leaf 0xb614c2581b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13e23c4580f) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a23346588d)) (.fork (leaf 0xe21bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1822f45a8ad)) (.fork (leaf 0xea1b432863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be35c69857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x153876)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1ae1642b817) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b23544c859)) (.fork (leaf 0x20220438861) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x18e31461883)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x10615d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e234466891)) (.fork (leaf 0x1e61dc3a873) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d22c454889) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e62d4598a3)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b234464889)) (.fork (leaf 0xfa1b43284d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1822f45d89d)) (.fork (leaf 0xd619c31823) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17627c4e89b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc39837) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x188f0a2ac)) (leaf 0x1822c457831)) (.fork (leaf 0xb215c2a849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023846f8d1)) (.fork (leaf 0x15623445883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e634c59873)) (.fork (leaf 0x1822844f891) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f22e45b839)) (.fork (leaf 0x1021842f85d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21d42a835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xc21742d855) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de39c638a7)) (.fork (leaf 0x16224446889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x10e1bd)) (.fork (leaf 0x1ca1b434865) (leaf 0xced96242))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1c23646b8d5)) (.fork (leaf 0x102a03) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba15422815) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc5388f) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 61 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ed40978270852306443b187b10eb50a1610182b08507110c21f8188850307345d9427f899616a2132ca0104c9097e12f89d104cb28140c54263982a2222130c3e107be061212fcbb9139a055c4e8425d879e0f2c0c241f797760d6c0fb425b87520ebc0c44259a09241620ecc1d91d4d095e0ec8ea484ab0764751425383b23a82128c1d91d3d069e0d38dba849f069c6dc424d834e36da125c1a71b6909260d38db2835f06bc6d64243835e36aa120c1af1b5108d60d78da6846706bc6d241b38366363a118c1b31b1908b60d98d8a845706cc6c442298366361a113c00b1afd08860e08d2c842f0704695420b838234a2100c1c11a4d07fe07a8d0a836f06dc67d41fd836e33e20dec1bd19d9070e0de8cea835b33740e181ad199d07ee0e18cca80c32eb403041f996be1ab444441f7890a11ca0fac3db030907ce5db857703e30cec1cd41e98e7e1d045e341df92762a7452f406b80d606120eeceb91d76076e19e8bb683b33a6c0008e9c83af124c23b41cb83922eca0e3cbb300ba2eda0dfcbb10fe631143f841b59a06341404cc6af01322ee2057c6c3015e2ed20d9cd83032236120d7cda11b4604f65d9813d0f1a2ed20d5cdbd1b7e06a60ba8bb2834f36bc0ca8db081fb35c46b78bf51a8d03de07e8d5a8017002c6b58d5b033e002c0d881c11ad603dc68e8d2d1a7e002c0e080f51ad603dc6b68d531aaa351c69d8d2b038e346a0cfcd3117e634ca07bcd5b1a262f9c68a400b839603dc0e08d2f036234840df8d11036e34040d481a7035606bc0d9819f0016415c82a8c908017002c64f419f833e32b20d9c1b3196d06be0d78cc4835706ac66a41a7834e33920d4c1b519e503de0e081b101ea06dc0de8d431a8a34cc6968d1d1a3e34546868cfb19da075c0d681a9199a333c6648cbd01ee32ea0ebccdd0e3e33620e5c1c1036203d46ab8d591a8e071469f8d2d1a3e071e6858d0317c234120e2cd471a622fb469941c3838632e40c68cba838706a465e41c19a46064c69241b181ea06fc68740f58382070c0d881ad0352337c6708cd9199a333c6648cbd01ea32ea0e1c1bd19dd07060db8cfc837f06fc0de81b519e106fe0db8cfe837b339c0018ce8836f33d40c78cf6836b069c0d88ce2834f06ac0d38cd2835706bc0d58cc2835f06cc0d78cb4836706cc0da905520a6323a0dac00b193906ce0cf8caa8363069c0d68cd0834f06ac0d38cc0835706bc0d58cb2835f06bc0d8905320a232320d8c00b193506be0cf8ca8835b069c0d48cbe834f06ac0d38cb0835706ac0d69051209e322a0d6c00b193106ae0cf8ca68353069c65781a9035641348258c868357002c64a41a9833e328a0d3c1a70352413c8268c888353002c64b41a7994a067e5d68ca080172ea464940098012310c005419d80123104005419b801230fc0054199801230f40054197801230dc0054007801230640054005800a2f5c0034195800a2f540034193800a2f4c0034003800a2f44003400180022f3c001419180022f34001418f80022f2c001418d80022f24001418b975e2eac5e14189975a2ea45e0418797562ebc5df418597522eb45de4183974a002a0c0cb9d001505fe5c3800a82fb2e04005416b963a002a0b4cb170015059e58a800a82cb28fc0054163947a002a0b0ca3b0015057e4b1800682bb2584003415b92be001a0acc95d000d055e4ad800682a72564003415192ae001a0a7c955000d05364a98006829724940014149923e000a0a3c7a1000d05163cf800682871e6c00341418f2e001a09fc795000d04e63c98006825b1e44003412b8f1e001a093c7530005049636b800682471b5400341218da6001a08fc6d1000d046e367800682331b3400341158d8e001a089c6c5000d043e3478002821b1a2c001410b8d0e001a084c685000d041e3418006820b1a0400341038cfe001a080c679000d03fe33b800681f719d400340f98c86000a07bc63d000503d631d800281e3001c31c800481df001c31b800481c7001c31a800481c3001c319800481b3001c318800481ab001c317800481a3000c3168000819f000c31580008193000c3148000818f000c3138000818b000c31280008187000c31180008183002430c800a817f002430b800a817b002430a800a81770024309800a8173181c00440b78c06002205ac5f5001102ce2f980088163166400440ad8b2e0022053c4c30011028e1a68004813f0d2c002409d8692001204dc3470009025e1a1800481270d040024091867e0012044c30900010216183800081070c14000408185f2000203fc2f5001101f6179800880f70bc4004407982a2001203bc14f000901d60a6800480e7052c002407182920012037c147000901b6087800080d70434000406982160002032c10700010166064800480ab0314002405181860012027c0c10009013605f8004809702f4002404981760012023c0b7000901160428000808701dc002404180e6001201ec071000900de0368004806301ac002402f80620002016c02f000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x7360e68d1689432c0c56e449f81ce083c24a449d84762ffc11f449b927e275224ccff9161a3fea24bcf0b07623c3224ac18f079e0722249ce45115e391a248cf5d140e3d7a247ce81042e39fa241ce531caa39147238e39182e38c223fc899176911c65dd847117d611ea220cbb50bd6029413441d183a22eca21ecb5716a22f1a1d0c3c308ed0b5e23b8c2708e1089e5dd847f094e11ea112c9690cae2622111c7b10f6e061a10bc2d712262ed20ffc225044606120e2c4b109661b0439441c187422eda0d9c7c50f8e061a0d8c18d0c9506be3b88bb0834f2ed43c088a9113903de220843d178903d678583c11e19002e241848f034e06bc0db8d9f0366085c0ff800b01ea06c40e08d7f1ade360469881c501ee34cc6b886ed1a0903de6858d1f01ee34cc6b887151a2903de6968d1b1a5635046a980f71acd07fe0ff8d3b044e03f46a74217844e03f410b8d531ad2002c6c0448f83563722241cddb1b9508c60d58dc6836f08c4241820b1ad206dc10b8d54890735f41058d631ab635ec6b88bf71add082e0db8d511a9e07140dec1ad1a6d06de0d681ff1a7906b61058483091e06dc0de84790359123e0da8d088907073468c4479976e2ecc66c805f19ad11d674680071d1d11ce76380051d9111b65db8ed517760d9c76b44679f1a0c8c7c744659fde2bd47f84461a0322d7480b445fa072067481d4221a0820024821421783fe350411081cd036234720ffc21708be06d40ff445f839a346a134c26917690a3e722828f1c8d073668980af1a290726047808680e32ecc0e48071039911765ad8859168d1166199836106150d66000835908b1116e5c58af115b1116618a830a88af1a9c444403b891e121401d870c88a32bb456d444d8dba194c325444b935a1a8c34c44498db61b740c344478216062a222cbb90832320c4e9442194be31ec530441993962ee2099cbb50bd604cc1cfcbb5073e1056052818882672ed409983a288273d747af8375143a2ee2203cb4119062d1a0fac3d703e909c61388bb488072dcc5a04097885e025c21a44018fde2ec21ffc72d022a0ff639b818a87f70814103818487ef2d645a443f58a92154c5e243f3840e021a1f7c5290a5606221f6c4e709ca06121f5cbb706460e921f4c9991346062a1f3cbb913a231ec4e941158e5a045439443df939a2ee21e9c5b509a216a21d1c27704dd0e7e134826d00e60e6613c8188872f1d243a58bc6872b2a7c54d8a99153a062c3a18745178d0e4e7e78aa11fa10e4650c8a1f03150e3e575896715b10e2e11c8bdf04790bd62f282f486df1a8c3844345909a21245e3433f909621445e3433d97662edc1a0857f05f20e6c0e48093059b01c40c442c1a03e17bc810412b9802073a020caa3154e2f1a01ec2e5168100ee3548bb88073259c4c44035873e2eda015cdf91c1d00a6722827d1c8d00965d88af30049009e39c873b064100965d9838b008200f401d802900560094013803500722ed45db82bf05820e7c2c581db062500e65d98bb1050a0dbc0958303176e0afc1cf858b03b62a4201acbb3004e00941c5802b006a00e41668bb1008200f401d800300520d145da833f11ce23ec15482ab10da244c1c78bb7057e0b041cf858b067a2dd454a831d0316046c1c8438f804e00940158029000600d401d803d008200e45d8838b068a2ed45d9833f11ce23ec154886d0556244c166818d176e0afc160839f0b160cf45ba8a8d152a1e1c18e818b0e6a1ad4387889f0db604945dd8471069e061c1ee838f17710e4635a889e871f24cc4e9433f859a0b545db82bf05820e7c19e858b16ea2a5418e833f03150d165d98bb7068a0b4418d438d93aa2ee21c5cbb709522eea1c3c7af070b1d943ad4371932a0dc21c1cb53178d0dde801819920090a1647388fb06ee0a121bfc19b17890dde60982a8868b2ecc1688bb305020be42c5834486eb3d742228f5e86e31cec522436f976604ec16881d285bf239c16f4357968a31d45a4434f977611d46178470869b3cbc7a2434b9f32065c7cd4327a0460c9a1a4cbbb07b211c21a3c8a317690d165798308867f2eec354833f17710d0e1e18bb886832edc2bf839e867f0f0c2384329936a0b72096c12d20590c9e096902a85f70bec5dc432595362a645e3432389722eda190cb7116d62f1a18ec15902ba261a18dc2ab18220a9a18cc8e70dbe1c2a186cbb111ce0c32189cb750f022a32186c7b502832ec43f781410fd90c0e1818bb086131ed45cb8adc825704ac5d8430789522eda182c6db0d310c0e0a281430fd50c063b5818a85ff28c417ec47317750bee2068c1f081d0be65d9857f05010bde7e7852d1fa10bd610485a8825b409c0cd9028825704ac09687ea85e721c4437818685cb26cc17242f18e52315c39542ef824a062a176c86b10d2061a175c8e70dbe1c22174cc3108e50b261648bba85cf087c15342e59362061a0e9c1d317650b8e5da88a318e6226a16fc8fb04220aa216ec47117750b563848c570e0d0b3651882cb88ea2eea142c8fb05090b265148a3117720b1e1e18478858b24fc5ac8a5a84bf097c5dc42c3976a219c5ba889885832edc15f8c23073d0afe1d18bb68573066c2fe42b789622eda150cbb111ce1ed415042b192662622150cbb10cbe2bcc3f6429d976604ec2bc81ca85372ed45bb88988527)) (q (ReplayFast.packedGroup 6 0x7d22f9c655036117c65da8277025e16ca2f6c3950b76179e32c851c8bbf0b4415941258f661ebc0c341238faa1f7452d40078246049400345db8cae06c22ebc13709e902361ed80d7011917565da8279014a09aa2e9c7af0709173e35487350e19172e5318a6112761db40c545c394c2056452d45c191c20d1e3da88dc83cf0d1c633850a83c307840f382828b7b06141fd81108b772a7454f818a8b672ed41378be904e104ae5d9812b050116c63da8aed15c100fe1ad80db007d12ee26984ba8b5b2ee42dc808f0811168e18b830a8b3704d427a459989c613840c2459789b20e8e2da85a8811b02ac04683a2807f00fc0bb80328b2b1b9c0de459382962a322c7cf691ed60dd47a88f331e79095e7e982568a6f3ec47e245359f623f02126cfa71f0a0932298cf611ee508ae1158f528a5f3ce47a9452d9e723d32295cf111e4d07760ee8efa8a533b9c77d44759dce3c02236c47508d914967258e5e8a47392c7324249849238d2275ce1f1c69123e70f8e3a846708cc70744739ba237aa232cdd11bc9094611585371e9d08ae11585351e7508ae0fd85311e5107ee0fd848f1e2507ee0ee84731df907760ee81fb0456094475841dd83ba3ba20fdc46503f614bc73b446588c214b4730446186e214ac7264371849214a471b42498492149471042498466148c7084233835609246fd41ab835608cc6f341ab845206ac6e94197944a065c1b8430593661a840c788610d7a0c121c3c19110de0e1a22fc58f09d5019e2c78066849f17fc2e541ad835a093a0e1c1ad1abe070c2328d76845306b4114845f1ac10dde1bb84608aa70ddc2a9454b8a96154a2c8cfcb1fbd16367e68fdc8b0f3f2c7ee45839f5a3ef22c0cfad1f7515ee7be82548aeb3d6c7b745719eb23dba2b7cf5b1ed915a67ac8f6c8acf3cbc7a345659e0e3c722b1cf091e3d15861258ef283b339ac0ec455f9cda07622aece431cad156e7208e568ab3390c72c45579c2e38aa005c00b1c0d093e6af8228835b093c0d68d38849f34d46a64221a0620882121d02f044108c68189034839b40bc81a40d381a637ba005c0d3001637c20dbc1cd1ba9034e2ab8231049e090c06981b71b39155e0e68dd88aab07346eb4221a0660882096d0250259118680a84608aa7404c23044b3a02212ca2a8d00f09650dde7f683768a973fac1bb44799fd211e22a1cfe708f1095e7f2825688cf3f8c12b42559f160952129cf8904a50d2e7c3834b08ce3e4a1a5c34b1f3d14de79b85359e4a14c6787848f9df211ce0ee8ee484973adc12542419d6a090211aceb3046911b6757822a83bb094423684731d5a077475e447388e63b2a236c46d1db1076673e81d8840339ec10041fd9cf207f223ace7503f50946297825108ea39cc2478e8288eb11d4748452f9cba14b6724852b9c6614a670e85259c1a148e6fb82499bc608ce0d58dce845335d40e141ab88ca06ac12482331b2a35cc11441ab83563702232cd5d08bf34d46a441b5999206d212cccc70369088612c822108be40fa110c221208d096612c846508be40f2232c22120890dde1bb900108ca3fda1bbc377201511e623c8fff08ca3fd223cc3772011095e12b8ffd08ca3fca12bc377200d095612a84671f2d09561a58fa284a7094c2338f9484a70d2c7d0424d849a119c7c8424d86963e72125c24b049a0774762424d88e63b4a125c46d1dc10906120824b03ba3b0a125c4731da109062368ede846b08d412081dd1d8109062398ece846b11b476e422b845608d40ee8ebe846b11cc766422b88da3b6a0ecc1d90456123c745422b88ea3a62100c2570402123c744420188ea3a5a0fec25503fa123c74341fd88ea3a520fdc25303f6123c74241fb88ea3a4a0e6c1cd049a034c6cc8240839b06ac6e241c38386092c11a822b1b2d070e0d58dc2836b08040e681b503fa070c0fd8478856f25ac15b82dc822306440b78135022106760ce8b8b173d021e0c7808d010d116600084588897063c225444d831a11321c2c19107090fce0c780ab010d0e8e0c783f2872f2ed409783a2872b2a6454d8397072914860c8816d026e04421b7c6e306dd147e0c7830483932b9c5818ada81bf037c0c780a90792083c0e4451d8e16313c38845138552302415640cb8326032a288c8a11769143e44e8bb48a17227c5da4007800e2472282c7f5176110262048bb88a07000449544ff83362e2223dc47b177511de23b8bba89fb064c36c44fb939e2ee2185c001061513e6001868889eb0644088440b88162ee2206c40d177110462088bb8881f103c5dc44ef831e021a019c18d0065073e0e78bb282ab06540aa41998332166a263c1910eb509ae1358bb484db09b45da426f84de2ed21cec39d176d13163f88bb089871fac5d844a38fe62ec21d2c7ed17610e6e0ce8b9e845b0e945db420b87362eda004c009174d06f60c78698833f002430840d3845a034c6bc8d6f0e7a35c2069c4a30416356c0cf820b1ab6128c06981bd1a9a34d410081cd036a07f40e1847903f6331c5ec8cc8833f351c6a5819f0379034e69880d31a650da61b08369030913065ba8867080d12fe4278264897b2ecc0b7813503950c6632f8318897713540c244b99426286c5e344b795ba31fc56b447988f2336a105c20b1ac51186230901c8967118480d44a3841635920dac1b51a0d) (q (ReplayFast.packedGroup 6 0x2f123d3c65f13111e965ac8b488f4703a40c2476d8b761db452e47a18ece131a3cfca9d12922a3a34ec69d030d165e26b84d903090e8e1d1859709ae06123cec0e709dd1a7606480c510aa1a723cdc93f0c0515562aa85808f33017c5d94047808e012411d47979eca1e563908f7506950cfe6f9833f1be91e4e6f981ef1be9109e2138f4884d709ac5da405180a2016411d404d809a015411d47918e1a311438744bf9be637d433084be8f1f05140c54777815e1b043bb478d96ca0e6a281c9310a050efe49b850287770eec1df8bc48a630efc5db424d8a6209323abcbb302e61d5a3c5c76f15da296a1b3c367176d1e265d8865f11f60e923c2c09f03111e0e11b804f04791dfe5da8e2f09261df671c8e4e8da32ec432f86d0873309dc1cc4777819609e45da4775879a1dce2dc85a88ee31dac52d476981ba1bc2241ce55090638bc71c47618b762a4a3aecbb70382308401a45a386660f142d1475b96e60fda338c6710c7e062a3acc71f1f6d1d5e2bf81ca8eab1aa40c545d782de175a3a9c13d09e910ce21a8c2108651d46484847e85f32edc5d980570afe00d402182f88e9f2d643a5474d91ce2ec23a5ca5d18be298a3a4c86716ea2d2a3a3ca1f0b761d16001844f03110e365dc893716b20e323a1c94b0a051d065ad8b4a8d4b1a940c3473f96e62d2a1e8cbbb09120f4430a472596ea2d022a3c5470c011c8e5148a3117720f0c23d43fd8e6a0ff2361c72d18a21cc203bc23700ee08ea348cbb10ede2bb41d2405f80be2eda30cc195031515ee5128a2f178d15865dc869109f5126624c86188aab1b0c2bd424d9f4a1b0c12642578932095a233c49908cd0d2e361834a84b309642aa446d8c6a11b211ac6350469090631a824083bb18d42b040d384b2034a0dac1b504b218d40ee424984b206d4124437184b206d41b84251836a18d412c825083f706d412c863503f63c9a230c1b504b2118472f423384b206d411941ab84b206d40d5422984b206d411440fd84b206d407e45578016155a115c2590c6a06d4115454b8932152a1bbc49906ed154e24c855288f3126423c45438932150a2c1cfa50b0516067d2858084a71b0c12942558d863dfc12a47219f4a3ea238fcfa51f551c7637186e5030d1c6e517839a8e2f05b40b881848e2b04ec137471382f205ec0c247058052394a381cae315d22f1a380c4a905b91bfe4d589ad030d1bf62bc813703951bee5ba86f996b22d12282cbb10a0a317c20046f797720f0c14182fa8deb39141468e468de7219c5bb8b4087432eec24483a08de30aec28942d785ae2eea376cd710e7a35ba374cd310dc234ca0e1cbb91e6a0dd40e146e78b76298236cc187126e299236bc17305a20aba36ac93d03151b4e5d886530da323d41d243ad836a09641198de087570eac1d68bc48d9f096c198822c8c9f199c32781b08d9b2ecc168813b03a11b2e77b8bb71e323c6c364c4971dfe1b1e7718eea858f2eec24482c68d7704b42a883270d7506b6484886503591b16579861e85d30ba4165466395d62b7a0dbc1db07d5002e12c8dcb036e002a12ccd91035e364a0dac1b50cc60962361cf8314623e0235dd037044106de0db80d28caf195c1128153131515de2bb85448c472eec06e862280a7287c20c402580a6009401946b5894a11f2357c92d128e140a0a8c15115251a9649a8a5a8d3f0cec25484388d3b061c3c382908c47188c5dd40ff8e5e03fc394469996ee2d1234bc7370cb61824626870a8c1f2ed435a860e8d2b1ce439d8bc68d271cd435a87328d23313c1c6468f8e6a1ad4397468d8af2151228fc6bb0a3d1a2e47a865f05a91a260b9868785b20c6a342cbb10cbe2bcc11181408d072bbc0ce4681862e0cd233fc98b02a6262219ac335061505460a88a8c8b5717442d585a88cfb2eec1b18471895211c233dcb59177117e65da8b750bf118b631689908cf31b044524677876e062233ac5e30b510cde168833685ef3f647ed82f71f7e3f0a339cfc31fa907b66f981ed1be919c672288b91c8d19b66f084648cd323bc44441c39e7a3d447b241ad8d7611fa07ec1ad01fa070a332ceeb1dfd19866f988471be907e647a81f88ca33f3c5598fd088ab3d7422a8f5e8c973ecc7e14649895218e416e4647839a090a322ce1b1c45190e2db85a88c83088c318463f9c8a22f472343919eba0e447af463d95e62b6208fc38d023e0f7a31dc9330a0518e61b2835f0309086e10d821d030918de106820f030918d675489431d5518ce49f8a648c631d74263462f815e10ba314c8a70c5118b6624898e8bf32ed445485f88c57131c0c34629915a2f1a313cf551ed1189616c833782e60a9a173c33706150b4e16982e68c47122417e4103874a040c251462182aa062230fc22315b118767e38fd88c3705cc5d946198a96150c0968551039a0c9c121461785b62f1230acbbb08ee30a417e46139c4638e2308c84f0985183e455850a8c1b296c0a18a62821719744c5810b0801182e32881b0820b2bac49f8989020a2642304c65b0e6e1c3a303caeb01b5181639a86b70e5d180e32f8aff131118062b585448bff28a432f85fd8d5a23d438441098212041438545fb8e6a1a9c38640db8b76172a01dc48d0e6a00ea06bc0d701b60612135c26b180209b22fcc7810a2117de5dc831f087e10422fac17902f6) (ReplayFast.packedGroup 6 0xefe35181bc809b06241cc8095009a014402380ca83ff07fc2cb84f487572eec1e184a905e10d1e5dd84b10c720d3a178cbbb06a61f720b1c2030bbd053e48486df0e5d052610b82d10a1504065cb89090dbe0d1a05acb9703662424044c6df11b9017e02f8967011102ce7b28f6709223d2429640a797621964080408990b231cc4338213014e017c0448bbb1fc21504370831b042e0aa43b682b5057a2ec4618853f059628c40a78bb305b60efc05980a717760f0c5dc805f0f9e18ea059cc5707862ee41ed8c310f9e169c7f0853f0a7205240ed894b041608b45db805b03ea12ec032874f15da2a6c1fb8b590c060e3454f819d17220f7c1d883ab0f9a026437784f908a60d140b182f1015e10c405a80b304710efe5dd80a718620f0c5dc805f0f9e195c31d414f9fc2219c04486e10d122eca044c86704262ecc0448769177502267f0853f077e076c02f8539014e053c1058bb710ce084c3e7866f0a82137c5d9805d09aa05245d88089055e1db42f38b8b164a2e445dd874b07862a645dc85610bda1a4c48184b88bcf029c2d387cf18e60fdc5dc83c3177502267f0853f077e076c02f80890a72029c0a7820b176e169c3e7866f128e137c5d9805d02922ec426a831318e6085c34985e715da1f3c7f08b8b164a2b1c5c88bbb0e961dc43b083c3072a0ffc32c8bb90ac2058c3eb851c8bcf0fdc5dc83c31775137e5db814f0416137c02d8bb289bf07d45dd414f98622eea044cfe10992219c2a082130a7e029c04483bf09be1f841548bb115da0aec3b6805f02921f3c5dd87df146230bc5dc838d16b2053c3b883fd0bce1f6a3f0c7a317751f7e61882ca8fb71f3c51887cd185e2eea3e6c14917720e345ac814f0eaa0f7a1dfc3bf17750c4e4498312877f029c3e7805f077e0f0c5dc466f814e1f3c02f866f17760efc1e18bb88cdf029c5dd8c310caf076c3cc8fe10a7e14e4105405f80be2ec2189c7811122195a0e3c9030e721cca0b0c1c70395017e05387db1fc2029c04482ed031a017c022818509be12ec576806910d6088c33787cf0b4e219c639853f0a7215043e683f717162b445638b910ca61b845dd81b101ca193c28186d503b61cd418987d5152a14740b087d68fb72ee41e18bba8f9f0f745dd405f9fc214fc02f8bbb07ba1f3a02fcbb31fc214e429f82ed10ce19bc2a0821305520aec329886b04461b743ed81b10a06076c02f81f30eda029c2d38c730fc22e2c5638b91069e2a543ef8bb88fc30fdc1a78bb88fbf0e5428e47db9fc219bc05385a70a7e2b4438f834f0cf51f4649e85608cdf029c6188bba820304042824593818e1f42281c66f041500d6337803486271a3c39a82170d8619bc0e540a79fc215044338213177603b463988690a7e14e4053850301ca137437087df176e1d74254822d03b61e6423d87db15960c4c2c947df90ce2eec7f08541042603b4053850301ca137437087df17610c4e44883128fb7031c2c087db177119ae2458bc4862731cc1898a8d152a224c33547df85da3f84639886b0a7e14e41118653176e1d74254866f045a06c40ed8acb06262a3454a8893112219ae54e865787fa1cca281cfe1177614fc5db84a905b903b615d80dd0551029e05382ed12ce2eec7f080a705da14fc07687db176e12a423d40ed9776195c0748fe101ce12ec1f686e1014e03b41768c7310d214fc29c8bb90dfe2d6449b858107ee140c2b081db17162af45c88bb714c612a454f839508f6082c51883df0d52062c33586c31762058c3eb85ec8fbb121423d47db946212142e28bb08faf23cc192465797763f8429f82dd09522eda2e2c9350c05160637f83be81db2eec7f0853f01ca12b416e40a78dba25a45d98bb11fc22eec32a818d0a7e14e43db8af30362017c5db84a905ba11ec105872301ce029c1be8333065e06141128657131601a44a183c10a6224fc3ab8bb905b60b3c243858101ee025407685c503111f5635487350e1d1b565ac85bb0dce1d3c3b586d489bb137426f87a28b8b06541fe41eb81ca1a220f1c1e303d60a0a076c40f0b8a0264076870e8b8b2ee420585c50b011f46111844c881f2ee42078be308211f3e18382dc8f9b084c7f085410f9a0aec15447cd81ba2eea30fcb590e3d1576576861e8ab315742ac8e451c8e38f47188c171c5d1f2e5ad8a5a8f930f0c5dd41198e16046438442b38576084415947c38022005c0fa8333095210ba38fcb4318e62d22290c11d0a4118d65dd83d70e01160e78589a11e1916065dc80f7178a16fc205425584aa160a11ac2550b0107f60fe823481a7034c70145838e3e160a1a5c71f1f71092e1a58f611eed0906120863504963bd23e0c2411de11c861208eee86970d2c39042539ef6094a3d1c0e70f45162e2c58bb28edb23ec5d846d996b21b6219ec2f90679168e06c876c8a07251c281436986d2061425d85a28d030aec06e81730bbd0f2e1af83cb0d011efe0748bba8dfb05bc37e463b92ce18ea2ebcb59168517265ae85c8866b0d8419a43c589a60f1418b845887e7137c2eb4359843a039c1ed83f2835b06b45da4339899a0f5c19c835888e70964239469f87861a7a3decb7316911eee579867e8f7324fc57589888f672d642e147af90ba2d0a3d6c0e905f91be64d38b730df10cd626e83348f573de4129403380b600ca3d4c2bd056a)))) (q (q (ReplayFast.packedGroup 6 0x31fc4c348db8bca220a462c6b709f921561fe885507fd0b063d58fbf1f5e0e4c160402b8056123a2b3cb8b16aa2d22233c54308ce159a461c13f07f9214e78b885291372bac3e28801113523061a98470895b0f6425647fd8ffa10e245fcb8b15de23dc38d48b787fa112438746438676190a259c7951fb23ecc2a18fc306ee3f5409684b2860f0d9c18341a798a2069a45ac1950ddd1496292846c91630d2c7e3447d89520d4c23e44ad895a2eea292c8950a4922be168876d055d22b677f88a091570d9c2388bb6915310d40148e4e914f399c1004307860e0d223fec04b0f0b010c3c245af8b5e16a21f0c3e10ff9228e052827291433c54429489f96ea0bb420341e983d216ea10cc3671139085610a8219030922765dd83d908e311c45dd436786ce2eea44dcadb18da2b7a44ccaeb0cc631b456d489786661e8a04bc26b012e0e6244ac02b09d5224e1e1881b85061052323c0270a39160e7858f0d0b0626745e3442f9eba3d7c22a842e895b12b407282d68967191c233832789660c9a295c81b0a5518762f2861c889f3bb477f442f943e113a123cf1510a63cf2122c245048e10ba448c7c30f45223e3518800876f3c2c1db8f0c90c32d6443047f9927e1fe241bc857000a19c221ace251c5e1dfc71c8836882b10e421a832f082922365ac8b4a83fb398c0fe488b9a8e356c37682488d771eac2c387591f8e3f642a186ba80c31e64030430b86660c2a321c04b04b518762cb86428583161c3ac861d05811a1e07286868ebf196c4c542e985d22eea08fc93f16b2047a374cfcf15423f42335cb970b6102ce79f8f5101661ba47b2448d8ebe1dec335445988b2061223ec3d9091a037423e41b5836a07ec2958889892e3b8a443c5290a551ebe5af87ae910b2ecc2bf8bb68a3f0bb428f48838be20e7a411cb751045220632c887f8e6e147243ec6a304450406433810090f72ec432f8af30281126607284988c4b03943124879859e0ad4157486587fa14721dfc865077d0b4e07282d28d7f28c417e43bf8d7e0efa1f3c2650d520f9a165ca31059521de23c86ba90eb03a431b487384061b5a2b3c3770966159a372c9a70dc9002651a80088e8b3d747af84550e8a0e42436c6a30a3d218649f83de903b24f440e40538d52014a42fc5ef0bca0fda42bce451052391a42acc530e6521060c9818a907b07d416e47018f9e1c02413c7911761208e42081868eab215c28f46e986ea3cca2b3c12d064e191a22cc26108b115467df8fc30ea915062a88326893320f45dd426384c6208a1d6c8270dd20eb2160c2c1093114ae2a0852a8ac315042b3434d8a820d320dac6e9104e06d2124c6e9104e09221b8c6e9104e0dc2128c541104e1ba42b0825088c31ba4413846083571ba40d540fd8dd203f2015c8270055155e41385568017209c0058e171c5908ae2a088270dd21584115412d858204b2193c2c1064d214e2a08f2a909f209c70a484d904e384a424c5411e5912965dd8481178a129423d484596ba16dc5a1484383662b82420c787151920fe25880e505b920f6256834883f7209c2a086e91dee07ea35dc2c10aa61aea41dc0291c5d20e606e8bba906f394470d84ea906b2bb43da8ad88467209c3748dcb0465182e333860a8a47148c0fe483396b61eba3e6c11d0f9920c65758ad88b83242442985c0896b12d40cf42c18582407c5bf902085830b045da44839c7e120a417cb97168d078e579830883c307840f180f6905b1c34623871090572d1c1cd832090530a341448188904f38241098e0a8e0b2ed47188e3d0e09209678589991e19208e09e85b28ff717943fd48218eb23f1a40fc2830815207654e8a62903714a440cc52508d9205e296824c902b2a743a54813886e2fa421c48118666082a3bece1b0052388c3be480f976e15fc1aa820a901b0474088480b873216ca404cbb70afe0d8c1054807946211ea402c6e91ab61bb40d54271873209c2114c6e90451128e7128e390945200e3908f029003259c4b481868fff026411b47fd815610ba3fdc4d107b2190a3fccaeb14c508a637682288fc71e8c25487e28fef05cc0b1466b8f8a131a30cca9118fa2a4a240c4810cd5113e2278a190c311fd60fe8e4f1cc51fce03c81888fe301a413447ef83861e520fec56103f911b62b0846c84031584100455f8ac2157a0ecc56103b106d62b081b483f715840fd47ed969a1a5230cc61903110cae195830a8fd712ec2a785448fd30e4c7ec47e785a20a9a293c13b0a4d1f963cc81ca809710e4025842e8fc712141e1847c8fc32dd43c381508fbf28a432f87088fbb3c1436540a98dbe238c46e408784320f8405480868fb712447a446459ca6120c24986448fa316dc2f083d9042216a23e6c5c7046d1e3e5ae8b5b046d1d866f9884f1be9128e0148e4e8207040c3c784a28eab0e4c7ea46ef9e163c3407a86768dcb2d6439f425f84be2ee2348c653030d1a26002818a8cdf08f411c876d0caf0264384425f8eaa097a13dcbb914021f4213ac27b04ea2f1231dcf0b07d23c322f6c787098d179e1118bb08bbf1f3c5a0429d97660b440b9829c8b3f16cc13b839e8b171f5462285ce8ac339c43b68e6e81a7034c6f08de88a833c8c3e78f208a17162c5db44df8dca17ca03ec23700fa08e2229cb5d0b3e2d1a196c32d061510c65d888e10d21) (q (ReplayFast.packedGroup 6 0x1dee49e881482ab239c36f81090f9e1f4444084a915da0552162c90910ce02220aac77b0da9025e3cd8b59172e2d0c1098bb5095204242bf893f15fe0b143a783af10120ea40d78aa10732025c052894f0be204bc0aa47dd87ae244a279c0af0e610ea61d484f28fb32bb427d479b913a1e6c0848bbb16b22bb4473888109520f643bd81228f371bac1a4477b8dbe239c01d847a8ee32bf423645bd8eca296a084caff127e16f4514865f130e239c36f811902121b5230bc12f03110ee61cc83b904e9075609a81d48b7b24fc5cb889d08e21f3c5ac89570e962d0c5a4887114ce24a22d8c8e90fb913ee3b58a9f084113de167861689e70cbc1164321914223041db80f510ae206204dc93f01350696514879a82df1b7c4738141007d048e2dd8a61103a0c02088c10314c101ee09b85d300f6073a01fc8e710c9001e00383631775001e5dd8111176a048c36f88e7007e001c27b84f3095215fc2ff87df01320b441018359071612ec13c805b02dd048e08884cd1769001e5cb84a90ef6250c5ac874b000e04442668bb4800f239c36f88810136205454f8a990b760ff4354858b007614745168a230246001c3e7847a800f0fdc1908901000e0eac27d4155834a0552122c5e9096904463bd8b970981026e3b8865f0a3900fe01f8bba812f13042eb885f042609aa046c85d16be2d0a01fc57f048a00fc60e8954807f250c3a78a9f153a1f644ac89430ef61d3c5508b970eb62d642d8821309820234493885f007e025c0d78950812f044404b403f92b2091401f808d16b212a42bf894312a206bc04d85bc8fb3239c36f83fd0cbe1472310c5eb12b909162d8887110de250c0ff40978952015c02d81f5030a24c404b87d90102300412281a5014a18822d8c7b512b22e5c3bd89430afe16c44ad8b4316aa2d3c4aa84cd15ea307420388e71452197c5b884010632261c0b58694840b0814406495d8676149a1fdc18507f620324adc77b172e256420387fb0f9e269c2d884c1095215fc1688955124e1c0428385010dd6039c14b82a30bfe1e0c498805702dd16c63bd8b9712861d3c5ac85d7168e26b45388a67070a20042d849598ef62ed45cb84c08113239c044495795fe1d94162438b871608e404c87de92ab05cc2a2495382e615120f2c1e5031125465768a5a8fbb289c4a846bb9dd61f74782884f0ac63d542b085750d751d6e4d3875a8ee3197c5148b5915fe1d2c3b8898702ba0ff24a8cb8d16aa0e6a0ffca29125d045e08b812903fd253e0c4825b00ae0e9a4a6c4ff178d0a2e09e81ca850f0a2c14381888cdb0fb42a241778cda372a0b7c17702de0cf24a5c9a1178d19662518186820f196428e81070a09026e040820a8123024404d81c0928f17745e245db8bb61e643ae462f8c5e01720f4ca99153607a24a2c5dd096901763cc805d0e5124b60ed81c08bc72ed42f1813b04d11c565da85e30e29236e46d8bb49257024404d83ea8cdb11cc336884c8fb3008c496477b92562eea318c77b0c6105de0bb820a8fa71f643e98a5a92630e5c4984941875e0e7a498c39f125b027420a43af80ae0ebc3ae492b87b204045da892b06c61b7c47388810dfa2bb4496492f8cbe2bcc4008988925b12a436a847b1462162a495c363113900fe02d803e82ef02040c28177067924a640085b0924f1f3c238484395d6210a492ce4f0401248e0d984b692432a546338a908ea32ed45be8750923f196c39b870a83cf079c5da491d8eda1c2a48dc86716ea20ba48ccf190ac1222e6a38d5b11161bb448bc8190926147a124c51f0492124c40c4915927e264a489c35f0615243e37781930c75242e0c887a2920f1e8c38048ad976e3bdc24b88ac89fb1aa427e42218ce2000c42b412d825a088224cc4991775094e7b28252920b0ff441648df91be1c3247fc7c11e0522d645a863a88b30fb422c439591de0e5247ec6a9140a275a47dc119031523de2dc83c705e90b062aa82c091833bdc5db8eed0b023bfc77184971141090e49b8742839b073412143e18bca0f821efc6a307bd1dfe3bf81fc8e571e6439548a981fa1192431cf19109d216e40c847490933b8c2c0483b9c36388c24788a88e473d5c7b446e396f600222c0c47510a63bdc294451f9c360dc440c883b08c1097e07180d504bd0efe37183be86932eec254834889fb062c13284fc83ff005c00981fe860f0c1c5dd40cf819e030c28f455f818e03442c0410191ce0402290c7231775123642d848c8483133c10685208463157c12041dd8abe07720ecc1d903b904b60968230839b04b40e6456190921582430c8491e85213e4248f4081a7034c42742019cd20802426cdff10991fee5bf85ef17691876104861c8fc70d4c3f1459f8b3e2ed23c6c78d17751f464608bba8eab21845dc411f823e2ee237ec2090ff5132e26587d08b27030c2c945a381c6168a340c4430bd60f0c25480a5067610ea266c2030d0112b62568bba819b1a843aa4087819a021a1e5c4cd0795174e37e8bb28947218c3c385d2816702cc0e14435894610d23a8c7870ea123860d788e08f1b0f3424486148ea32ed436087508cf32df43c38678872b0e542dd86a9105911b6516878c88c3118423648f19e063c62065c095019523be47688df06491aee2aa8f690d7523ae727852291cb2e5c37248e195d624fc52d48dd931e) (ReplayFast.packedGroup 6 0x25a45dc8bbb1fc2188c32a84dd176615e44aa8af51312250c0b980c508921b0419a87a3026e01ec7f0865512d202d42c98bb080f7044c3cc80f90fca01ec0e782db05320fcc0d781bf0da62ec44238092822725a42c98bb0816b24245d981730f32085c38c85d30f460aac17f891c812f2edc2548bba80bf050c4d889b3120e2ecc5dd89a7190a1f3c7f08173012e084c02f8b3910ce216459486dd016a088c5d840b58c1617cc5db83630afe151457a8ae116062c2405a8781151e205205acbb30afe2eec1b1879902e603b432a86250dba1b045dc80b5042e0b3c16d82d102262eec1b18a6b12620b8c08d81210b75046e397870f0646046c178814d0315044e547813d039e024c2548806816b0d8c5d98173055e1d5c3b6813d0e362a3c49881190e16044c0c54097936226cc04b82231761025e7f08143136226cc4838bb3134e2ee464287cf028e02d43c0817f053e07dc5db87271282025a0bfc0b5027a051c0a189b11366241c0848fe0812702c45dc8bbb06c6089c32a809307fa0eac33f409397761cbc387870b064602643b6847b0a0600d4243809300862f1414385bf0475056638d84ee82272a9c34a410989be1e643ab8bb6816b051c5dd8fe1028626c44d989071766269c5dc8c850f9e2a345478bb7156e2c0c5848363107e1b0405a890909be042447688a50f3205fc08985db06460bc20a3cbbb1fc22ecc0a180c5136226cc48389a7177232143e784c70e4e051c3e789a717722eec0ac848901ba18545db415993621f3c64289a7177226cc4838143098e1c9c3c08fe11766025c5db4147951a2edc55b83630c461b0422486550be61e6408481130e3212a45db8363176605cc403814d0e1624e43b68147055e080c2874113976e0d8c5d98173114a051c25489311295042610b82d10535025e32a813d177605cc06283630afe112430585f30f321f94084809702b205744c784a9100d025e1fe818b012e044c403870e8e4f2eec7f08bb302e603145478a95027a1e042858ab7176e0d8c31184490caa17cc3f284a9100e00d433f88b702261d7a263cbbb1fc212141ad847b09522eda0a1cbbb134e2ee43e78fe1176e0d8c0a18485095211ea0a1cbbb176e12a464289b11366241c17287871fc2208c55b8a8f0f9e2eec5db8363107e269c5dc8623126205340c883290e0e1e8c54d882316062c245db8787151e3f841b18acd05da131c0a186c112622ecc0b98ab7158e142c48383fd126628cc48986c117660bb4393829b12522ec2489c855038e085c5e389131761252e0a6893892832eec06e83d0829b05340ac899092732ecc1a0833d03261d7e0c583e90ebd24ce5db873106661e6410549318952201a494c2d11fc205cc17682c50cbe244c4c48695128621cc18d88650eda03ac2044913858a197c33f83fd063603ac32f88f90e15241e7f089691596208a30bcbb302e615fc168812b8256074402b86168063074401881ca91fb0254221840c91f71dbc5ad85c284e309c45da48e98ede2d6c53048c183b6082a0f9cbb7095207ca31ec7b50c7922767ab85750aaa161c2a5812d0a82150c7ec8fc70eb21eac43dc3751ed121965ae85b9168d102628e87110e1602645188408907f20fc5dd485f840605b408e859a908b08442dc8076902b05140a181be901b24d43a142578a6a095a3e5cf670f291d0642e8740859b010c16643b3876609d23cdc76f0f95042e314810a829b05340ae8a8e8c8b388c3828e3f0c891c9602c804f08151c761b3834e8e0f1b8416e443b8bd610ea359c4a90676012a341c367106119de51488fc8bb71a540a7456782fe1a52277c6950e151186718846087f712ec1fd43a98d5200920a4c6b30379044e08d8113029107b604784ee83cb37cc6fa8bb303da07921bec8670e490bf60d782a081af2eec06b848907860bf21b7c20f0de107fe3d1821b0fcd06764768b530d0505be1e685de821710f44a64097864612c43024007800e0d8c5dd40078216001c5cb808d012e042c0038b97011a2eec3758700812f249c2ff40259452197c383400797761ed40858007172e07fc47386df0cbe14742bf87df095221bc3518a2915e6067440085670f9e1bfc4df847b044a0df42ed40078f6a07fc0858b97000e101c47386df0cbe147404b84d509a61f7c4838b4316aa009c57c884502e602642608bb504060d643d182a102de12ec0d78005004a0e641c5416b8be20ea44a0400782d62e5c0ff86df11ce197c514851d033a042c0b58007172e1b7c0ff84c1176a025c10288e70fbe197c28e836f0acd0676590887110de239c3da8af3033a20045708b03004d159e438886f0f6a2bcc2b3880116922b845a78b0316121a521b7c7dd013221bc37f818d06b206120b5c10b172e15fc04b86df03fe239c20384c1176a001c3ee82050fbe197c5148af30a3a16c40138907168627143da89530a9e10040b5898683ff042c5cb84c1099a2ed20aac99d1295049e32f8400821722744738155012e13442bf87b502e6151457a854f0cbe28a443d82a106de049c0ff8801126624e4085871d11f517be1e08676873f04740c2428b84122ed20aac097172e2eec3da808912121bf45da4109842e0a2a04bcbbb172e1e6c5ac81090afe05545a18b490e3e084c5da85ef05a217c404b832f075e0e7a04bc79b16b22e5c0aa871f012d))) (q (ReplayFast.packedGroup 6 0x21401681848bfb2c0c54a42639776098c5db836306ce2e5c31e8bb0856328a415845f78d4e20b22bbcaff0ede1b422b3c54f0aed098e1318bb685fb171c17e82368a43078409544b98a9e15fc2a2427f97620a8408081af04fd01d603a806f03a512761e587a288b70c5c3ee444789521482222cbb9078617da131cbb102022ed41318bb9054a0a8c15081af1766166c5dd87a3062e1f721e0c54f110a15121d2c65f07490efe39a8a0511890cae07d851c84c7098c5d88bbb01d2039c0808bb5062b0f6430e42918a1605aa13fc59b1769098e18a8bb10202239c5cb82a3053e09fc5af885d0d5a0efc148876304c509fe5d9883917762ec40808bb50dd603a4151829710be1e8c0fa827f02ce2eda18acb97062a2eda18ec4a908f50c565d88bb3000e1ed4579896915b10c4632a87b886172e5c20187bd11920bcc5ae86550cae08da177c311065509fe51488e715e6197c3ef8bb701321f742548333093a250c188815107320f044c342339bc2351c376823284c3142c3ae42159dee3c0c2b18f35069a2ee45db8ee31dd61aec3658eff1eba3d7c22a884f141e227479e88b5114107e608e8017042a16dc3c141d78b2e06141308167862a0c2a0afc5e104fd05160a28987063a111a09cc0dd01d617fa082c76f16b626b43e789ab1776188457682230c46116c2ae8adb16722e4409c80dd03f224fc5328167176e12a41e881d7020a18b4112815d0c5604fc0c586ab0832057c33484b883f31f3c09c87d1176d04e63118bbb034a04e41a98bb682732eec3e781390e0e12a45db413997761f3c09c8a2b08f612a45db4139935618844d686230aba2ce43b781f90d5a2e441118aed15b6116c5ad85fd0f22194c315813907fa24f453281670acd057e532844502be0bba311c7cf11560092310c7cf004a19f45db40258bfe23d43568c570049185e35c8a0513f9074e5d981d117ba074a305c661108207922f9c7b503521f9c5d945e782fa04c40c4411197621dbc57685790446044203bc077103d176e5ad830e8ba72bfc3cd45c38ada15f45e245b197760d8c1a4457b8f9e0f0c37d8bb88af31dbc57685c28aeb236446a830e8a632d745ac8675079a2ee2287c6cf03110c060038bb085833ebc7ab857510f60b020a9c1cf0b761d2c3738153060113f65dc83c3070913be3ca83751ec9032e05280ca89bf2ddc263c9a7111912f61518297047512be514865f15fe245224acbb1024a0e92145c28b11b512260038bb088032edc1978151013e0b0e4098437176a02bc48482c28127024c4c8419f8956067a1f9c5d1128d0efe37f87ae83e70b942014121824207ca1d7cbb5004200641018132816b171c05a439b805218fc5da432181de035407184fc82d705ac5db412b82562eca083c1071761031606480c483ef0c845db406b840e01aa089c8e703ed030e068811280f7030c03d438591fa2ee21c1c3630d050676517819c86ff16143104117801e045a196c3af176d097e077825e861f2d1c6428b42861b0d9c46042ff960216c2102c4d504090b8e47c8770859f2d5c45f42bf92221b8a156c9a9077d0aae00e801903c90a76011801f03c90a6e10b890904d10a661978812850f1ce446f41998a62066210dc21b066d096e141881280d702ac24a402f810a00bc0354037845a00dc10542399766078430b41498d36052206dcb5b01b5087e3d482ae82372bf45a9811a80db01b43f841ef870a1d9453085c31185066e0cd8bb6839f2d4c3f6419b8c860cec11641978416072c04180690f4505fe12d815082fb074401887f282a32edc15f8bdd045905365768122823723e41cd40b996822d0c39d873902fa0e0a058c76d11ce0ab2048ca091466065a03fcfd5201a21da038cbb115e6197c186405f82fe2ec457989b31362017c7f08bb717760d8c4d38bb90f9e188c473865f061a01c41508765176101c608d84a9100d017e5d98fe1176e15fc5dd836302fe017c5da89a7177226cc3e789b102e60b443118227039e061c40086551762088c57985930f320a040fb86850802046c038885103de212c5188a25145e2c8c0a68ae116122f1c0cd823880e33f8402f8bb50f9e269c5dc8bbb176e0d8c31189b302fe073c40089b1030e2ec42c98799053a2ecc0b9818d0afe0b4425e81ff0fca04f40388281044611243278af30caa089c642809117622bcc11181870caa20047f087cf17760d8c59d821f09ca2b84157854516062c243b6807f017202c4200811b109628c42bd814d06fd02461438ac702a22a340c5892d03261e142f782cd13160244518840e850f2ec45798223030e19544008fe102e62eec1b18ae1168e2c0c5848213055e1db4200811b03de212c518857b029a066c3d442398f5221ca0fbc76d10e5073e5d9805f176a26cc4d881ce82272ec41118af30225073e7f0887317621db41118af30cbe1d941d2417f934e2ee41d58bb6829b2eec257847a828f21745ad8b46828705cc26e868c82430d8c5db411b830e200422486550cfe0ff4385405f93e6017a089c7630da1017e02f82e5136626c42f382ed0f0e0e145d840c58ef2190205ac0950471025e187832c8127311c4c6405f8f9e017c0498fe117760d8c5db4093907e2eda03dc9690366137a02fcbbb1fc2017c1b18bb680bf2eec02f89a717721f3c4d8809708f60ca45188485176e) (q (ReplayFast.packedGroup 6 0x2d34014827704fa08cc2c1883b00aa080477182310e420bf4149834d109e0b0479e88a11dfe3bac29184eb1c62242433c40599776013c5cb831f010a0a94151829f0dd60a5c26e843d046e146c28a800901320a1c575819d12ce25a40e582f303e61e6418787c5169a12845e386951466100202ac97b05d62ec2027cbbb010a0a8c02a85b9052e0a94027829f087a08f403c807303a62eda02ac297054a02440428bb3009e03ec07380e90b32039418f82a3053e1bac5dc805500b22ec408385bb03c6173c1448a2303020a5c37582a3054a02440428bb3063e039c0748599009e2ee414f80e500aa2ec40ca8107153a00fc32981e30512019403787a303ce00041314181847a16741cb89090d1e22cc51a818084c70ab432c410781f6008c00d8195084206bc08384210eca06545ae859d103a298c1cb803f126e0ab43484107847a20a41cc807904da2ed40c58b7d08222eda07dcaed176101664738bb080ab0654070805511a2231c083405590aa03ec01f8bb0809f0c7c37585fb1772013c02a873700b2231c32d851c80b31bac18f80e5000a09bc39b80d910aa03ec28e88cd0dc9015618f80e50bf62ee4027800500b2062c35486b707fa1bac02a882d118e23b4466826300120e5202ac09100a909be39b80d9119e2324195885484db1aa41df41e785460a7c2d940599772024454f805596b21fe2027c5fb1772039407380e90b320c7c0428091054a0a8c14f86eb052e013c0c4805506422df4146800303161f645d840558bf6013c0c480031772039c074859901ca0fb418f8bb301220a94151829f0dd6079c14080550bca2ed202ac26f04da04f403480af0f4600b40418055092a2a4c2dd86a900b10c8635483bf117a1b0448482630d1e1aa41df88bb146a22cc3818181084206bc11e8b5d0ff10a36234879e830323bc19285cf030211b202cc605146a0162140cbb5177209f41408b5917710a0600181e30ff1079e5da85fb009e06240018bb901ce03a42cc83ed0122079c13e81e316b21fe20f3cb790ff6062400180e501ce0c7c5d982a505460a7c375826f04da04f403480af0f4600b404180550c3216ec354849500b1078e54e8a9f0b760ff435b832080b32a7454f83fd04c623bc4164055976e015c140404f97660a7c00c804f16fa0a2a027c04f00322ecc14f828b01ce03a42cc8bb70f3e064c5dc8bb3054a0a7c37589090d82016454f8619151e142c4fb805d039601540ed8bb70952082a02cc6eb01ca1b04484826301ce0c7c152829f03160ff442a80ff01f628d428e88ef0c32142c0ef81e300ab01a4016404f810a2ee418f809101ce03a41f682a30dd60a5c0c98aeb145224fc3168279051a01640278055176a1ddc48482ad0f0e188c0f3462d8c5a026430485bb14be1fe40d78b5d0f0518b611d823f16ba2382311c80111ae235456c45fb810a0a8c14b85b90bf61e0c21e45fb81ce03a42cc8b73054a0a7c2fd80050f3e11a40c445fb8b7201c42fd88e7176111a609e84688bf70ff418f808505461bac14b882d013208dc21e42cd9196233425b42818a160a0416681c0892b234446984b6891b142c018446992922a7454a850b0061118e5d88aed0ca6125221ec1af0541109e5cb886f10e20bcc400884300f6142c281442580ea0622208c79f027a074a18fc0dd17750bf65db8ef70dde1592149cbb71dee1bbc47842638e7628cc39741df8f32142c0e5408590ba2eec07480e7010a0fb45ad8b73105d021657586eb012202145dd80dd172e098c471882d0d421a9c1498ad9096e200424687a10ece29ac0ef8a5f031625cc48f429381ca0a9414f86eb11a206cc44d80010a161e8c0f1806918a6072c3cc872c84c71cdc39a8b5b0c0d00265bc890d161200220f1c0e5054a0a7c375872f0e660c8c08ac799032d0216042836701220a9414f86eb0a7e2eec07287a300d2078c4698b8f172a22642858b030229078e29f8367106a2ec208ac1cb0f32045462987330e6a078a08ac72d022a078e39b869516c6181a0b0c50b02c102a613b8292812302440738bba8123078c14b86eb053e0a8c1318bbb01d20374072831f134e2ee425d89b1136606cc5cb8597054a12dc2858b09160610442348a3108c6065c3cc807b05ca0bcc18782fd172e238c24685fb01521a5c0c58901012210f217ec2fd013227bc0e784008823098c5dd80e903c60c7c5db87cf0822064431c84a908f510461318bbb01d212ec5cb81e3063e26cc400863d1761100641688c70e590c7e25d8597172e100c46a886f10e22004418406d895211ec0fa8427084a01b20f1c1e301ce2eea0f1c1e311aa235c131886f10e22eec07484bb100220c20f1c1e30f6a2ec20f1c1e317610bfe254889283c70a7c15182631776037407380e90976165c3118b970dd6078c00e831f172e2ecc5db84a90c7a12dc1b38b0314fa0bfc1a18400863f101c41785df17722d74141831f0822102c51880990c7d078e5dd80e904c6039c2cb8101053e0a8c15284bb0c46078c03487a3005a07d40418641176e12a431680368c832ed45cb8189014a18ac5db41e382022ed42d981e30a1600c41cc463f8cbe0baa17fc65f11ce0bfc323417f976e0d4c0bf462d8a16078a315c4a90f86204c3fd8283080e2ee2312c7fb08a5188e5d881010be22eca310c17d0b6502263da8088805b) (ReplayFast.packedGroup 6 0xa8c3758047004e027203cc009054a0a8c14f8a91152e145428b8b7503a200c45da85b3176e01e417f4097806e0bfa040cbb3009e002404882a505460a7c375813d012e02045dd80e11772029c575853906122ec2053c031176e029c5da85f105fd03ee086872e81c32d643fc40a789522ecc02a89211212146431780fa810304f4152829f0a162c0c584816114fa077c2468bbb008f1bac151829f054a2e5c004807b014e2edc25481d111a224241c18bb5008e16cc03c817d082a0cbc04040a78e5202bc1348101176102763968731015e0a6a03dc5a707ba01ea04bc13d17662e5c0278009054a0a8c14f86eb052e1fec2d28517152a142c5818b0902c2077c24681d1177601ec1ee8085976e12a45cb87fb028e02142298407105e2ee40e786c3176a17c40268283053102165db84a9119e2354433872907062ed402385b30be202bc1cc832f086e02063c2822c80f72d245a081cf119e1cb2027c04f176501d62f0877280e706bc52f404f809e2eea038c50b0afe0c22027c04f176101763fd813d04ce06b202ac3c307b20f745dc8b970c3d013e06e8bb7001212a404882a505460a7c375804f00aa2ee41e182f0809f2bb432f804917722d64027405586a6239c57684a906022d644408123007611ec1ec83dd12360d5c18487fb0521013e3bd84fb007d01261e1865f11ce1ed457684a9172e04041c18bb5088e0c6408c891f0e721cec2f888f7009216ec32f8aed009e2b2c5818b0902a6262a027c101176a0be440d87fb0bd62a52024c63d061212841c789691612073c179882a808f16cc13c8bb4807b036c39a815c801304245da8009009e0a8c5cb8bbb007a23543e287c705ca2dcc039403d976e2eec5cb838300122ecc2c280dd00aa04245da813b00e2013c15282a3053e1bac14b803101f61e6401e8047176e16145cb8005066224ac1fe885507d62dcc46788c70146027c2638073105a149c3e7809908a6102a023c049008e21bc42e839916e601744d8807b05c901765a487a516ba2ee403a804c807b0a7c1528109176a2ecc004813b176e03ec2c2803117762e5c1c1805500e2013c15186eb052e0174467804716e6131c0398bb90f9e025c01e87a280bb1e6402e8855015e001413840478b0a2ed409d80310092176c1878b5d04e20e640238425047901265da813b00621c542f180490bcd01ce5a08531169501560728bba80132eec0c08091176604247188bb5009e0a94151829f052e03746a3822904b2034c00581771c5215643828b9700e6386c3be802904022dcc1188009134e26cc4d8805f1ee206cc01e87a3010a23dc8068bb707563b8c390805501ca356c06e823280ab13ac291805510ca12a404040098302013c0848bb511ee0022040c333084d00f64d889b30322166c3a682e5035e118a004c09d0546013c5b98b97001203745d982a50dd62d2401e840316ba2d345a988c9176e0e0c13f87a300020bcc32a80a7010212a421340a788120b9c39a81e90bfa1a5204ec1810546013c0748bb3054a097413f407391c601c403980dd01221bac5ad809d01de181a04ec18b07fa1a9c416407381c2039403886eb00e6233c46a88c910aa029a039c0e5172e2dcc37582a3012204245da818101ba06546a3822904b205dc0698e290e0a002c2ac8bb31c620a7c14b8073086a0804118816f013a0374375891f0e9905be806882f0806176c7b88b5d00be386c01484eb0a461f045db83ab00a901d603a823c813b035404881810dd603740728195172e078c59589b3136202744718110813b2dcc0b780dd02122ed415186eb052e219404e41e396e605bc06e8109176a0a8c37582970e7e1d045ae809d813a239c5d8409d94621cdc001865b0e22102404c8845081a0274026419581c209bc4724181830203845dc86eb17760374072826f11c906065dc807104ca06045dc8b591772269c13d418183162ee4354893f14522d6420c415d91c617da049c15d012503ee07d8bb282b30e945d8410982022ec2083cbb3026e03ee2c281ca81eb2ec432f84c2810b0d9c1b58830807b2e5c46a87c50f8e00f2036c847176101663c1817d0479015679a8ef71e06158c1a68bb5176e2ee47718eeb0d963bfc42785f105823cf445080f5076e0132027c04f01ca2eea027c04f172e40340428e1b0aae0c7c6a3822904b2034c713855901223ebc151829f0dd60a5c6ad81770c8a2eec7b880e900aa28c407d8bb111ce0404335883500b22ed471884dd0a7e2ee421e80290efa3efc100839300122c0c1188233176e13ac03685230f82041c3de805f042a1f3c5dd84a905e1041e3c781cf013220b207dcbbb00aa0d9c2238bb680e7356c1194055809e2e5c02a8b5d061e219c5da887110de23242ba8bbb063e0214151829f0dd60a5c575843d123e200402c8ad915c22ee426e8be3047e2dcc0048b030f7a09f417281090caa04f408c81590b7613fc4ed8a8e80ab013c5cb805511aa1f143e381f280ab0a8c14b8085087a08dc04c8aeb00aa013c5cb831f0dd62b844138b7300122c0c0e7830f1692232443782e50caa0b5202cc04f172e1d6a02ac31f0dd60a8c14b80850122013c5cb80590eb610f411b8099050e08f43c18f35177200247b88e1b1a8e08a412c80d31c4e356c0bb8645201a155c2ac819d12ce25a41858ef705e607cc02f830f0ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x245c23040cb97760f6433e40a184ae0c9a045c08b01420f3c10e879c816f03441728742815f0f640af40a996b6036c0c58c790b45027e32f8118813b09e422180ca8137084c10186991769020e5db83b5045901ee42c81050df501d64298ef70a51012e170804a80e720641558761106d01c6435886c80df136c108806280d32ddc1768b4080cf22e413e8bb480cb3d7450a8f5e80c70f1c03a40619dee2edc0ae856511121c8202ec3b5076501665db84a903e101465db833306c2082a01ccaeb126a00e2027c967101901265db84a902d5009e38b87e6800b28c430a400181222ecc0008bbb001200141d58aeb01ce03740138323054a0a8c14f86eb176209fc024810100e218e40ed8bb50be204aa01ec697007900165d98bbb004e0c8c151829f17722d64027830106a601443e7805507b20d5c00287fb02d501460288aed176101465dd802706462ee45ac804f06a611ec0288bb0809f2eec0488bb901ba1bac0278bb080a302443758bbb075603745188bb90b16239c4408122809716244a240058a1601e45d840018002142c002807917610016000857f1765000600080e717750006000808300ba0004041832f172e012c15282a3052e0a7c375806900a20164002405d8f462eea02cc5c1176101460328069006201645ae86250b42246c2cf404b854a0a8c14f8867176a1efc0978184800b01ec5da4001972e01845dd804b000a105c14b82a5053e04c42d287fb004e0c8c1518147080e18945dc8051087e0004034806500b100063d1802d000211ec03183f100ba12f40be4063813a2ec2002c061009616943fd8297054a0a7c0988091004e0c8c00482a30dd62eec072857b086e242416180af027a1e040e587990d261ccc39b83fd0b76001449d8b9715d61174312807300b1018602585a50ff6009c1918009176a2fa45dd813700962ed45f485d90b4a1fec1518297053e105c0338061004604245ad885d105d0186011801b177603940748bb50122009c19182a3052e0a7c5dc8b97028e101c46a839904e202a41c1806f08f6082c11e8061016e018c2e44067972e012c3fd85a50122051c0048417177603940748bb517d2176404d802706460a941518297053e019c5da843f012e00dc016812e80cf2ee420388d50706082c23d8037045a027c0c4827100a201a405b85c90b9a019c22f806109d2001c5d84137886e1f3c1e1867b06ad018e1278062825f01a403d412b806e025a084cbb5003609dc084827080972eec02588e71761012e013832300120a94151829f00962bac0488b5901ba1bac40e810680972ee41e18439087e012c0808bb080972ed40258bb30c4204ac03481a3025e1ff401683a6821301bc11e83f9047d041e514893f0b9e247c306818a81372e5c084809b0f462eea04dc29f054a02440048839004e0c8c15186eb17762ecc0838057026e16145d887b515da0b145da85f10bd605bc5d9807111ce026c01882ff177105be5dd83530a1e0eac2208bb900aa13042f0819a82132eec013835f00120f5c15282a3053e04242f58bb502022ec2084c33b0646012c084843882c32ee41ea85ac82bb158c77b8f0282a7250c4c3414b84521192040cbb70042008c04041318426219c15741278cbe1eea092c3550acd045671e8e52821b2bcc0934109976e0cec5d981510b0a027c01b81891766008c0988bb10202188207dc4a31761009e0138bb502022ec2053c1b3100220c204ec125058900fe3b0860a804f00fc5dd8bb717622ecc013814b010a12a41b1800717720eac1e188070b8900fe5dd80e501ba2edc00484a9176202445d9802703b60a8c14f86eb172e1ed45768101070601c40a88037048a00fc2548bb3000e2ee41e1881308f6027c2218487047100fe56e8a7f14d20e1c2f8809717722d6401f40978786096a042cb9710690206254817e807f239c3a587d90ef6220401f83fd0316194c354858b030e26ec3588595119e1cba03dc0311015013e473809a808f0d8c2234027804e03745dd4027808e009c53387fb153a2a7c027807b176e2eec1b38b97054a0a7c37580e509520ff40408799032e14e44b38923088e12dc166870d11a203ea040c0e500120a8c375809d0e6201a4040407b808e2dd40138a670ff6013c5db807b01ca2eea03dca9d153e2e5c151829f0dd60ff403d8069012e002437588d10109025e5758ae080f709a404e80af0f321cbc3ab807a810b1cbc5dd8081815e224203dc8d115ad01e65768308808f009c54e8a9f177603741fe804706ce2edc22383191761011e0278027008e19ac5d84047953a2a7c5cb850b14d6011c034807b177616945db8bb300120a94151829f0dd603a407380e5095207d43d18639032e020c1fe879900ae0b0c03c83ff08362ed42f888cf0c5501ee0238069176e142c54e8a9f00120a9414f86eb1776039c07284a90f4618e40cb87c307fa1e642794079976e0a9414f86eb01ce03942548639022a1b0a023ca9917760a7c15281610a1607442468bb303be2c245cb800905461bac14b80470b4a01ec04240279776024402780e1177202045d9800901ce009c034851b0f4600b45488a8f0106142c3fd8b75176e2ed4254812f012d009e048819d01ca0024375804f01c22ee43e4808117660a94151829f052e01e42858b031612077c24681d1004e1694042402781ca) (ReplayFast.packedGroup 6 0x3f6415642c58aaa1eac2c38821058709b47ec82c1839a0ab62a1826284973d9412542a58a6a3f5a14fc34b0b190a6e1a58fc885331d642c642978eb23f22149cf571ed50a467aa8570851b3d547b5400b8016156a144c00b0ab109b6806854a84d340342a94263a01a15020dec099037908765188476833f17a40cf420781fa098a0e7c2691775017610e8bb8804701740e7401d80460072092c4c9024902060408bb683db081c0f6417782d605da0d1c1a3176d05ae0a5816a821b04345d8412b8b7609b40c5409197621974308408d97760004134403d976e023436f8091000216c401e87cf025500f60008aeb0cfa001401e4287800216c2048cbbb011a0a1c046809104d22eda143cbb909122eda0cfc2e1033d070e0e184b284e319843b0827083f33d240fc42859776122c23d428187de0dfa0fcc58f033a3d520f3cf490ae215a47aa83751e6608020cec1f9033902365cb8bb10f6a0a145d88b9717762edc0f3808d05022ee2142cb5b086220d44ba878a85030f0c2548256811b2e5c254808d04ad02960528443086502061978080811b0f641ee808c84ff12a4163427d87b20f7438f40679c8e019c72242778046008410c40f181de03c431d401b8032006c10c42718d120792137cee3109211d40ce40b381661e52124cbb91e6a0dd440b4075914201d441283b7007e0922136c93b14c909a62548363069d011e0238bba84cf0d4c0008348834723fc0d142019dd60802131c6ed02d5097631c881084b702641ac425986c6079a12bc09105b9093e26b845a848b18e42384201832e08020f4cbb10ede07a2054c0d901c603c4054415b82b61302121cbb51c6200a429241a390c61b240d1423f915a212211ec1191c3619120a9c4d102a508e61e383d2846f0bec51887a68467085c48482a68453221c50788b4843b28a43aa40b39e9202ca10cc6ef176d08560fc819a8403068c0fccef71dfd07060e08c29073903ce0798bba83db02ac1e481ec81e703cc5d841f3977226b41ef413981ee204a079c13901e607bc5d940f389a613543d180f306b207cc5dc871303f22eca0fec6df0b1507e61688007063503ce1b184d309aa1e8c174836309a613543d184a905ba03cc518809909a613543d185f5050a197c16a41f383e60f14254836309aa1e8c1a741f382722ecc0f7c3630afe255209cc1f301d204e41e280e707f62eca09cc1f301ce03a409c81ef06c630e4254833307ae0bbc1cc8533006d07be1fd8bb282732ec40f98bb90272080c0758c3903fa1f74283850103de07e20fec1f301ce03a41fd8bb283f3141c280823c83e712a41b182dd069e17d45dc8bb305a2122418d41f18d460b520f7c76d071507a65d88aff02b1059e15788750635036e1ed83d702ce084c06d87170361036e5d883c31772059c5cb886f10e2001c06d41e786ce18f20efcb970981059e1ed83d70e2e0f0c5dc83d907ba175c5cb86868297059c4268de1029506c607282d9054d025e0ef8bb2805700ac3fa817f005206c200ec4a9003a0cbc04b41e386ce11ea0efc443087e14820ebcdcb02dd020e5db832f0105074657f863282b72d6401a874882af055c0ad898c839f073c1de8398839f0ecc1dc41b19c5e225207ec0fd109a378445441ad82d6372a0d1cf1b109d067678d886083373c6c2b0415d8f8205720cbc7c11e090656390815c83033944100417f9ca207f2069c0d31c4d05f60698e288017034c0054177875a123a0b7c3ad09d505ae1d68e2482cf08a4239415f8452096207ec0fd08e501de03b8bb882a70d5425c409b8422026a0a3c35102cd04fe1ec857a826f21a42f6410586ce041205bc0c7016d01c64d680708193003c0fc40c38192030a098c9a50485045e0b68116825f03745dd412b972e20ca08acbb51c6200a408a412382da058a08ccbb51c5e124c08a410981a6002c714855882072e5c1be4035806a2eda068c4a5019717442d740c586e2034201acbb1018a2eec23e8bbb06a612a43e7870717760d4c5d88b3b135a26ac08480e701d2040c0eb8223006a2bcc0654103967626b45d889ab167e2eec3e7810901d2039c1a984a908f628c42c58c83044604644d58bb1135a088c6418c450ca61bfc0c881d715da1d9453087b30205046657681190eca07bc4a889bf0e1d04664d589ad16762ec401a88010ab9032e0c8880115b100d659d89ad17762edc25487cf176203141a989ab08f6084408480e901ce00d45db81790e26116419983730a7a08b201acbbb0f9e26ac4d68b3b17622edc08484a9018a0d4c07380e907da11ec08c8381176e2ec406287cf135626b459d8109177612a41a987070fa211ec07380e907da28c459b8c8308b20f040c886ff0ca62214576854504460de401a822d0362076c19d8acb152a2a3409f8a9d027a22dc27a89bf019504662a2857f1765032e0d78a5a818b1f3c4d589ad16762edc0848bbb09522cfc08c836301961c1c23d8a31034a26b409189ad01d2039c2c58bb7018a250c22c8191100103164d689ab167e197c49786fd176a2edc1b184a903221e8c19988dd018a0fa40a88bb28247255c49f892e82332edc0848bbb09521b141118af306ce086440084b70e0e11ec0c889570a1628c432f87a30666135c11687dd0c62162c1f48152821316c41a483670d890416285853b15b5036e400863c81a3)) (q (ReplayFast.packedGroup 6 0xe40f785a907e61e4c0568de1018a2124137856f0aaa161c08b842b02a1045e7a481f90f5620847ec8117051e069208bcf350fde3ecc7e18fd508f20ddc0e680a1049a006c29641018b6223dc07380e907d903261be8bb68163037c1d68bb280fb2edc03e8bb117762ecc32f83d90952096c5cb823880fb01f45db40af9762040457f865f006a24fc5148b59009a01c433b839b125e1d941db407d976a2ec41dc8bb117762ed4127807d034a24fc5148071060e242c497407d9dc6351c0af8e1b06fe034c6e5814b0c8a07747118e2f1c722ecc5da80b11ab6378437681d7030206545d881f10202396c0bf8eeb032e08541ba8f35040215bc5dd824f0b6e02bc5ba8fbf09523f841c98ef703ee087c79e852f0e46094c12a858700fa1db428986e101ce03a43d187170b2e0e7408b80c90f9a0abc09e8219013206ec0dc81a11be60c3451882ab1ee2000c3cb82f706a209343cf83b280fb2ec45dd824f07b22ed40808bb30b6e2bfc32f807d09b2169427884ed0f460bfc2898005060e0af416a860313160dcc07b81e10ae6066203ec5b7176207c45dd80af1f7e0e4c1ba8d4702be386c0698dcb029619147118e2f1c722ecc5da80b11ab6378437681d703023b8c0808e5b02fe3cd410081f71e7a1c8c1bf81dd032a3bac0cb82150ade087c297825304aa161c77b824f16ea0f647f085a90b56177403e8a31000a0cc42228f7101ce1e8c0f287970e2e0e7408b82f706a204f410c824d0f3e0ada03ecf3506ea2eec7f0865f1dc60b54125809909522bfc20e842b046e0dcc205840d06ce261c286848702a201f41dd424b9e9214b41258f7106a10ee61da81378eca04da1d9c67104a10c3657f865f0c121e4439a85bb151e076c18681c10bde262a15bc22104a102c65db8bb103e22eec5d980b1010a0a841b38765028e0ed2058cbb115fe0ecc0d882d901ca06a415b80b114b205620f8c1f10dfa2eea0f8cbb717622bfc32f83b917662ec45da8bbb020207c21dccbb9076a00d449f8a2916b21d943d8811f076f07440a284c4876b2ee40d2893f14522d640f98800856f0adc002860280432ed401085d51802220a1d9c3e307ca0eb638b81b0874f351c6ad81d684e72ed40148e311c36351c6ad880502de216c078422f86b202ac117827284ef1e8c013419f8afa067a11fc6df11ce22020d5c4d3078103c670d88a1047e09dc07881aa874b2ed416882030be10e7e168817a873b047410684f4826f1ec409b439b8f6206a4111844900e21a8c35e844b176a0b5410988ae872f351c1cb408f97720f0c2e3808f093e107c11bc23708150e661e584a90c721e8c1a743978dda00aa1c2c3c50f46073a1b8cdcb1a8e1bb40bb8bb10fea23ac72d816f020238c21b4c363069d01665db858500b60d9402c4279811e127c4a1841f0815090e2f5820305a204ec13c88a2835700fc121402b9c36372c0a58e23176205dc0d5802a8597045c3d140498bca0122158c9b3019d07f616581fc80571fd437a8e1b00561fd41cd827085572ee41e185c7070a11140c4426b976e0d8c2548bb50afe20243ae842d0856008c135428f80e2088c514865f12d22b2c40082ed0fc217b431881af07fa0a3a07bc76d056a0b5407b8372851f14741b8879080cf019c14783fd09ee0de212bc8a1047e09dc078803f0a3d08e612c8256843f3b8c77b8bb700360aac14e86610ec220dc487852a8037356c77b888b003507c61e6817309a20d8c0f782390a8e16ac113854d0bba13dc10f404d92ce0ac200fca2917622bcc32f8021003e00642e3804d016a1db40f88222816b008400f80190b8e02d402681af0f1107de77b817f0cca07da17acbbb0c7212a41a780e906d1036e5dd80db107d02565dc8395012a110c1e18237928608da045cbb9072a1c7405a808b062e03a41cf425b85a212a42db83d905ea135c26c87a3043a02c41c0825b05a90e565dc85c7012a110c1e1840a8717011c0e783c50dc21e8c04f87910eda02643e6430b84d215441854331945228c427e42e7910e0b9c19843879e923b8c77b8bb701661fbc443858b11690e0e28f888687030c6c5dd816d0e2e18e431a437f81a60a221becbbb06c6051a1bcc65f063224741574373928602644e3840a828f0394258834e824b13240a3812480ff14dc14d807e828f05e41b184a90bea0b740a387a286e31db43ff42cb89520b2a00dcd471c36221c13b801b10ae0dc2198cd471ab60cc21b8c6ed03f50c561a480e706290dae48c8215092e1b1a1b0c3e703150b167a481f905220b121a8c7ab1e92205c7da829b03ce09541a88393053d0d463f482f708ce3ebc7d9853707263f520bdc17b01d20c6a175c58711620b0c7ec861d05d50d2e1768698816b09e405a407f9fb201fa175c2eb08cd0cc637681fa86571e5c458839305850c9e7da829a85833ecc14d832705820e4c7ec412d853e04b2193c39305310bde7da829b05ee150c23383770aa20734265826286431cd4416431f9ee20b12156c7ab04aa0a7c458826d1fb20ab40e6407f853201fa185c47904c60732184c9b31362200436242ff8b120b6c25a42fd9b96052a17dcfe10a850be67ec847885df05544c542eb9faa3ebc32542e7853a0862170c56d12a904b6136812c81fb03f46e542c38b220b0a160c26d05810b3613181cc858f3ecc14b412d825a) (q (ReplayFast.packedGroup 6 0x1d4a04cc3d90b6a20b42048099062e0b2c37b41678d4e0c82049c5cb031624ec049412785b6251207bc65f11ea049c07b4159976a21645ba81a70bf101765dc86ad00b900f601e8bb682932ec432f80c315e601340c3403d976200f40128018828303a41a441058dc21b7c19b403d807a033e0238019015f2ec405780b680972ec411180b6807b2ee400c803d177617941e38116807b2eec067803d176a006442c82cf1e6a396c7718d4702be372c0a5817d0512076411e88a7032a0d347178bb115e623d45dc83751e923f840f4876f16b62ecc6f081a901ea06c46ad86ed015e081c5188a2500961dfc7b886631dd608040b4862716123bdc3148eff08ae01d42dc84fd0fde09c445a810506a1045e5d88af30cbe23d406181e90ede2d6c2f987b70dc2039c07483a311d21a9447d83030d422412082c88b110d04065d8865f11ea07a401c822281ef062c35382d4819f006405b8019060a2ec40618309009e088a05bc577176102be32f868b00721a84111403d803200f45d940a58f8e25a456c40a18a5e13ba03ec3750e4501de1ba856e80a7014c5dc405d977200d402e406f86e6180a031c8010621012e1b38447176d006e79a83931f7e07dc3f78fb3004611e41bb81cd0142093400d852c805f28a432f87d5005d00b65d8865f15fe0134514870910fa00b2017c14d0b7a223c304402d945224fc5d88aff0cbe1c240ac86a30eca24ba00cc019176e2ec4143808500020c1a00cc07d176200645dc89570769008e7df83930ce500866e58bb11dc606d4443829d0cc2243a00ccbb700c623dc5dd801909c2138c3d181ed028100661c98fbf1dc6351c0af8e1b06fe034c6e5814b0c8a077472d88a7032a1bb40578d5b00563bac0cb821506ea2ec40118273033a15bc03180291c6205bc40c8bbb0bca01bc7f083cd00fa3ebc7b885551766378408b83a50dc2039c0748019043200841c98fbf0052386c3768dcb1ab6351c0b788191dc600ac775815f01a6052c32288a7032e06745d8865f06ce111c77b82e71e7e1c8c3d582eb0f2e14bc1158f350faa09c2010c1a51e6a3cf439187ab05d61e5c2978ef705cd006600c802080472eec254806311ee008c016833b09c2138c1f087a30c720d22016c07d1f5e3b8c6a3815f1c360dfc0698dcb029619140ee8e5b114e065437680af1ab600ac7758197042a0dd45d8806f018a3cd4100856f00463d24313823500c617945dd83cd014a00740f28fe11f7e0e4c5d9811701ce03a46f0851f10923cf47a8825305d63dc43cb402380c623dc5dd802309c2138c3d181ed0281008e0318bb3022e2ec403e806f018a3cd46a38ee31cb61bb40578d5b00563bac5dd8de11b963bdc77f82571e7a0dd47b88faf1f7e0e4c0af8e1b06fe034c0a5864503ba229c0ca8197042a08042b785550b0e3f8439187ab10423f642338fd51f863ecc3cb852f026e018c5d9804b05a223dc1e685b915fe039c01180771462111c016835f005e04d40b381d3057a0784206840f0132250c15880b70446061c08287e5089901de5dd85b9079a01bc03180af1ab62ec45d9804b0952378403e80c51e6a351c7718e5b0dda00ac7758dcb1dee3bfc12b8f3d06ea3dc47d78fbf0726057c70d837f01a6052c32281dd114e06540cb8215040215bc2aa85871fc21c8c3d588211fb2119c7ea8fc31f661e5c297802301ce1b8409b82d10d8223dc57f865f0072180c4a1807705a206a43db8223055e0b9406782bd01ee0dcc2b9809680ef2b642288b3d1676142c08082950e2e00bc199820b006e1e6403b8593037a061a080cbb106f21cd408041418c720d2208dc2ed05ca052208bc2d103da0e02011c0e7176204dc254836703c6111c243896712d20bb41b386e11dee0b443608e5b05ca061c0a481bd0046259c4b482ed0dda372c5d88ee31a8e06a45678ac906f21cfc08d82bf0e761ce45a68583067e0e0a011c101052a1c5c11d833300460542080c6ed1cb62ec457f865f1b963b8c6a382af06f21db439e8141013a18ec13883828163356c6e58bb11c36351c0b7821e815f018c5dd80df05a6126401788f680c72edc1ba8ee31a8e057c70d837f01a6372c0a5864503ba396c4538195176201f40378bb5018a3cd41a68e2f1fc22eec1e686ed1f5e2bfc32f80b11ab600ac100856f01923cf43918235020202c41ba8bb100fa01bc5da80c517760f342dc8e5b1f5e02bc03184e109c61e8c0028349060e180c13c8638815f02bc5d941019e923d44129810100c61784359869f09c2138c21f87a303ca0014183867f04423dc43f7835103f63782080cd470dda356c0648fe11f7e0e4c4108f710b0e070a064cee31c36372c717816f0296388c71c81f6818b06944ab8071100102be7b883931f7e3b8c6a3815f1c360dfc0698dcb029619140ee88a7032a1bb46ad802b1dd6065c10a8e2f02de2ed47f08bb1015e378479a8073040221242b78f3d0aaa1c8c2c387ab10423f642338fd51f863ecc3cb821f0a5d02c65dd849906be02c2037c06f176d01ce70d8dcb1c5e05bc5da8bb100e6147a037cbbb020238bc5da8bb302e621e45dd83cd06c6089c7b88ee31a8e057c70d837f01a6372c0a5864503ba396c45381950dda03246ad802b1dd6065c10a85b900fa3ebc5d8865f008e16c41ba806f09521b8407380e91f7e11ec1f68393090e) (ReplayFast.packedGroup 6 0x1e6402e806300be0d2c0348b5d15a201ba011c00b0726396c6e58d471ab60e5c771815f1c36034c0a58645114e00645d8803901523cd410080ab0dda3bac77b8eff1bc2095c79e807d032e0dfc0ec8195042a01dc7b887ab04aa2eec020804b026e2ecc5db804701163efc2c384a906c60f0c23d8487039e039c074822706ea05cc2248b770cbe02c405088b11fb209a40e6826308f2008c7d98fb51f5e09341c285c70976151c1ce811d03de04f4094866f0a121e7c392806704320944330827107fa0e2a045cbb7095211241b186c115fe197c19d812102a21e6403181c705ca01a41a58b9115a22e2c5a682ee80c725a42c94041976e2ecc0058e5b1b96351c6ad839702be386c069814b0c8a229c7718eeb032e0dfc0ec8195042a00645d880390156018c79a820100ee04dc025844917760dd42548ef71dfe3f843768f7115fe378412b8f3d00fa1eac12a8041011e3efc195852f016238bc03580e7012a25a404580ad00d9025600586ed1bc2396c0588e2f05a200645d881370096112403184a91dee356c57f8dcb1a8e02540368735015a164c3db879908a2142c05b816d04ba1c5a05bc1cb06f204d431c84468083002c72d8dcb1a8e356c1cb8ee302be386c069814b0c8a229c00c803900c63cd41008bb101561bb47758ef71dfe095c79e807d032e0dfc0ec8195042a01dc7b887ab04aa012c09b844917760e4c2548fe11f5e010414c833b0b0a09b40e682630a863f6414b8fb3014202c471782d1048604ec03580e700da02b44b485930fca140c1af871681532bfc32f8a29134e2d6449f804d044a0d2a047cbbb04820e640548801011d02b608d818680db3b8c138806c80d72eec254834f00d60d7c01340ab97720ed44d38b5910d21a6201ccbb700722ec404ccbbb01ca04dc1da80df068e2ecc0b681b080732edc5d9800b013200640b9887907262eec02384a91cb6351c0af8e1b01a6372c0a58645114e356c1cb8ee31dd6065c1bf81d9032a08540f386ed02ee3d247b88bb10cbe00e409b8449076a024c1b483751e6a03a407382010c4e1eac12a80ad1f5e0e1425d8241040a07bc7df8e2f0a12161c0b78de1072a07dc03980b1070e14b4458824d015502b67a48bb1076a0dd472d8d5b1b96351c1cb8ee302be386c069814b0c8a229c0498f350402189c775819706fe07640ca821503ce3dc43d582551dee3bfc3768299016e3d245d883b506ea356c6e58d47072e3b8c0af8e1b01a6052c32288a701263cd410086271dd6065c1bf81d9032a08540f38f710f56095414c8bbb06c612a41e1847b090e0da477b8eff0dda0cec0a18151015a378412b87ef1f660a6c7ec8269039a098c23c8fd50a6e093429680b11c5e067c09c40b79f7e20847ec8269039a098c23c80231f661fbc12b8de081573f647da830a81333b8c0058e5b1ab60e5c7758ef71dfe006404880190016396c018cf4917623dc409b83b506ea356c6e58d47072e3b8c0af8e1b01a6052c32288a701263cd410086271dd6065c1bf81d9032a08540f387ab04aa2eec1c98fe11dee3bfc3768de104ae1fbc1a8805d01623efc0188e2e812728a449f8071125d02465d88137076a0dd41c98fe11a8e057c70d80d31b96052c32288a71ab60e5c7718eeb032e0dfc0ec8195042a079c3768f491ee23ebc06285551e6a080431387ab053209b40e682630a863f6414b8fb30fde095c6f04063809628a44d38b590df201c41a5886900c501d609b892e80db22d41c1405d91620b0a027cbbb095220f201ec393055900c65d982d1177604ec2c2803d0d02133c0b68031050100f65dd83cb0f460f0c254833b073200f430a400b976e2eec0058aeb16b60174057404b9362013a005c01900162ed442c8b5b16ee2d144d989b1009501765d980930fce039c370844700ba18e2005cbbb00162edc5ad8aeb015e28a42238bb906be0f0c00286e10f4601765d9809305a204d415781d30eda059c5d8876f01ea0244036812a80172edc0058047015d002e7f08e5b1dc638bc6a3815f176a124c00581d900322eec5db84a91dee3d2402e83931ee22ecc6f0809303620bf46ad817d0dda04640d688a70efe06544018eeb06d63bfc0f380991762372c05780c30bfe0ed403a8447078607e43f7835f043a1eac3d18255053e09b40e682630a863f6445882411f7d02a65dd818f00e20e645dc409997762edc37086dd0db602bc0a4834300090176054805c812705d405b405d96b62ec408088f50af21a8436d890480833ebc7df8393063d00f61ac80ab07e210ea00ccbbb007a00642f283d9022e017201ec03d019e2eda01ec01902b200f45d8801916762ed406680c310022eec1ec865f11ea2e44599809312062ecc02080d50d4e1cd407b87110dc200145db4041976200945dc8bb5019a0404061880107b2197c47a80990081024e01e8bb1003200945dc8b2711ea2cec5da80cd167a2ccc307811117760f6432f8bb30132024a020c0cd15e6197c167818b01ee055c3578a25044601040e4810a82032ec42e98935009502660018737020228c40c086e1013106060028bb682232ec42e989350221024e00c803d167a2ccc3078bb1004a2ee40618b3b176a03344008bbb07b22bcc5c882cf164e024c0c580f7144a1abc34e8223176e063436881c9000a093c0d7862901ce1e8c38b85110b2e)))) (q (q (ReplayFast.packedGroup 6 0x3f0a021cfb30a6d00f67768196806f3f84136403192320a42017c19b052100b60cd856e804f05ac2414021836a2eda00fc267177500761b08bb880330e3c00c80a68017090410183390f46144c2f5813b05a208bc0134005976e002c0028bbb088e0d941af8636800b02bc002401b9a8e356c376816e800b00145dd800b04060a8c106820f176a01543248bb6800b3bdc771800b040638bc70d8bb31a8e0bf47118e391cb600141068bbb041e2edc31c80db0dda0e9c0bf8eeb1dfe2ed410880211ee2396c771800b040638bc70d8bb31a8e057c6f082fd1c4638e4002820d1776083c5db863901b61bb41d381f7176a02c40598dcb1762034c32288a71dee200c0bf8eeb03f20dfc0ec819506d6079c3d5825504223d2400d8bb70cbe2bac1068bbb041e18e42238203176a08447b880590c6e013c0fa83350286250c28489891f5e03145688fb3003e1ba403f401b9f7e0e4c09b858711620ed40498fd906ea0bd479a801f1f5e14b47da801b0ec20072010c0310121007e7a48248803b3f0c7ed8269039a098c23c8fd5054a1944126837507222ee2002c00b000a2edc101820f041a0a8c1088bbb0c722ed45cb86f309520ca2002cbb70016007c005820d1776083c31c8d4702be386c1bf8ee31cb607640698de105fa19144538195040638bc7118e39028e356c37681d702fe3bac0cb8215000a007200fcbb9134e2d6404d401d9fc22eec005820d041e18e40a386ed1ab63dc41018e2f176a084472d8d47176201cc06480a904de3cd403b8f3d00fa1eac12a80b101420b047d7839300ba0e647df4005800a2b445d9857f1a8e057c70d837f1dc6396c0ec80d31bc20bf432288a7032a002c1018e2f1c4638e45dd820d041e18e410881470dda356c0eb817f1dd6065c10a8bb50d822bac5c88b8b1ee22ec4039865f034a09bc2c08f3500ee3cf403e87ab04aa007c005820317662eec106820f0c7208440a38bb1176a04dc025801c803f3efc1c9804b026e02c4224852f039e12a4023801f0f46262c02f833300a2026c1168799169a071c0aa401d808e022a002cbb7000a002c1098203176a08445bb8b41176204dc184400580162eec6a3815f1c360dfc7718e5b03b2034c5d98de105fa191445381950426080c5da821109be3cd41a68b771682017c5dc8f711c5e388c71c81eb1ab61bb40eb817f040201dc0fb8f3d00fa00746a3815f1c360dfc7718e5b03b2034c5d98de105fa191445381950016084c1018bb50422137c79a834d177238bc7118e39177607ac3768d5b03ae05fc10080771dd62ddc5a089b300be0c3c2ef8f71176201cc2c08f3d00fa001405880a0800b3dc43d58255177600b47d7802114aa001403a401d9f7e00f405080b08017002c5db401997621d94150400b805e2eec00e8019001612a45cb8bb10542197c473808500f21ed412c80890eca141400082c9030620040b4863f0632043c05c402f803a002c5cb8aeb014a0bcc46a838e803b00745d8402d9f660a6c1c9812c80472dcc5ac89a706ad00765db8bb30016001c0468bb880172ecc0058023176a2eec36b82bd066e1b840b9887917620b445db857f003a0d8c02384a9033e0e941bc826b0e7a015c01b83c3050602741138189065e020c0a88275178a028c2ec85bf057100765d9800b00462ed45dd8bb70952011c1b18bb102e60cdc2bf810505a20e9407383790e7a014c00e809d0312015c028875d04ee010c0ea400b80162eca010c2410939007e77b8bb71dc60cac02e8f5d1ebe115411480a080170064005801f006e3b8c0118bb50052396c70d8d471b96052c7118e311c721fd47758ef71dfe2edc7f0815f01a61914453819706fe07640ca82151ee22eec5d883c300d61b8407280e901ce356c40286ed02de03c440c819d00ee0e4c0108393074a2ed41688ef7176e3f847b88aff1dc60ebc10c88871e7e01f43d58255009a3ebc14c826d039a098c2a18fd9052e3ecc0508f3516b224fc01781a480433efc010800b00962eec3708023074a00dc1e18bb709522ed45d88aff0cbe28a45ac893f034a00b41cd802f11ba0d9c0f1876d016a17bc20287cd112e0542010cf351e7a01f43d5825505d602840108de0809b2eec1208398806f2ec457f865f17720ed451489a716b224fc33b87650f6207440a281be803f2edc0118bb51776014c00f80e500d62eca00fcbb31dc6002c0118bb50052396c70d8d471b96052c7118e311c721fd4775815f01a6191445381971dee3bfc5d8880501e207e41bf81d9032a08540f38f710f5609540ce86ed1ab605bc40c8bbb176e0064029801d1e923f8457f865f074a01ac0738393003e2ed41688bb70952161419d813300ae00dc0e0835f00861c5c366401f9f7e0b1402e8faf01661fbc443804d003e0862029c4a917622bfc32f8bb9076a28a45ac893f034a06443b287b106ce07440df8145023e014c3e78701112e204a011cbb7004602645d8404197722d6424d4039822638ba011c00b1cb6372c6a38d5b072e3b8c0af8e1b01a6052c32288a700322ec401c80a91e6a080405586ed1dd63bdc77f8de104ae3cf403e819706fe07640ca821500ee3dc43d58255176e01045d9857f02e604dc025844907262eec1b1865f0952011c1e1847b090e022c7df80231c5e067c168811306f2025c16a809f0e7a0274036833d0142) (q (ReplayFast.packedGroup 6 0x8341228bb68017269c3e780010cfa2eda004cbb916b209ea003cbb10016001c06e8307034a0022005c00708fa2eda004c007177203743c68bb6800f2ecc0038001000a002400589b102621d0c5dc8943090a0582005c0050006002c5da82d1176e15fc01b400b8012039c0c78015001a00045b9800302e60844360823300322edc0058bb080330bb40c3878708fe086c07d400b8012039c1f28211000605cc11986dd001603e400181730012039c16f800502a61b741f2801500260d6c003864f00322d6435f85cf029900663f18bb88017000400281c505ad0026001800506b6001c5db857f0012076c0058bb10b2612a4281400b801600845dc8071000e00040988187026e2ec2004cbb700120c8c001857f02e60844002835b07b2049c2d8801f050a03a443c83ed00320342004c003176e15fc002817302a600845dc803500022d6413d8009001601c400381310d822dcc1ad861713fa0f642548707004a03640a68bb0804b2edc25486c104ca0ff40a7805d01fe1b0c0c382170f3206440bd8051030900860008005090a0f34108800306b600bc23d83ed08521dd2005c003176a0b440028bb70afe00da004c009095a0012004c3d901ca2ecc16c82b302da2edc41f80870c71001e1ec8bb30042002c06080bf017a02ec01380251772000c1088001000a0d9c27b85c3000e002407486e101ce0abc3f58bb10eda2d64440814d007612ac23d40078042002c05d80bd000602fc27b8027004a2ee410882a71762001c5db4021976e000c0028549004e0d9c2b58601004213943d185b10005002e5d9802b004e00945dc8003000200141b389a716b200b426884e509ce1e8c35f825f00522ed400582b50f52120435a402d804a2ee40158027000608440028bb706ce0c040f7887907ea1204253847a8057000c01584e509ce1e8c0168bb68017000c10884e509ce1e8c00582a8805b16c4001402b8422032a014c21100061fdc082876d176222040a64027800605cc5d94025800a0eac5db402182f2003c009866c803b2eec06e801d18520e8200ecbbb01ba09fc5dd401b81c603bc00e4001976e0004002800306aa036c5d94001976e00141d5801b176e010400d8bb71762000c5dc8001047e00141aa8bbb03fa2bb436a401b80362edc1d5800480372ecc016801b17722d645d8877b00062edc5d98bbb15da13ec1fe8005010200fc2bf8355065a215c7d78f491dee3ccc3768d5b1a8e057c07e817d1b96009c72d88a7007a01ec01581a3021208c4030849711fe00c47b885551c360e4c6f0851f089e091c7a8828d0f5600cc7b88f491dee3ccc3768d5b1a8e057c07e817d1b96009c72d88a700362ec45dc803d00f600ac0d18005176e125c5ac877b17662eec040803f1bc2147c22782471ea20a343d580391722000c56980570afe0d5419688571f5e0424118806111fe00c42aa8e1b072600a471780210a5a1f2c012824d082601941a280e10fae043201cc01b16b22ec43bd8003176e2eec57684fb07fa00142548b750afe0d54171871f04fa2d1c4d5847b0e0e227c51887910ca6162c4df870b029a1d3c47987d30cce13e402e8313076205940a881b7064a0cec5848a8c806705342178797004a0934296802100720ea2016c0050006153c0b98bb70afe0d545dd84a912aa00b426a87a305d2013c019805b06f60d02014c0030406044c014403d80062edc5d98bb9000a0d545da80431776000c10281730079010e5dd8bb504060e940018bb70afe00141aa832d176202040c48113020a2bb40c988810da9009614f800317762edc00d8005064e013401281cd1f7e098c09282f91f5e010a020c01b000603cc5da80050756077c5dc403d873e07fc016c00303560012014c105110100962c8804700aa0734131805307263f5200dcbbb000600145d98bb700b216c407380e907da0e240f74019800a000c1ad854905c1000e001800517760d4c5db400b972e056a001c00b17622edc5dd8bb30952000a005cbb717720eac0024003800604dc0388005100212bc1d8815103b6157c111818708a2164c3cc82608007000c00283ab176d000e0018bbb176e00141a980db1765000e5dc8a29127e2d640f98bb100323ccc00180251c36356c5da802906e2351c0af80d3022a38c437680fd0c2624945dc8a2917623bdc0d18005176e125c6e5801b1cb62064227824700921244391837f0462057401e802d1ee21eac12a89a7008212fc5dd800b0f2e14bc0108de080332e5c3da801880933ccc00280251772000c5ac8bb1176e125c7188e1b1b96006c5da80291cb620646ad83711dee113c1238d4702be034c08a80fd0c2624940d1837f0462057401e802d17763dc45d98f49074a3d4414987ab04aa002c3cb8f5d1ebe11543a287470ed60742001cbb1177600145db8353176a2ecc1688bb914520d2403180810dc22d64145858b0006053201bcbb706a62ed4104804880172ecc5da8005009600dc0058fbe80c72eec0a083151775017e326887e80b32eec1ec805880bb1cdc33386c2804b001401283ab176d00be5dd835d0f5900b601687db005d00965d880251771012e7d78393009500de4588591072600da025c299058e00de01b804b059901665dd83530639010e0218fd480af2e2c17140559fb609a2029cfdb08f101367ec826880973f6417d40479f6a) (ReplayFast.packedGroup 4 0x8c40e8106804700141d58bb88037000400d8bb7000a0eac5dc4007800e040a010c0070eb5006e00386f88033001c5a2400997622eec5d98bb70952001c0018bbb02e62edc576800506b6006407480e70afe1fac0758009000211ec1788a3117721d6c37c858b0daa2b4c568864f004500660018bb700122eec002835b09520b72004cbb11776008401387cf00060064002835b00021b0461883c3027e0ba421183db0bea2ee4004821310d621a451882a9003600a40638131071a00ac0018a9f0ed62afc36c402b93c20ff45d98003000a07ac395880e80531db45ac886900062eec5db800506b60bb4224818d00be2ecc2bf87eb0299009e0018019042e186c18d4019800e2edc002801907562ee2003c0071775005600e8015176100960018769177500765dc801d176d006e06a801a803b0074001402187ae0f0c1ec8b75177211bc23587cf004a009c3e783d9004a00840228103003d009e000842307ee2d645688bb702620d2c5d9857f0a06164c5d8402581ba000a011c13105d90086109813e803f1c4c0764015976e005400c812f03be2ed45cb82bb177609645d9812302c605c402740198046000200ac0071775002e5d98bb7001626ac4d6801503662e5c4d38001124e0d9c5d88af315b100564d38001177603743e7876906de))) (q (ReplayFast.packedGroup 2 0x2d640018bb516ea0062005c00100220db400780d717710026000821310ce007a002c0010026005c106801e80072eec001800b1771000e5db800101ba0f42000c001000600845dc800507562eda001c01b18ea000c5d9821300122ed419b8bbb01ce0e7c002835b02e62af436b876d020a2c945db857f0fd6) (q (ReplayFast.packedGroup 1 0x1400e8bb516ea000c0038b590031001e5da8867042600140128bb2800b2edc5da8003000e00041b180dd00120014027400980162ed400680110012) (ReplayFast.packedGroup 0 0x2ecc0018bbb000200140018bbb099a0002002c0150406037437840039776))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808a40400600000004000a000000004000000008000000820100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808a40400600000004000a000000004000000008000000820100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808a40400600000004000a000000004000000008000000820100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 59, 87, 122, 157, 159, 174, 205, 206, 218, 226, 229, 231, 235, 243] 0x808a40400600000004000a000000004000000008000000820100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j12.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
