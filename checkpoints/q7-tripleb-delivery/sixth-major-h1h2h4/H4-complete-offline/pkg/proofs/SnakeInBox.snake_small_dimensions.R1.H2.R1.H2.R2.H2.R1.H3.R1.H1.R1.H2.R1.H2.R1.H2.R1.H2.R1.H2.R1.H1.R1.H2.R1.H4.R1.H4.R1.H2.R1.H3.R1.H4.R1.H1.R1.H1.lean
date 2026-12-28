import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xde1ac3384f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb7d68236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1422644b889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf05d9256)) (leaf 0x1da344668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23a4738c9)) (.fork (leaf 0x20220438861) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb212423809) (leaf 0x124818)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1622b41882d)) (.fork (leaf 0x1622a453889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x10ae0e264)) (leaf 0x1b235c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21d432835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f899) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xff5f725e)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe3dc024e)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1622bc568ab)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x11562326a)) (leaf 0x1f63746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc0d7a2f2)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf85e925a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3345686d)) (.fork (leaf 0x19623445883) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdd5b324a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023e440879)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x110619268)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de39c63867)) (.fork (leaf 0x106a0b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x122814)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xea1541a815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x131832)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2644a893) (leaf 0x148860))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1298a2)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d239c728e3)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11c63126e)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 30 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x202384688a1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xbcd722e2)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf45e1258)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13224444809) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12589a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xde1ac2784b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2b7))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10d613424)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1d239c53867)) (.fork (leaf 0xfe1dc39867) (leaf 0x13666527e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xcbd9031e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12222408809)) (.fork (leaf 0x16629451883) (leaf 0x1518f2))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1025fd260)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a228448889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe65c5388)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da394668c5)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x11862926c)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea39462865)) (.fork (leaf 0xfa1d439865) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x4e01c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfbdf03de)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19a2b44688b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe05b9370)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ee35c5b897)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xda19422825) (leaf 0x1358ba)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x104a07) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x123816)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x7a0d416825)) (.fork (leaf 0x16e2bc548a7) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1328b4)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xecdd2254)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11a804)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x139842)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb9d6c236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1722644a889) (leaf 0x14b866))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf25dd256)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1f23a472869)) (.fork (leaf 0x18622c41803) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd8daa248)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x20230440841)) (.fork (leaf 0x1d22a452889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10c611266)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1d42a835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc9d8c240)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x11620c05803)) (.fork (leaf 0x14227c48821) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1005f93f0)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14224446889) (leaf 0x14685c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x128820)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x17e2ec5b8b3)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x116e2626c)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca38c62865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12de54278))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc2d7e23c)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x5)) (.fork (leaf 0x17e27c4d897) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfadee25c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1962ac45883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x17e2bc4f88f)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11161b268)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021e43b839) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x107145) (leaf 0xd1d9c244)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x106605262)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xeadce252)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x11e635270)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 31 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce394718a3)) (.fork (leaf 0xee1cc31853) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11d88a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xb215429845) (leaf 0x12d82a)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da394668ad)) (.fork (leaf 0x19226444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdc5b124a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xea1cc32863)) (.fork (leaf 0x15e2b45582b) (leaf 0x2bf))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10e615428)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xca13424845) (leaf 0xcdd94242)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1035ff260)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16625449883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe75c738c)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1b235c6a8d3)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11a62d26e)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xea1cc32835) (leaf 0x13e84c))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc658523e)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x6a054)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12f82e)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f63cc59873)) (.fork (leaf 0x15e2444788b) (leaf 0x14585a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe2dbe24e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da394568a5)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11462126a)) (leaf 0x1f637c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021fc3783f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x104147) (leaf 0xd55a3246)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x109e0c264)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14a864))) (.fork (.fork (leaf 0xe214427849) (leaf 0xee5d53a8)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb5d64234)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12263d272)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 14 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 17 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be36c6b85f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x125643274))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb8d6a236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22644b889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf15db256)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e23a472869)) (.fork (leaf 0x12622c41803) (leaf 0x142854))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd7da8248)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1722d41c835)) (.fork (leaf 0x1d22a453889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x133836)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1d432855) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x120810)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f891) (leaf 0x150870))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xffdf825e)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16224447889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe45c124e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1722dc5a8b3)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13683c)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11e80c)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023e460881)) (.fork (leaf 0x14227c4d897) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf95eb25a)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19623c45883) (leaf 0x146685508))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12689c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023fc4087f)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x110e1a268)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee39c53867)) (.fork (leaf 0x10c177) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xd0d9a244)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x105e04262)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe9dcc252)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xb0d5a2b2)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1388c0)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61d439863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xbdd742e6)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1b627c4d893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf55e3258)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19224444809) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdbdb024a)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x20238440861)) (.fork (leaf 0x1762bc568ab) (leaf 0x2bb))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10de14426)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de39c71867)) (.fork (leaf 0xee1cc33837) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xca15422843) (leaf 0x121892)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x15222414809)) (.fork (leaf 0x1c62cc51883) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x102dfe260)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14785e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe6dc638a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13783e)) (leaf 0x1f636c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1d439835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x10613f) (leaf 0x11f80e)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x6604c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfcdf225c)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19a2b44680d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x12781e)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f636c5d89b)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x113e2026a)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd45a1246)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xea1941a825)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10960b264)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xeddd4254)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb4d62234)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12163b272)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846e8d9)) (.fork (leaf 0x108a0f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xbbd702de)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1722844c889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12c8a8)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d239454869)) (.fork (leaf 0x18624c41803) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd9dac248)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xde19c27847)) (.fork (leaf 0x1d22c454889) (leaf 0x2b3))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10ce12422)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1d239c638a7)) (.fork (leaf 0xf21dc39867) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xcad8e240)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f821) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1308b0)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a224446889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe5dc4250)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63cc5d8b3)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11762744c)) (leaf 0x1f636c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da3a4728c5)) (.fork (leaf 0xf21d439855) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc357f2fc)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f63d4798b3)) (.fork (leaf 0x15a2444688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x17e2dc4f897)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x111e1c268)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021e43a839) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd259d338)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x107607262)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x149862))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12a824)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xb2d5e2ba)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11f637270)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x13c848))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbfd782ee)) (leaf 0x17a2e45a8b3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x17627c4d81b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xf75e725a)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3945686d)) (.fork (leaf 0x11e23445883) (leaf 0x145683504))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdcdb224a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xee1cc33863)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1348b8)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce38c53867)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xca15426845) (leaf 0xced96242)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7a0d40e815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x103e00260)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16626c49883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe7dc838e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11b62f26e)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 30 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ea1d439835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xfedf625e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e638c59873)) (.fork (leaf 0x15e27c4788b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xe35bf24e)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x17e2dc578a7)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x114e2226a)) (leaf 0x1f63746d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d239c728a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13e675282))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd5da4346)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1568fc))) (.fork (.fork (leaf 0x10815f) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12b826)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb6d66234)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12363f272)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1ac3382f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb8569236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722644b889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf0dda256)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x20220430841) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xa212422809) (leaf 0x124898)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722a453889) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10ae0e41a)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21d42a835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4c821) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xff5f73ec)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14224447889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xe3dc037e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x17a2ec568ab)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x115623444)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 14 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc157b2f4)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023fc60881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf8dea25a)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23bc738af)) (.fork (leaf 0x13623c45883) (leaf 0x146685286))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xdd5b3364)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023f44087d)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x110619430)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de39c53867)) (.fork (leaf 0x108177) (leaf 0x140850))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x122894)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153876))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x105603262)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe95cb252)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x138840)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xea1cc31853) (leaf 0x128649276))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbd5732e4)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf4de2258)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15224444809) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdb5af24a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10de14266)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de39c718c7)) (.fork (leaf 0xfe1dc39837) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x121812)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1322240c809)) (.fork (leaf 0x1662ac51883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1025fd3f8)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a22c448889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xe6dc6250)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3946a8c5)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x118e2a26c)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 26 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca31452865)) (.fork (leaf 0xfa1d439855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xc4d82302)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x5b036)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfc5f13e0)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f63dc79873)) (.fork (leaf 0x19a2b44888d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xe0dba24c)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1be36c4f89b)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x11361f26a)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13be70280))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x123896)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15587a))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xed5d3254)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb4561234)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1398c2)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 13 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x126645274))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xba56d236)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b22644a889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12c828)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d239464869)) (.fork (leaf 0x14624c41803) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xba15426845)) (.fork (leaf 0x1722c454889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10ce12266)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee3a473867)) (.fork (leaf 0xea1942a835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xca58d240)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f821) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x130830)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16224446889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1288a0)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3cc5b8b3)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11762726c)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf21d439865) (leaf 0x13d84a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc357f23c)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x85)) (.fork (leaf 0x13e25c4781f) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148689288))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xdf5b736c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ea3545a895)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x11161b434)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021e43a859) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x109145) (leaf 0xd1d9c336)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2b452825) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x106e06262)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13e2644b893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xeb5cf252)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xb255d2b8)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11ee36270)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61dc39863) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbf57723a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12d8aa)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3946686d)) (.fork (leaf 0x1922a444809) (leaf 0x145683286))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdc5b1360)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde1ac33863)) (.fork (leaf 0x1762b4558a3) (leaf 0x63e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x134838)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce38c63867)) (.fork (leaf 0xfe1dc33837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca15424845) (leaf 0xce595242)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x152874))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1035ff3fc)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a625449883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe7dc8250)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ba36c6a8d3)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11ae2e26e)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1cc2a835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc6d8623e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x79072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xfe5f525e)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e638c69873)) (.fork (leaf 0x15e27c4888f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xe2dbe37a)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3945a8a5)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x114621440)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x107147) (leaf 0xd5da4246)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15687c))) (.fork (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0x109e0c416)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xeedd63aa)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb6565234)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x122e3e272)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x125643484))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xb956b236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1422644a889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf1ddc256)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14622c41803) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd85a9248)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722a452889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1338b6)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3a473867)) (.fork (leaf 0xfa1d432835) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f891) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xffdf83ee)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1a224447889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe45c1380)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc5a8b3)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x1368bc)) (leaf 0x1f637c6d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da39471865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11e88c)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023c460881)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12e82c)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1de39c5786f)) (.fork (leaf 0x15626c45883) (leaf 0x144858))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdedb624c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da3345688d)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x110e1a432)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ce31c53867)) (.fork (leaf 0x1021e43b859) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x103145) (leaf 0xd159b244)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x105e04406)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1aa2d44c895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xea5cd252)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xb155b2b4)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11de34270)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 31 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11d80a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf5de4258)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15226444809) (leaf 0x143856))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdbdb035e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xda1ac32863)) (.fork (leaf 0x15e2b45588b) (leaf 0x2bd))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10e615266)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13766727e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xcd593242)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x19222424809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x102dfe3fa)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x12e25449883) (leaf 0x1478de))) (.fork (.fork (leaf 0xde14427847) (leaf 0xe75c7250)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ba36c668cb)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1378be)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x10a13f) (leaf 0x11f88e)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x6704e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfcdf23e2)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f63cc71873)) (.fork (leaf 0x13e2444788b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe25bd24e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x17a2d4568a5)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x113e2043e)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3b83f) (leaf 0x141852))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xd4da2246)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2bc538a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10960b414)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc214427849) (leaf 0xee5d5254)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb5563234)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x121e3c272)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021c437851) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbc5712e0)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1b22844c889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf3de0258)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x18628c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12581a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x2b5))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10d613266)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1d239c63867)) (.fork (leaf 0xf21dc39837) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xca12422843) (leaf 0xcb58f240)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x18620c21803)) (.fork (leaf 0x14e29451883) (leaf 0x151872))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x101dfc260)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16228448889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe65c5250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ba354668c5)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x117e2826c)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3a472865)) (.fork (leaf 0xf21d439835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc3d802fe)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x87)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfbdf025c)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f63d479873)) (.fork (leaf 0x19a2444688b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe05b924c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be35c4f897)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x111e1c436)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x102a03) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd2d9e33a)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10760740c)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12a8a4)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb355f2bc)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x11fe38270)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 24 7 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61cc31853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc05792f0)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xf7de825a)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13623445883) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdcdb2362)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023c440871)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10fe18268)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x13866927e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xcf597242)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x103e003fe)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x129822)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63cc6d8d3)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11be3026e)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 30 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf21d432855) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc758730c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f899) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xfedf63ea)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15e27c4780f) (leaf 0x14c691520))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe35bf37c)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de39c578a7)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x114e22442)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d239c72869)) (.fork (leaf 0x2022043f861) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd65a5348)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10a60d418)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x13225c4a889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12b8a6)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11b806)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13a844)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b843c345818f1e27543c6456f91e61cfc3c3450b8b26142a2adc6630bf21ae22aac6970d32251a2a9c93b118e277c4614551926201dc10380da8a9f208441183ac8a8f23cc49d4545872a14f622a84208a531ff4400894688b3116448189328a1f1e5c28745278fe21fac4a3451186260c541d544ed89da1de4287c79b076d143614a83aa8a1715e441185568a13176c4df85d488af115422b864087430e2c1d088e50a01141e07d80fd076114164c286308a07239c46d84268a031b4c43d883889ff1cf43a083ac89db24e43ba83470ef1137618683090755136e498836700da035a26cc311061e0eaa191c2ed05e60ec218dc3cb06460c6c03144d79b16366a23fc47f17f9134e23f8bfa89a311fc5fc44cf88fe2fda266c47f17e911ae2358b16899711ac58a44c988d62c4a263c46b162113162358b0e88e311c458444c388e22c1a260c471160912d62388b02896711c4580447788ee2baa258c47715d112be23b8ae6895311dc57244a788ee2b8a252c4891515128e2448a8889431224543449f89122a1224ec47914d112062408a588937120452b44838906292a245c483149111d651d848b08ea28b224cc48b145109de496827684cb24a413242639252098a09fc92d027d04ae494812a810f24b4043404d925a013224bc29107bd125620484938ae61762248c5dd0ac616da247c5450a8e251a04cc099075512361e584e50e92137a242cc0f0dc6304223fcbf100022fca23dc06d00c5013e49a82c7009e0b3a23bcadf079a2b82238cafd0afe2bfa237caed12e62bba236cb190b322c6a235cb0b081e2c32071c0e31569002e0058ac5156a11b4005848709122b142358a7b15162a740058ac7154a2aba236ca8f12da2a42235cab514e22594539400b891a11bc2448a8d090e29fc2428a6f0902297c23f846d08e211dc23d846b001636646cb89ee8017002c4fe446b88d6282a23dc47b142911de23b8a2288e311c4519446d88da290a23fc47f14a111be244848708f212042418aa115462a445458a7b14fa29cc5358a591496123c23a846f145628b45138a1b048e2862247ca3b0a4e28da246caa51565122e2458a17078a2862245c46f1435122654083d51505121e23c848514d911e6243848908f211d42378a3d147e28dc5158a2d144e286c1228a188913120c52644878902296a242c485090611fc527448589022972241ca450006291a240ca530796295223fc46d08f22902236c47108da28c2238c47708e2288223bc47b08ee284a23dc47b08fe365c6ca89ec88ff002c4fd447b88d6282223cc46d08ea28ba236c47108da287a238c47708e2284223bc47708f236546c989ea88f3002c4fc447788d6281a23ac46d08de2872236c47108da283a238c47108ea364c6c889e888eb002c4fb447188d62812237c46d141a11bc2388d8f1b1a2792238c00b13e511be2358a0088db11b42378d911b1e279a237c00b13e911b6501846b925a27fa005c92913e1002600489a5001511a600489a30015119e00489a100151196004899f0015117600489950015001e0048989001500160028957000d103e0028955000d0f560028953000d000e0028951000d0006000894f00050f36000894d00050f2e000894b00050f16000894900050ede497892b12850ec6496892912810eb6495892f127d0eae494892d12790ea6005892700110e4e005892500110e46005892300110e2648c800a870b241c00543839022002a1c0c80f00150db6406800a86bf1bdc003435d8de6001a1a9c6f1000d0d1e3778006868b1bb400343358dd6001a194c6e9000d0c7e3728006863b1afc00143018d7a000a17ec6b700150be6359800a85ef163c00342e18b1a001a161c58b000d0b062c28006857f160c00342bb8b02001a15cc54f00050ad62888006855b143c00342ab8a1a001a154c50b000d0a9e2848006854b141400342898a06001a143c501000d0a1627f80068507133c00342818996001a13fc4c9000d09f6262800684f3130c00342678982001a130c4a9000509562538002849f129400142498942000a123c49f0005091624e80028487001c24d80048483001c24c8004847b001c24b80048477001c24a80048473001c2498004845f001c2488004842b000c2478000841b000c245800083c7000c24380008363000c242800083570024240800a835311ec004418188f200220bdc477001105de23a800882eb11ac004417388ce00220b8c40f0011054e1c18008829f0e04004414d851200120a5c287000905261428004828f0a0c0024145850200120a1c27d000904c61248000825b091c0004129848a000208dc243000104661208000822f08f4004411584760022089c14f0009034e0a6800481a3052c00240c38292001205ac147000902760a280048137050c00240998236000204bc1190001025608b800081270454000409182260002047c09d0009023604c800480c3025c002405f812a001202dc09300090166048800480af023c0024055811a0012029c05f0001013e02c80048053015c0024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1ae2193c32712711b0e00086c28df3001437c47ad88d211ca06dc0db12611dde3bb8938827f15fc09f413d8afe24b409e408589fa24b4042408789fa021a125c00104951de63bc893889ab000c26a411d879a0472192c32512710cae1958938865f0cbc49c432d865a24e22c8c40f0b211e9e1e5806281ab035449840df81be24c206bc0d71261036606c893081bb037449842c7858e24d2232c3c500550b16162893485170014145441188ca104202ec00300b9155e1e68556837b06f449941bf837e24ca11fc007047d07060e08932859f0b3c49a42cd859a24d2164c2c912691e96234891a85d30ba449b42df85be24da3c0c8c312751df600489208ef722fc49d4775919224ea3a7c8c5127512be460893a8847108c49d44838796137a23ec00908f900f601e8934815312bc0548ad315aa2b2c5648aa51262040c55a8ab91552120c250ca8f0a3e2a42054c4a1156a1d3c4988aa51552120c54780a915211dce11281fe8ee3329c35b8ca8817b0a7415083aa817302f405c83aa8bcb2d2c2f28b4c8edb0e3c1d54769801211f2249c5dd09250aee28482bb0bc20eda3b3c7af0f66251a390c721147112862508abc8e2b1c546b0475f8e2a357a3a7c4a1157d1c463888a648e1b1c3453a474d833225d40ce474598c60bd46324739973619445ce4737994e1e746544735973619545ce4733926a0b1c0a382c8831f17c40c783b7000a0ec2398cbd704522f52397cba917562e6c5ce8b8f130e2e1a31dc63b12650b2e16589348e5b24c406b896701a91cae3f9893505220b1a204c409126d1ca649a82cf12b20b2a393c51108511c96201872387ba263c1eb46af8a4e1f8a29ec7990f2a251a292c53d127512ae49880df12b2036a251c15d040a07ea24ec93309f6163a114c2290d5e24ca244c20b03e9121e27d853088f3108449d44778afa1742238c15d03e911be2b586c086770cec3ce893888d712fc172c2e5126d0c161e284aa81c7318c1828c64818b1f844ed87dc801711bc391846b08e2120457d8477094612740058479090e122456d8ac915ba2a3c55280e3151e2b2453080c51261038e5348a7d01c62a44565852514e5038e5458a7915122a7c55780e31581127624e8a99154a2ab2251caa509462abc561800b15b91c8e2368b2488df2cdc59a872308de2c9a391c48115ee130c26584b188da2c8a240c4b10e461284561848109462ac2391cad909422af455a8ad7159625bc56444a189022a94556448388ea2a52240c475093a2a6a23ac4a10e461c9424084830e4211d2392c71114cd1c8e3868a768e4328dc25f8a348e3f2f8c0038be48e3b30740028c1e8e3730ac1518c2c8e33335c4028cd48e2f34c444e8d328e2b357421e8d5a8e2735ec2348d7c894b360c0048d848947127454f84a50e1a121c53d449d89461c4c388849c8e271c3453c471194c224c403c8a62837706ec499470f926615f435086428e1b29c427e8a728e171b4c3be47098ae6175a383c335063e20d231cc57f09fa18e40dd47059076274c41e47038ee624e215dc5d10576175236bc933026a1b5a0e1c1c31265125e2008496884b109449d47018a361bfe3528530887b236421e893a8dfb235440a88c88df70f941f789448def0fcc0ac83d88deb25840cd46f3838e04940ce46f18a0e0ec401b80e08887110c0e581988ddf04e40dd4307926a0f9418382ce8ddb02ac05783aa8dd70e7c1ce83aa8dd30f9c1f889448dcf24dc40582e885470a8c49b46e592721de44e9877a850f14d414385308dbb0c8c16446db8eea24e22e2c7910b8a1e1a36bc1c703811b560dd81bf013a1b460e483b08d9f01dc06b46cb9a2e21fc68c46c98f621ed41db46c58fca26d43f342fd85fa0e044a346c1832e25740cd46bf87ba26441ec46bd926610740dd41d5973607545ce45bf8ec216fa35dc5d91352175a35bc7ad0f4e0eda016c02d12610b8e17189368c53201c31446b596a22d92359cb9b039a2e72356c8f30eb21b8434dc791135e1e2a34ac39508020f5a348c77d12711a0e453866e8b830e2c2e0467f8f2226c43c7467792661aac27a86170be919d62cd86738abe155a314c6b10c5119be1eb899707b5125620384948cdb35142328d468b8b0a942e2466590061602331c8c3139a2322330cc811925196e670845d19c518be6b3862e8caf264c21346458c8a24ca329c38b084509ee206827a8bf317e46b8462f8bf235ba316c87910ee251a2c6c5930af21632315c371128918a648789208c4f23bc47489468a7314dc4d485388c4b24dc20082e48beb17d449946238aca0eda310c937080e0b92302c6050aad187e21d84248be723f42f9461d91e6160419482a9076d186e2ef85d88bf7177c2f189468bf335ac2338d6c8bef186c30c83ac8beb23d42f9c57d0c7517362f185dd0b9a0ca41db45ef8c2e18541d645ed926619144e5863c8ba717444e085d284ef1b8c13b45e9855a0eda2f3c5b1138216ba2e6c8eb11e2251a2e0c5c1127517161af83b6839f2e6c0e78b9c89db13b449c45c18872109a2dfc75f075916ee49b82e7131a0b8a173c2e7126d169e309893a89d30a4c14683aa80f701ec27489388a1b0a6428643298f0e0ca43c6458f926623dc31d458d879a182c2ae85568b1724cc09981c28b1324c4103806b01b5161e2f985f70a1d161610381f88b07) (ReplayFast.packedGroup 6 0xafc31d42a98d220aa436d491b8102027a0fbc20b02a207da2f5cb4b0bd62d32152c791054a1e1a101c20f040625122acc5590aad246613e85d8915724cc32588aa80f701ec06b410d95962b24083810d0761245e2ab83ac922b327c658406580ca1e9a485ccb11981241e14f88b0920b2ffc12f8c009207059c0f9490188020f7a13ac275049509fe13f82670a6523c611281f2850316c414085b691db3404475cd0f1a3923a619d83b091cf212438c85f90fb212c431784a491bb19341db48d98b26165c1d648d396f22e3a468c403117517a627d878d065217a429b477f89ce1dfa464c9330ae2192c32148c785ee0b04321453b8a7626bc29a48c582ba230e1f686be918324ec45fc43b084522f627b84829177059c1eb48b182ce101c1eb48af840608740fc46d9926615f427d88fd0c7502c62b4889d107902b605680b10755097e36c825f127122b649a83f300760b1a455c5750c8522a634785950d15229e20483da914304440878944913f235421e84248b3f16842cf83ac8b47168c1ec489b82b20eaa2cec22303fd166e2ce859b0759226614482ab0a6d22562cd86729127159c1db4353907a0d4c41b488f902e20641d6488d90f621f41db44df89d6137a445c297016221fa444c3d912fe0f7a3b6c38d0ed91b3e49882130d9d221e128824a910b24ec21d8424910724c4109806b01ad220603b832690ff00c40b484648f9f144c24147cd903a207c1d64369926a1fcc1b489388f931fcc49a893107e600ec164431d86020c7443447c587d60e1c24b47c185ea24d2268ccf1199a13423dfccab19751cc66448c9c8e3f322464c471d98ce31ea38dcc3f18a51c5e61f8c588e2b1c7c38d471397422ed233acba11775186624c8b8a8c0b2dd45c545cd96ea2e4223dc47b16c90dee1bd8b42899b2cac5a144c186f62cf224fcb2b16791216242873118d11216242871d18a91216242849f098213346034485890a310224fc5cd093e1f3c5e645cd8ab61f345db455b898a1f245d144c589321f145c6449989321f045bb44b38bbe17842e6449988f61efc5b3447b88da13145a9446d86f612cc59f44618796004c26c847a86f7129c2368b2c8057003c00683c5008e13a4015418f90160dea031c3cb015601b403140078d2e001c2ad418d8bd606340c7440d8b3e20641e685790ac218121bfc3cd103e186433a426b86fe09aa045c37f011509a62068268828311840a0408988c2022223ac4751572126438b8ad0894f11d42538713157519b633687148fab1f5438a47e18cda1f82424c7d50fc120ce6898d229063345469048299a263482410ccf71a0d204e67b8d0490233314386480f994a32da406cca3196d201e6528cb4900b328c65a47ff990232523fecc8319251fee62f8c728ff3318463a47f7899e312a23fcbc108fd1fd65e1847e8fdf2e645d647ed972e2eb23f5cb99175d1fa65b68b8089972dbc5c1400b80162d7a261c00b16b911d62618475152d130e5498aaa894b35cc25244b19ae635e2054c0a9168d126e0548b44801702a40058b488903126c59740a98fd212c426584c30152120457c47e989362cca3f3c49b166112966bb84a48bf335a42fc47159ab21c523f0cd570e291d7e6aa875e8fb3354c3af466d9a5e19b23eacd2d0cd91c8669587208e3334a439047119a4e1c42386ccd30e19134e66884d28cb7333c32d871919b5196e32d8ce68e63314438ec4851879133e60684ce8993302c26444c79812131a38dcc0509811216266871b0e3a300c2428c128e3b1c74610471b8e3630ba23fcbd308fd12d65e884b489532f3c254471f9796127a266c7cf099a1c7c5e4873117b11c7e38f8be68f9f2ecc3e6cb9f0f932e243e2cb730f832d8c3dfcb4f098b2cec259c46d1651129e567849888db1c5c23684c509662bc456684a688db11b458e4717956e1c4e5498aa68917289c24544d7944a122a252c4d7094a1c4c6c044a5894a362226bc4d70e2e1c4c6bf4717894a361a336c66d1a861c5c69c466d8cda3532390c7211a821c5c69b47218cda352a388c7111a7e1c5c69a47118cda3522386c70d0e32337a386c65b19d5134e269871919b9134e32d8ce889a3134438c8cd889a3196c67244cf899e13442428c1a89a31c7461444cf8e3630da264c4c9099e121460c44cf8e3a309a264c71b1869131e26384c9090a305a264c71d1849131e38d8c328983130426384851829131e38e8c2289831c6c618447f88fe13043988be089831c7c5f744b589a612d43988bde896b1c7c5f644a989a212a43988bdc89531c7c5f5449f899e127c3988bda893f1c7c5f4449b893613240548af50981126e2368b208933126426384b509522bca24cc46d163d122e24f870d0e22126c24584990e411ef601e89308f6b34ec2048d3c8f67332c66487b319920da466547b38fe624e236ac6d5126502661ed83df02da02623d8c3cb0106018a271c15d0911137e1e584e309bd1c262ee87088dfb0f2c03580628deb0f2c050808300c51bce0e381250dea1bca339c3cd0ce518a637e893a8013002431447af852224da119c2290465151610381fc8a170f3428544738a8a24ea234c1f512fa07e21abc35708d20fbc239458d9046163204fc3d5013d109e213893a8843108449d46438c8624ca31fc63f1265190632089328c7b18f449946b9800e))) (q (ReplayFast.packedGroup 6 0xfe43d64a6f911a159c41c45618ac2155a536c87b0dbe21b2535c335076d29a64ca82ce8adb0a0c13c85da8ab315b42ac4a1d91b62872533c207033128763018a1c94cb03744b480d4947b139451e4a6386ee0d32060c0c10f4d298605b80bb0755297e38a881294bb0bfc181894491c3238439b893894b7015402c819894b324c403884aa84cb097c1324a57995a29564f88cbd0cb5023e148893480c30184047819880bf017c0468198929717844a54a478c22183c1d642e185c20eda48dc021003e0064368891a921713f427d8a4691c3329c1a08ca88f4b23843d247bf9216134a181cc630606319217fcc6518c60bfc49b4303860624da268c7bf09a1294e4988aa50a3e2a440814a5182ae056c1d54a4f92662e1439c8a4d971e2e92525c931154a040a476c16511d929260ea81cf1289246e283891a8da3071c3684a47813e07244994a458bba15c42ec4a439aca11646b14a4192660d7415f85e88be717cc499458f926613e430b858e947f1d443aa83ac947b1d5427c8482851b0c3c128828d12bd28ee46b89b2947305b40068299006228aa51bc031058d1cbe5d5872f170a2e3a51ac1fb12d207ca519c815146322344384a2f91e618a2516c25105a128ae1d586ed08c9250e4a1891d076d199e5cd86671739262e49a82cb13160b22514c93507d61b72513c0a101460eaa512c3631289288e1b487e29443059468045238a4614841d64a1f8ad620d250ec8f71195286e204840111e621ca50cc291126d097e12f8934940f18243098a06942f1a8c31d47df86d21f7a50ac873137e21b2509c8d5102a2832503ca07126501e603c893094230b8c17384090dc621a2507c60911b6232a506c839137220fa505c61311ea232a504c0370dbb24d414886dc940f047c0e386c0940b048c0ca4a038dc21b0a4b1c9330382258c0de4a018242084c0ca49ff926a0d9c45649fd926a00dc473c36711cd27ee01b82c893f300dc1d845bf8b7e232a4fbc5950b6d27d640a88f3119522f628a88bc92ef23d43bd40d981ae017c06c49498d3e2522473c93504ba0fac16348a9832a030c0cc4101926a095c16740ff81fe04044a248858ad222742d848118d4a22a23f3c89d07b60a4449a4653927610dc32944a792761f9c1cf84a68fcf24ec21d8426894f1364442410388ea129c0818ab48fab10ec19347b58f6a239a3d9c7b50fa91c563d9881089a325dc3d984d08e231ed4388465b8f66196a26bc4d70fcd156e4828714898f2414263448b89ae122c2ad8bba8993241426447f7920a1fda24dc4d70935120626b848086f7122c26b837a8153135c054461989ae122c30c44c589ae122c26244858916135c482848518f5130624584d7098127ce24584d70ab62ed223dc4d7091611ea236c4d7091611b2253c4d70916129a23ac4d7091611d224cc4d7091612645c847e980161fa2265c00b099521263da88488cdb1ed433647e18f6a1f82390c7b50e411c663da8718904325dc410481392ee204a269c7b309a51c363d98cc70e1927c64bb8cf282cb25dc67a4139827204720b0c16102ca0eaa4f7c16b02da0eaa3dbc6b3175119a63dc87b70ee9199e3348667076d27b630786110d4215f418e83ad0b3e093c23b49eb91ea255e46a895693d305241d849e78b7226e42d949e5880e05a41eb49d78062035a0dfc2290d5606fa4e8cb9b03c22e724e7c93505e600dc16649cd927201dc2258324938b24ec30988f70ef511a61038468938724cc47a857d0c8526de2b58569033926ce40a888d107925d63e68975075926be0b389ad844607ea4d5c6d3076d269e11280a503f1269624584d708da179435a49a387e605744cdc3d913360f6a4d0c36906b21f924cfc2c9132b0bbc178894493270c8c13882e892bb01dc03c86da896f24c406c895d01b90c1625b84ad06091c1e2da85e10e0e0eda22fc8f308bd1b3e498803b06ce1b3a4c7c22303f92636627893718de31c44c4c74518ae30e4621498588721b024bfc63d138a18ea4bec0b3040e11a24bac8d509871b3441b400b89ae130c4be8b3912f225d4005497d8936002a4bcc187164d25de676881b19dd135e576856b15dd122e24587bd09ad241648289348f671ecc49a4975890202a227ac51509ea120a0fbc0a5045607da01fc15d08020f82017c15b005d00b601f802d08c925ce28c84bd0609040e565810315910cd619a887092df0d541a6496d8a2a14641d6470784fa1c1c2e2883492cf011c017427d868e0c7c3c8402f805e1192123c27d050614ca122c247048a14c21aec53704f214c21a2c35d068a1dda4b2c167045607ca4afc27304950cd619a88688a8310ac214453f8a8214fc4a343ed82ba0fb41ec49598bba15c42ed4957902a1e024aac8f31279254e27d864685f70bec1d8495180fe0192481c2231205253e14b8934929b0a241558532929717741db49498bbe17524a1cb9b0cb22e7223acaa508e92506635893f9886315a014c0db0052035a0c3cb4b030e2d3249ec50f0d36160436f84f1076d24be2b9887105c21762496c79b09e21e32495ccfd1a15197632e83b692531b7c1db492789fa18ea492c4b10949246623b857d123117c65a585f11699248e5b88b78858724cc2b885d905861912490c9330ae2190c16185d8923f10e4214491d973619745ce46c9994e1b2465442bf8c82) (q (ReplayFast.packedGroup 6 0x15fc09a8a6d1006205446a88f3125a24f44a584bb15d614242eb80b1037e211427e856e9217102449c88d5102a282c40183d115ca242a416c4010791030e49c88d5126e2bc4207856b0186026c479872b07ea0fac41688030e0d20b60e08963037a08a427e8803125a2ba413f893c8e0f15f440a870511e6235450e822f0bc21c1c13384ad0bae17bc422891709f215ba395c81511e624e41ef890108121cac1ef840912022054479893911aa163428185190c4a287449487b914651cae57783df102a23cc49c88d50afa2b0443c88770c4a299c2878a1d00f2200437287770e56149c416803d0bbe16d2577c1c10a3208a42bc85d9100624b45774a3389ce13b250ec50f154613cc2c046258afa0f7c204822f123226a457545198382258c0de822909fa200c4b686248a0723cc2818a1d0382258c0de822909fa200c28c862586ba24f2305c5990d7d16ce49b8add0eae0c3c49c8129025a000430583230c4a0b941738409101616cc5198af3126e182c1918129025a0b9408c83d112621ca2579c81511aa22d44988ae191e62b942e5887110fa12ec5704ae5946a08a4479892f09762b86479893c9467202c08c812d137a0f444988728937b102456e8757061e24e400088d5116a242c2c983ad126228d411485d30afa24cc112896d09ee14c2485c8f31272242c51a893092171c2411485090bc224f245ac9130bee27d22d9c8f31016102456e8757061e24e409681310b66046409683d10e5224c22d9c3d907ea0fcc46a8597126212f4384893d0b2e08bc11d85e1095a0aec2d98229146a244c33589f48c1724dc56e8417025a04c43058af115ca205451988b5137a24c45678071040e24cc02f806114b2029440184bd0d56242c2984a33825a1d5c20b8add15c2182c098893715e22b9440a8af3116626f4519893095e70c3c49c88d50eae27d248dc07112352afe25e8a9e94672b3c038820714ce078451980a503f208a44e14a339266200c3558abe937b165c1ea841d0ad22b9c1ef890108122bbc49484b90a122bac11489bd0afe070402c86bc925328cc4468573125221ca577c5e112962234576c6df10e52b9e2cb83f507d628ec2f084ad0b692b9620b830f127200045728aef15da0eb42c98ae695cb105c00085ef15b22b92578c3f302ba1afa576caed12661aac24e4aef8af215f41d6893315db22f456789308c17105c000860b117224c4576820d12d92bb64998acf0b1a25b2305c41700022bb44b6860b0c2a2b92576c30f127223543ab89f495d70f7c4808409066a252c2eb4ae987ea0fac38385dd0b6908360f1820d0b26157c2bb891695cf19cc1d64ae592662b3c4984673903e19ca570c913061e24e446a875715c22b943048ae295cb1d5c187893911aa244c4fa4ae39266105c567893095c3184c4fa4add825a04c456e4adf926e0c8c3104a0b9226282a56ec8b1126d2b6e0e581c51289256e0528ada8a07140c56c88ca891b183424642e9926e0ba44ad82e482072a940814adb844a161256cc60b0c1a0eb256bc5630c962b562ee859095a708a4350858495a30c8c1724a2586de2892567c1c900e2299a410cbc704322f12054c8210152260c5a040a981522d624c1cb4b169a260c59c49178f9a245a566c835158f278441b45438a8615241db4ac588120f5a561c07704260652560c409080221c255fc93311ee13ec52040d99262081c06c4abd89f60d721a7c34d06b60d3c4a2499f927620544cf426f84de092a55dc93b09b222fa480c3951201259e0af89668b83170449d45138a26145c1d64ab9926e012c1bb82de93b31e1c4ec8788956f0ec4368807514b7017c0308a5b013d2ace059820b03e92ac649c87f30ef122ae49988f50c0622ac46e86428eb31d642c14aaf9a36342c67e8aad94aa1cdc6564aab840e1bb40fa4aa98bba15942db4aa780ee0652551c50f076e1b7c3c84aa1840e02cc0fa4a9f8d5611da4d5c8d5111a26cc50985651355261e05f896492c31d4c40187dc865f2e6c0ee8b9c865b24e41968961065d25ae22487ac8fdf07d44b581fa8fd71fbc3f58b9b173a2e4c5c3898717092a7637584209537235c41b49cb840e07fa4cfc93b095e272c3ba498f922607d2482c167131d204e49a86fb133d1c56316894711be20e20b2c71502c91c363868164898f1c3440944a98952131a24dc49b16b120860548b5a82cb0594410465b82ca340a267c65b195632fa264c4c9120a133c6264a11899231224f8c4c9188d196e32d89f089a7330c2694219843224c22ddc5bb142129be11c8a6e9533081c05981670b3922f639d84e51179283e3a38a0e94f70e7453d4a1d8e7e2872440c93908962202442c3f31109259e051896692af255c49d49eb93d624ea058c3eb0161181e30384e50f9d21fe14c887e94eb24c41aa855088c30034230429d853a29d2146c39b05192a5e3aa88bc805f02bc0174a958c0e13ac27087ce84c7097c13144cd89ae133251ec601147925fe4bf8932952723cc3ba4a69926a0a4437d87ad14d12a3e47b874e951b05c44a24a8b872e0e641d54a898c1212ba543c0b70f4d2a1649d86eb0845283e4898a0e95071bac1254a8191aa24ea53fc50d126929f649d873f11e6255a53dc93b103629e6479855294ef0fac1ec4a75872e257a539ccc109a529c63a084f70b011196024846487f3) (ReplayFast.packedGroup 6 0x24ec18588be8a83113c2a04201840208740fd472f89f623f44ec42cb8fb218ba0a9c2c70596054c5464651880a2652215c93b0856113c21344a18942292a305c6510e5e182a4d2cb61094226923dac72f0f691c76328871c891712845b0848a8fff19443ff46618ca219821bdc4a106f518662508b610c3113162508b610989130625084c093e712845b089f288f712845b0847a88db12842364475894211d235acb610d6912665b084a109311fa65b087e880172d840058b6d170517e639785f88c5f1cbc3174ae98ca231f2573cb6116d52b965b08b6895c7194463f47df8ae621f43ef48dd8c962372019c03300552b8649a8359115912165b086510942313c2424add8d662e12567c25f0e512a465d38b710c0916ce2d98a8991aa01dc49c46758cea12a2534c93b11ae2a222e5c1230b95034e069819c8e5f358c47f8d648ca331dc3ab8c7883c32e5439741d38ca2074c49941dd83c207741d847b792662e1c5c987b6905b24ec416842094871b443a64a3780e21d3201cc03905e6262a2e1c0390db916f62de85c3066928ce5108d0e9453090411d888d0dbe2852507c241047622324eec7bd058d276e2938690937b0d9c51b495b90f620fa44dc36712b5057e0af889a93331c4c2ad498d926a0ec401b8a2892c70974167495b806e0b42494c76d13de0f62492c6d1076201d40ce492390f628320e8cb9b03a22e72490cb710d662de45264917844a057410580a503fd0d7e36f8a1506be1a6a485cacb159215342a5894692071e2c4ee878891db0eec1ed46c3875a28fc36148b5926e101c14882de90df1b440e1486b8942292a265cb7b171e132a434c9f118b520b64cc842483b30c8c0ec89948e0724e438189db0eed20861c588c490230fac1c583de8ffb05743fac3f307b516760b3859c8f07143c3c1878506b91f7e43789d510e11cae2b287048db324cc35586d888e30814238470789522e945dc46bd840a07f2254c8210951156e410855a896b208425a469790421fd223fc82108fd121641084848d1b10f43ba4673816624c2336c2070fdd10ce21987ac80a7014c0dd43c982760f22335c2050b391896203866e8c17310c62e860b0ff231fc3fe8c8f100a327c52f8cb1105229cc47687b48c1731744c645df9276244c3a9877a8bb72ea439787391245172e22581948b6710f446b81948a470eec1f587048a330fcc0ae83d88a0726bc4b48902858724cc16189b11241132e3598ba4886b0eec1f5883485c30a0417085b687eb10d43d643bb87ea24d217dc86913c221aa145c6ab0afa191a071cc6318ca038c17d41bf91aa27d209fc90112f61a52026c04d126904662ed85d9097e102416f41138d1a1a4c4a3410395b611ba061c369115901360268930813709244f3408992261824408408780be2962028c07101c1013606184bf126e2b741878939025a04c40268239047a01441ef860b08121c22026c93702622bc4187893911aa04b408c804d126e030c09883df05ba1ca2028c3f507d626aa026c11311e61d5c187893900020fd41f5881500a2078c2bc86730abe22d42f78353009a252c401892c80a30fac3658cf907ea06fc5b8811315ba1794593809b11e6030c25f89370e8a313c3ab830f127204a409680870bc226ac1ea8323011210242008d0918760144355847681131b9c49e4087902a06fc089809b11e6030c25f893715ba005c00885110eae046409680010a121aac02689130a4622d44658ae30cd60c8c4f3803d04921f7c166405190422b7459c849b16c22dac265848116822d545b48b7f0fd62de45ca872f0fea349400b80110a221d5c63c8a43061e24e439b8c97190a32e40008933170e1acc5c78ba5177e12d426487fb0cc2201452f882913e2316c6378c7f191e327c6588a731442343c68e87190cda17e4492862f0ebe1c4468d8d0b19fa29546568c9b191631f46358c57188612a45dc86751762181429186b51522040c24f404d92662b7408980c3097e142411481bf013623cc49b8417002e00443ab830f12720464094801512b62b3c1918803127a000c02683b100a2050404480870d7a15fc09f85d710c20eec3c8879d051506fe0618937061e04640968131000206fc1ef82dd0e5106fe2c68939100606fc49c88f30ad21d5c4968ae6837f0eb456c88bc813723cc0618add083a105c3ab830f12720004089809b1006007c00d840f097e004400a81bf143a17843558508837f24cc4ad81c7009a24f402885e10112142404381be8137205446a840f11e622d45078a0b03c624cc0e386c10136146209ac5e1095a279a089c0c3097e04b409885990b2e0f5c40189bc818724dc56e841d082e1d5c1878939023204a40968131000216cc4988815018616542cc859707ae1a5456281130b96200c4de4113946a08a44018ae10ba5030e09a80c3127224dc578840f0226027436085690a06205449c88f3126e100448588030c4a2872281c3df07ea0fac4018706822724e447980c3126e2bc42078503022620b42ef890b0d2e20543124697900628722efc8f3081e24dc1ef82df05ca0fd41f5880305de0acc50e8707040e157c0eb81db14d20de44b686ab1579140e40a893911aa1b042b485030e5624241fa83eb01621c1c43c88770a521a5c2ef85b6826b24cc0e38933102a23cc0618939126e103c360858d0a32)))) (q (q (ReplayFast.packedGroup 6 0x2dbc20782b10646041c06e42c1953224ca134c3050759098e483814683530b0417b863c831f13dc3c341478e76270c114851b04be101c49a82910c42206c08d838b15d6200c3b788fd09f62dd433289d90dc62dbc45a814705de06a407c818f06ba0df4446826904c628323b7c9c3044624ca131c76f04c5188649a89c30452146c4018b8109f62dd414886209703270c111893296ef13ec47e8b738b060eb24e1cb7302360e7c4e1497190ee21e44b84b75897e012c29847f582aa1fd25b9c8b1052224d2310c40707be0abc27d86210dc623f43c34b6f8dc60b925b6c6e315bd2dae3b2850f0aca20d2526cb79149a2c0a1fac3ef07e92da626685e516252d9e35184869387059c4e14b5f814a2d7a5b2c89d07bd049e0e381268287050c0a382e896c7141c25549e5880e27941eb8b6182c60eaa445c3710df5049e09386c0809301244454b5f82ce08ac4e54b5d87160f7a5adcba509692bce4f88af28c7721ac31d4b1980c20ec24e1c6ed1395247663787fe8c87266439c81d68c7713345894335902a0cd22fac9330afa2464144c63b0512190a19ac93311ea15f42fa89c312320a26144833482af24744e8815691932324658495f8a1a1462463c4fb0f1921c649b8c4f0e8a2c6214dc29b12bd0cd64388335118e0eda5acc2050fdd2d5e4a1800302812d5614b851886b7111c1ad464592661a842fe864482bf057c1ec4b53849e098454f44d3995a134a053c0a714c52c8e3528b2296a305745594b4f9422316a5a4c2ad0a71191649985710c9619123bfc79b0efd2d1e0ae8aa088ef1a842d084bd08ed02e605c8a62968b235402e47b594be1ed25a1cc5713323112501c6cd14052b8649a829715c118c62fe88dd0c61167e370859e965f10f446a8422896315f419a44a5896212924d8c6df05f523265738c9e8c8b19144d888c895972b2c2a18ac88c031804060499d933a108a58bc28f14c52bd623a849e95e7316c573cc6f149d2b9664b871e8c3f0c2c30f49ad90fa17120a8c15113592b8e21d80770331228656588a11591282e2268af280bb205450540418082017254ecb7116f2173458b48fb994232c20ecc8fb0acd075e5b884c513322b744f9418d83b2075c4ca4157831a2d2a090c1570241175625d85d494731bb4498495f8626257a33fc53d0cfd083610a861504191a5e008800f1471132634b84c888ff11fc26447f78d2e1fda2fcc47f0fed12c62fc84b08fff2b8c3ff4a6f95c63242527cae3191d126e24d8ae6815302a457344b5977e12d24decb5715c92506597893a912b2a7449d474995ea24ea01cc03912691c4e4de89348113146c044460f847a29ba22fc45f127513d63a484f48ac320642b0402b814600aa2acc5930ab115ee30788190af62252095c56b0255132e4a08a4e82b7132c527403382b600ca2adc7130ab51846499861109f21a842f9408381060eaa59fc4bb0a692cf60358194964301ac37a4afd95962b24590810c82232b2c564811111422b6c57e4a17926613ec50b4b3b8872108a59bccb1192e327a3d8c06f0f61019e03e80668cd7054433549f393e6156a345c5fd0d151a9e47c86a6966b2e9433a47bf99421efa4a0c94109952cce64b8c9a960f143c4468b07076d2cc62fb81be89530edc00286d08917122c2544b2f886e13642114b2d911a21ca595c20503f51ed65398d0919f21b2c3da4b298d6a1732592c7f306ce1b92575c23d15d51c4e30c86b30e252c8e25e85d0960f1b7c36986f892ff24cc47e84fb0d5615f44bf4ae998da2ba24a0cb231749189e4a08b0685a72b2c56482d3021915361918728806702ec019454b95962b242a5854d0c4d2c8e39c8b868bff17fc2ad4b21800a150a449c8930e092c7e32d8d0e8bff1d7c38945618bfe158258ecc3b126a24dc62787450e392c6e37684889633315c58841119596044456446bd844a1af258bca4f0d662e9258acbbd09692c4e5aa8ae4858b0b14163413985da0402090c121027106360c68b4c89eb139427a4b1198d62ba2169c40f0a850b1616982c492e3123c446423f893e1ad2110c221047d18060d1819c89eb180427a4197832e25c40cc4b0f8d6a2dea3afc6b50c0918be3af862e961b311462b4b0b94aa310c6568c5719362c266358b0795d2322a475c91911d52a460a080051285293e5bd8b85149e2e3c5484b059936295a581cbb9095129ae35a8b7b171d019e03387a6925f111c4a248eb925e29aa3dac829144223ac3da487f8bba15942da45618af61582022c045014621fa580c4f10b0100ae018802a87eb085c1b783f495ff22a43784773814a081c3b94afd885e066257dc3ad0c0f13dc3034af9927a24b411d82ba95ef1d1461c435b86b61eb257ac44f15e710bc213471d8e361c72577c5ff0c020eb2575c22f0a1e13c43324a8d926a0d6416348418da62102065c0cd01960b1a3bec93b0616194a0e9cb9b03a62e72353c6a70ef9020604083b09497048c08e45bd8b7a252a2abc5770aad0aee24983b709760aea4adc6df0d35158e2ee85630b71202659c88089283313c49b893518761d144a04809898220220dfc73f037d20262f286b48acf20243be419b833604720d0c239047a159c4d9419b8342066a11ac6d312b5077625e83ac82832e6c0ee8b9c827b08cc09e8141046922fe27e81c284f309e414185d48fb3) (q (ReplayFast.packedGroup 6 0x582132c47b04c91bd649d830b0841031614880c48c7f18fc49d461f8c3e24ea353c8a50d4d195e49d86570841198e331893a87370c4437a406581420192150c2a112cd0a6e1cd829a8c0f1d0430348e991d2329a549ca93127505fe2bf817f0bad2a9e01e80d6952b2a541d6497b87ae25ec1ef4a9d87d6013a104c3eb07bd0636104818c9537252c28449f393e624e2547c8151525257612f895c8f73135c5b487d1164e2d0459c84070fe9079619b87b8833707940f5819a84fb09f41db4a8d881e1dc2541c8450f0d296e12785f6947b0d741db4a0b93de0f5a3c8c8f30f2112be40d86eb12762b642574a03927201dc193832b115205240a343f187e225aa4fac25f064d23a665488e111d11bfe2b289b28073081401c8ab68a2f12f428b86fe93e7094419349e592720d54036832693b70fcc4c549d38b2a2aa21a9c56911ae0d4a437c86f1265271649d8913116b1d4c45a89e3138926e646b878082c7058c1cf8722936f2a0c1d546f580da1bd24b1c93507d6258a0cbc075032d26d65998cb28a17157c2854977840a1bca473c3bb07b1231e21e88d708451f462f28b128f8f16641ec47bd873a0e7c58d423f96722c9c2f2823e8f57081c21d8aa68f1710ec45442db8f1a0b6c3c547a38f461eac4a3445988b223dc21042d188122042137c93b0c0623d42a9426b8e6e321a126c24d04dd099624c8b02825f095c168412b82560994135812e8f730cfc37d47a59006160a396c93106ce00c439645c3926a0fcc00c801b0b851e661098aa68f2b15a454d406580fa01923bac8d70ea627d2232c53d13b5041610986d1028e04943604073926201cc1b0810501a905860b0846489972de43db8b950bb5126643584d716822c4c5bd84990996122a3b4c355014d1d964258d0887cf0f9c1ed472b970e27ca373c00d09b201bc3d346c59006231a354c93b0c2625da244c6090911177e49d88f30bbd1a76473893489df23d427786468d27081c4d3468b8fe21e92245c86b09ae2d04589849f0d6a2a745b884c509162b7433a403f87e600fa316c93309f618c22cdc9ef0ee50d5e1978afc8173146c1ab4049811e012405c876e81bf01ac06f435b87d2085c1ad457b82461b02024c049071622c2033c3ab144e019a254c37508a61da2237c32911b90d5e351868a8583200c3184263927623cc3ba41d98da6248a0c6c44906ad012602480b90edd05a627e8b7482ab1d1c5a241138cc22012024c0491261041e21e862281bb1f9c4ba40c587ca0bc439440c38026005c0aa40ad86b21444053409b85da0bcc0c64049926a02e420380490e76146c40187e30fe202b440d839d15d6026c1e584f714e21bac0b487630eca01143f38a0d0c460d7443b86a91479026e024873b015a0e7c1ce881b0172037428d88030fc6030c062809b022624ca04dc7f110061cec351857b09f623f439786650b061d8c3b2859b141a21dc42281d9013502b649a8167080e1c8a024c935080e0d64024890710360e7c28880a70e76146c40180ad0b321f9c08382c0815b241c49a839d073e1cec02485110dd602b437e84fd0cca1e54395837506e22bac401851b06b2029c035881b01ba273c57083f508de101c13181670fcd11be49989510d260eec1f284a915b60d7434e86a90c5a15a44db846f042210bc4e1469386b2029c3948323081e143c352835c8c5b0eec29182810d2618b2318c35d0bd105561cf89e4817302e44998913127605541cf839d022624c22dbc68f0ad216da2c3c56510fa1c12089c167022512a640d8a0b0c46223420989d311ca1c141be81db895211ba089c6ed0446272a05cc4070172059c3f3409b8b02160c3cc87950a7a0eb40898587013502e64da81551036244c49d838b0e7602e43e3893116be041a0c6c1db031902e6489893b02aa0e2c39d881b136a02e43dc893116be041a05cc0b90e76200c36242fd89ce18c2083c6a3020d0b6e37186e682ab055420388ba85ab205c5014155852224d205cc0b9122624ea05cc907073e02e42888935009224c205cc931120e0e7c1ce87d10f9626d4488890d053e037420380ad14b60eec4dc87e7112205542cc8169126a2a34394872b01721ef416a82f505b62bac17e893312a22b7c2078b07147a13f437e4a5b8fa2241c40d838b0f960a7c2038263058128f61ae86650d3a14f217ec6a309f614dc33287990f2a0bf408985b880b7016c1d84a2f87760f7a505c88d0c461c1444f856508b2256e287895b076d27264998a47142d188e446883d046a188a4e1c9950df60b3a29ac535050e25c20a3c6d1028e0ec245ac93b0c262a3a085c6d102162b6a06ec8b501ba1dba45ac0dd122624ea41ac1c710690b8e02182e2906b07244c647c182160ec23b7c93b0e7e28ba21acac708691cae056835906991c6629e869a8a43148451e44ff89fe2bea0b4c16916c1076e0ef81db076118fe1ca8a0a8c43349438c40b986b202e2289c63d0c7e272449940dd81ba24c21bec56510fa20ea17bc4fb0a1e1b7c47e879285631f0458341a98aca06a441a426391fa15ec27d86a313b2160c37185131572041e27d835d11fa24b4083414780e2296a06ec0dd1269041e446872b0bd10376131839f028e046c056829f0a36101c1ac80490dd6144403587a7162e0d3427e880b0e760b0435188fd16ea14dc1ae89d90bd2) (ReplayFast.packedGroup 6 0x21ac24f438996822c4a1c2c377126d0db61c4836d070a251a125c295049527b640d83951429186e34f861a937710245ba468d80ee0664571868c8bbf20542ef4299926a0a64389469192721a443f98aa892d701b43d3495391fe2a8c2ee8508924323cc39f88ca916b087411389448987205c26148718c2607ea407c4090ff91fd610381f88f6b2a7449a47af92721cec348478997262ea22b8c57115ad121e35584868a1b24d405586ed0a1a0944456475993f61b423aac36712720da43a387e28de710f454483268c3b0a443fe460b880e0a443fa451d85221ff21b2c36512d50e3e2b58a1f13c620ea0f8c88d12e22cfa047c50f16020eda012c08f004a07c449a8723080e24da172c91312c1056e2788537055a1e22047c08f05ca00941c781f103de14744988aa50166029465c89350e4630ec0ad8401126d056e59c849b10d6135c5a087d116fe1edc55a8b87126634240f489370d962ce424d800b10d6135c5a087d116fe1fac3fb87230812200c3528d511276349467c86bf15e216541fe840507760fbc593823f1636056c3b884b513e218742f28c97167223fc2278af91142321c305461d8cae109c49c843d0a1e2bac53886650c4618e4591888e8c17296c30541e98e7607a449c451d926a244c49880250a3a07c4391840905ca02cc052861d080224da30ec8030ea61a942ca881511e62c6c30e88f3102a200c3a989610d4a093c143835f076d187630e86e10b8a21ca30ec753100617dc285861d075919d619982570649191e49a86f307e6170c09c83b083d31d4c3ab88c0811f023c0528930811f023c49c873b05ca147435184fb10060d742878664811f07a404786d8855713ec35182aa83d300942f982e50a3a07a43a982c1014a24c2160c6a309f60b021dec4010779106e14f8694878313ec401832883d300942f9851d020207a436f8931014a200c0c78b670afa29b425e888e877b0a7c1eb41e9804a195c0d7893b0be6023c172851d03d20ef40528930877b1a8c27d880306ba24c4571857d07330edc46e84f30c8d0aae56e8803055628f2047c3bd127224dc01281f1011e23f41cc408f8e761a0401281f1011e0f5c45882d508122afc52343bd8c261a1401281f10a3a17cc46087d90eae24dc1cc88030fb90e66309893b05460f5c4588695081227b215fc9330d4613ec15f42e5804a07c4172872312690b9649b80251322102445885950d4a124a0c7c755031d07063518952820324ec22a8656804b00941ce839f0dda24c201cc6c70759009649d8913126a24dc012893b0ea6206c21e8a92804b200c28e893b0ea600940248939101e2e040f4893100ee065404a80390dd902ee191827105c9025e1768b6080a724e403b843b13e500e609889f2804b009449d839f073a1bb44984025922624d401280b3126100960298b8114a632e40128d2510360e3c28e81e90ea61ebc05d851d0f5e1d4c4798a53197200946928b8110360e3c0f4857f012e200c5c487e306d200e41ce86ed126102ee05d841b0ede22d449c89330072200c40740bb83de040405d80b70dd622d407681ba8203147440d81ef0d4a04041ce839f0dda24c2080c80312c223cc2ef88b5037613f43ac405392760e741cf86ed126100e63598b710fd22ce424d8b7d0fd6135c5a087d1099630ec3fb89370e8a313c3fd87531a9e1dbc45a8a931272321c5c3843d0cc2248425a89f118b631bc52787b5191621c462186750c0a08fc1f98977007100960f783bd07860f041df839507320e5c49d8913116a1b5c02981c1037624d428683ab00b224dc0128ad0807300e451c8100907f20fc4dd883a97032e04304893b073e0e743768930970324c405780ab0dd6206c2ef486d911a21b252dc6190d6619d23d1c7a3195128e617682f3156d1d663ac8a5b0a610e3e5c0838d071e28e21d3c3a3074e06525c0c93517020a4449b4b8b87d6101c1f04b899266184c50b47438e7e1d0c4ee4b83958a17625c0cb8107d624d25c0c1f107b12dd62cc83d68aaf23642ab4b6f84be0974446881510712dae14889368c4b0a443124b3b83a62cea5b0c25705990fc61b583f096bb0084011893705220c8c138840105d12d3614b8b44905b23fc479882c96972afc4994b4587d62d72534c93b102a29a221ac89d08692cee39c86671266000c0e883b094c713741a88a628f9f12e42eb461d89ee18743e74b1b8976178428444a9844e10142544b1791fe109a57dc4f30f361e4a572c0bd07ad0586057803102c11e9627d88fd0f492b7627d88030d46146c29b49c78ea6271a3d6c20f0f5921d63b8800311d117ce47f88f70cad0b0e49985f309e623f42be82c312320edc44686df10e917d649988fd0be91e2e03b878a958f0e7c2884ab9926a0fcc01d87329563211c6844aa98eee01e406b4a75926617bc47b8a408ce719cc53a4a2384521aac0e0499393260ec24dac8f30f0d203e1a88a228f6b33e4650880f136a1ed237fc6ff076d298e05f8a62938f23cc54989c70ef507f610381fc94ab29545728cae933b24ec4ce842489d723fc2e044e187320f5a241c4e109d6120a4eecb3b1275270e558825f058d2606120823d1595259e49a829113b900e64bb80388937126c5a580a909022c9c4c08b4c88cb119449c47418522270a056c28f015912663b18b6a88f711ec24c41618022))) (q (ReplayFast.packedGroup 6 0x11cc49c874b0d361f9449a872305221f140b78a2f060a126227cc2a5154511e623c829f126d11e623c8401126d11e658b83cb102a24ec40d83d708f20c4c4f7447995aa2c5c40a893b103613e4499845508f12c5e447881b16962dd458b4b4b880224da58bc855103623445a588151276206c22a842106260c545058401126d2b5649b8ad510b6216440a881b162e0a4449a4b17927624dc5cc83d702d62e9449c880313b12c0e58a88f895af11545cf470393e61d7a15ac2a7056a1c0a56ac401126d2b4632c859095532e143af415f87e6057a54ec56515a92a3e4998b870d6629be5c78b5a88eb11d458989bd13062bd2532c49f156d18ee59385e50c75298e2f28b0e847f1fa411f499390d6264c3f587b715510dee24f837a949f31c45274a1198e229ba3ffcc710ffd1fe650887f894b7284462e49f193e21fe2500c9f118b912d65d384b4938f2e9c58149a597262eaa24dc49b16f9265e24d8b7e8017126c00540a981522df24c9c0a916fd21ae054800a8b9b26942e64605934a18123dcc9a516f5133643584cc89af21ac26b447588ea13323aac3bb08120f7a3a0c741126911ee23d8a5a851f0a3c531473d932624da053c28f014d1bce547893a8d6b007c54e44838a2a120a2efc5df127517c646a86f2827304e449a45eb86b21d522edc8f3162d0fc610b83f082c30a4c0b044a1938e24ea244ca651261063e401818e818b031449a42d58e7a0b5223fc033187507de40a826e82a307dc55a847509ae02a40a88a01170a24cc244893702a224cc0fb8ab508ea135c0548a01170a02245d8847f162a176c3058ab689132c9c0448b69176217c211fc7eb132d054649b881503ee2ad423a84d701520a443dc8ad7091200945d8847f162a17ac0a8823f0a3205743de88d704dd08fe3498503156a11d411f448983ee2ad423a84a1041605740fa848912261dd2250c089094115161058ad089432ec426b80a9164e2da456b847f162a054411f822302ce15120fbc089172a1ad40fb8b2709422da235acab701121204593815d0d692e565ca8bb115ae2dfc23f8b150d262afa554cb1508fd265e554847e8d6b081c05281f48be311fc2ed8b148bd72dfc3db45ad92662e1c35987ec893f11d426b415196fe2dec0f0413f92662e1c3598788806724dc0a88033090202a409f8033090202a424f8033090202a400585eb0066120405485ad16be2adc56b8b7f0fee07845bd886b047d17ae5b88b7d0fd61fdc0548b7116fa265c265449f92662e1c5d686b30fee2ea45c98b7f16be2ada09fcab508ea2da456b8b7f0fee132c0f087b716e22dec55f8baf040e1a8c2fe8ab508ea0094148859d167208fc24f861d027e1ad420485f10bd615f44d84baf890202a455a847516d22b5c3fb8b7f09962dc4044893a957f24cc5c287390f11265e5af8ab68b8313ec47e828a8b5b05442fe89170db1155e12c872882a300cc24080a9176217e456b8a0116d211d43498ab4806724dc1488937006621ac26b80a9001605442ab89370c162c9a2abcab716fe1fac3fb87b70bb6132c5c28b71011217f43508595004a2c9c4cb8939164e05744e581b909ea1704407857d157e176444785690aae16b42614bad970e24cc00586b30fd92b5e0058b7f0fd5265e253815d0372272a2edcb7f1726176a0a8c86b09ae02a40058b27176217e450087eb16fe2adc10581508fa32c841d5403385262b5c5d68ad709ae02a40058293132e00345d88161005e00cc59c84bf1682146c3e88b7f0fd61fdc5cb87b6975b17e426b80a9001600343f58b7f02c22ada56bc475156a011c34b4a01970a24cc00587ed0fd61ce45b88b7c932f135c054800b001a2c9c5b48b7f0fd61fdc0f08161047e2dea321caeb12b51316262864288fb265c23e876c8dcf004c373479993ce099c284437f8af20dfa395c04d05391c4e03b843b1401190e321872a88fb24d412e8712824b1e6410981250762141c56b40c180ee280203fc049127101a6034807f061a03021a0c3410649116e22d847c8e9b008400c82070da201c43a648bd95b222f25d2c93b1113136446045a391120f7c2d1840912312b8612f8ae08b6300f401d85b0898723942614ba389f6200c3c349658d6626623aec0a512c915763ae893a8aaf0eb42ae8556974324ec301873f13d52e7e21d8ae9872a10a238dcae9189e1c6a1fcc0771151029e1ac80a684370dbc10d83f895bb2b7449c4b9982da1a5224ec9330d5615dc24e4b979006121a5cac0a910d6135a4ebc93100ee0d9c10389d697170a440b38b8a91871db44614b9180ee110a5c6c29f126d2e261cd86ea9703101c024816309b224e23d8c2190d1e07e205bc0b70f612d9e47f88f30cad2d861bb80bf06160d3259fc261049e142232cc659039a24ca580c81b070e20e257cc3c3037523e662789370ff21fec57b89f08acf1a9448888f90acd0f9e1fe83e68acf22942b346ef926611543774add86ce014a56bc03501c1014607d80508e6724d401d83f306b20a5c3994ad182ba07d255bcb390bca0e22554c4cb1629227644e84968ec3092413085b487ff0fec1ff894489071d842414a9d8032008455b4a93816632e2404c8090c092a36517856915991b0e37086c294a72a3447447a38f46329a3fcc7f9189e316a50fc577139126c647e89b1073127ee2038ae493e7) (q (ReplayFast.packedGroup 6 0xb922accad90ab11dde49d86031371121e25e84868e9f270c3bb429d84a20a72021c04315bd0dee1bd84d6807f0a4401f46a994ee33e234dc4fd0375198e49d881514f10cd620484070669061e50081870a5913be49d84ef0ef5192e354893a8aeb24ec479881511aa1cfc33144ef93c61d3a14ec309053912c62ea850e868f15f447a84b1068e28c20fbc93b11ae07da135ca5704d62952120c241068f180c27741c18bfa192c2ba81c0863f0d1c18f869a8bd328fc2f4442d885a11345744b9591fa15f4350839889df15f435584ee97272ccc53943e387fa0f8c1ef4425885a113c2124b41885a2d0252ac73114a92cce599886a971f1b844e441af835e2e1232ec0250b39196632c865c971724cc30986d8971310243ef4b81964e17940eb4b7994c223c21a8c4dd06a20d3219ec123023902ee49b80bb0761077e3a988f70d89027e03a81df067a027a24ec49d126514b65b88b2703262de42368b710bca14b2594c9430e0d2c5e1c58b8a962724cc5c386b309f22cd212cc93507d60a4412c82ed059d2be602f83b0851324cc355857d0ba612ec1444ad589e214e2527c29f062a0c4c505449d8c2a1272381cae7149e2dec5b481410e0d13e659c8702896b2d6c27c84b48e072c9c2f28702957f05ac2704a6f902a29ba374c30f062227ba354c8150d510ffe67f8abe87bb1ba41ff83dc82af055c2f28b28957b1b2c5104157970a2e3c499870702ae14b226bc4d7156d2a0e4cb87b694b30efc57c445b86ea116a44dc2f311351eb616584a48a2b13dc246443188621eb2246c515091927e64018abc85ef200c39d82f692f312dc52c89f8891f123c1db416182c2140c4bf47a590862a0a3a8c7510f491c4613a818e869f0dc41a745778aee28fa2d7c24704fe16ba0f2cca703ca32a2134c96d04d1133e3718ba2867f059c3884339914e1292199c3330672251219bcca719520cdc19f820287531c7c2674007875214fc003437b88ea25e41bd4a8785961292418ccfd150d133e65684ce8cb7196c4184abf8cb63442510ca2110612a1e5108d1090d73284659480d993e20323f6cc9f19651fa63f487ec8fd721ac3f5400b80161faa51dc7e90fd521266a788488fc3353c3f042cb9a9e0b2a493cd51109122c66a887e0914f3544165483f922624ea361c6c307591f963f2893885c308bc17047d5908a2afa21ac3eb08691ee63ea89388b9b182c2e644838c1a120a33dc599114d189656a89368c17064c3dc45c990ca219c34d44cd80d61bc21bdc37b16250bf6330880685c3090417e412f85da04ba0b1caa50989058649a89370c1605840b3893702c623f42fe8935008a012449c83670ad21a3c14884070eea24ec39188ed0c4a2e0440d8b170dd6133403685c910f60b842be867b124e2a1a2e4c83f1079058e3ba893b080e012449c893512662c5c14883d682c324dc49a8803009224e414884070eea24ec45885c902c60e74380816109fa0c440314299926a097414c48dd877620ea222c28114750fa61f4844506d70dac3d645ad801616b2277c8dd09dd2dfe4f2876c90bb30ec49f441190ba2662068c0d10821224e4728235111a224a464cc8711912df65ce865917352dee011802101c52da600c801b01c508de5b282951269022e045823689ff12f427f4b4b8a1e1b4c3484965956a156a326c9f30ebe25922e4c1670c9a1a3c2b48937080e1f9c2e4464d926a182c49b44cd926617f4279864d09992d06227842896532ca45174b2d8e36322a23ccb4108f11826304893a953f2e1c54f8932964723943668a0c962f01145c447758c12244c3ba49f7951e1ce45ad45c98b9227da547cb0f151d2bce6438ae693eb2c44508483f907e10f44fa443792720d9c036843695ab2d3c527485b9886216a54fcb0f153d240e5878b288f3f1e7c4814abf90861712537c2a51659296e5bc8a6e90b7296c42d47258e8a2bca388c3950e4918be3178d250e2110de49c825d086e0c9a551c0251761276e4ed893491971cfc46545ff92662e1c35985fe949f2b9c4c48a4e949b1acc5264a9f971e28be359870694032dc429648c39636256a3eac0770fa90566009800f02b2230a4f0cabf16e2132a4decc4314011c5e6228716936b0e6c4f7442f889a10bc5744097812e24d24c1c8030a3624be3518abc8793100c1e4408192660204437489d926a1d1449b40e381c624da16fc0f705bd21ce2f28af50ebd065e0e4819690bb17943af485b949e313c62b485990de13f44da42e58a360b920b0c1610755155e49a82ed0aad215620483de9083057410281fe8c831a942ca82ba8b9f086434781f4870f08a435281f284130e1c200829104110f861c583e081bf24c410380de8a2715a447188971599133632085cf0a2504ae44e8934806b0ec401b803502550a9e220892e850b0a1415385128327133458989bd130627ca0c8c1910326035a40cc43d11ae109240bc8ff08aa21ca3f2c87d111a143c27383048ba3113c22989948b430edc44688408a5b2ca438389c709f31acc5544499865600a44f44479962625e423a4305927223943bb42618b422c8a0b7c817103211e44b68ad5102a216c42e885910aa278440d816f10b621640c7416f911e05bc1518261049e23442e885d7153e14b42f089330bba040423989390e9613e20b7cb4b100624dc27d89330202) (ReplayFast.packedGroup 6 0x1cec49b829102561a542db82810b62079c2cfcb4b129510c649d820f072224e44998739170a058459c8b2709022adc4cb8789190a24d423f8cb90ae2227449b8291189e1fec2188b5b0e6e30ec4348ae705fa167c67c8827192e24522cfc57d0d4217f41f5838b05a2168c4d84431964e120455b85e5167227cc53543f786de0fdc2184521943221521c8c9351276083c49985fd127205842908391007e24da1c8c9330d4215f447e893705222bc4407881b05f6167c2fa42cf8e762baa14cc5e10ba903f65c38933175e28ba020c0fd0081083e61d89350066058449d820f073a0e7c167829912660e4455a8a65167229243db86ed0a8a17945938af5170e2ebc4fb89f117622a7c4de839507161b2c6848cf9197224dc3a28c971182313c49f4299926a24dc3a2893b041e0e540b0857d059e0e2c3658d09073a0e7c3768cf9103630ec0198bb119722ce42f28571189e1fec4bf8545164e120455b899707222ad457a8a11162a21a447e8a6d1596325c14c88c0872326d45bc42cf859e24ec107839d073e1bb42a28395071633e461d8bb102c22ce459384810bca0e244cb87b7126a32140198b1512721b2c6848cb90e6e074c64b87a8859f24d449b87451276083c1ca893910360e2c47281d902c215c42f28c85073a0e7c3768cf9187600cc5d88cb9167225fc2a28b2709022adc4cb8737189e1fec3498ab515962bd45088b1515d20bf441388fb16120a6649f8aa504c9083e49a893b072223144998657126e083c55a87450522325c5dc8d0902c2179461d8033176232e459c8af1164e120455b89970f6e2c544f886cb059e0fac14c8a7702d62502167ccf915ea2a7c4de88c1189e24fa107c29106ce02941cd8225134e22bc47887b1041e17442cc89ef04a20b3c166803d1109010601b82f300812eb611487b0918b0e444bf8657037228d40b6816b174910ae5d88acb11890e465e08161126a24dc49c8c8518762ec465c8af1175a05845e0893b126e24d45788b2709022adc0e88c3b00662ec459c89970f6e2c544f889330e8a0a4449c8737190a32e43e28811085634241fe8405189e073c4348c9715ce044c48a8a730e1a1c1c365893f07212eb60e98cf90e6e00cc5d88b3915e22c9c2408ab7132e1edc58a89f110b60bf452f87450d96325c48a8a731442247425288a7146220c452b8c9b1612313c49f4a25975a156a0e9c161164e120455b85e5167227cc54f41d1970e2ef449941cf839e07440e98a25131912c63558a4509612f060b089390ae22a9a5dfc6cb14612ef65d68bae977712ec2e94b9d95ea22c2460c9f50d4e2e72374c93b040e1ba446045bf95b216fa5dcc93b072a04025dbc4bd0a11209e68486cb07251a1634284e28aef200c49982ab090e15da412c827104a33e468c8392976b24644d84b9f97622e7a2acc55907592ece429818e95cb10045724a1791ee0f022bbc933142e15dc1e04b9f8e0e138c5d74391961220a464d891d14ae129458f8390954f13d435588030e7623f449e875111b22c6a4b2cb1b076d1ea64f88b9e8f43201c4fa8aa68bf7200c15d84f10cca160c3d082ad0f5217ec29c85d90af225b2462c69312c90566105815d118a05640fa838d0dd911be3018229044a1d442e084fb100625b41ae846e8dd31ba40fa4baf94ca2ce459385e515ea29aa5d6c69315692eae53987ad94be1eb25c4cc9b0fdb1fb45c44ba98e6e23ea5d3cab5164e2bd42f2875e8eef24ec46b86628c6b24ec47b877688df23dc31a846e9713134c5c44b938ffe297c5848b930f591d6e49d860d0eb61e023e7c22f12961f3a5cfc11310b62a9a2b8c87d0ae12e763ff839297370e845b34b99871629da19cc65b067111ce1ca84730802293a102c20502ba1fba5cac9ef03e92e2626387ad946628843d64b7b9a12082467c441190021042543c6611936245452f8a5709a623be41888ee8fc3196c3d6ca310fc21eb2477c6cb150d00264778008950f196c5434b69963e20cc42484a505962cb63658a30950f21245188a8696231b2c68d4b0f8bca22c2574cae710d230ea554cac511ce09844478622954f24541c94a7994e6298e5198a308017126c0054a4988f2265a458c903145e2aa44e3480196f62da40a046a7922a2ccc39b88b0860b20043534303860a24e213ec2a504f90bfe4038805127e0bfc1818a490e0d2986330885b0bca2a7a52ac717165926a639b860a8e131c244d4849285d7265417548b1990e2c221c9ca730e1a20a448e839309490ce651888b106711c8668d87208fff325c3ff445b920612d21c9ca33072328c4453415796e2055c296400787220e4c0034241845e090217bc23b04860bda205c40b044e116a23cca65093e11e2310cd1f0c411c8668f87208fc334743f048b19a3a22c2518cd1d0c41249e67f8d0a923b349449348499a4a21223d9cd250f65203648e880c8fff1ffc40646618cc22032402c91d1009201e3ff88048c171ffc40341e18c160782508cb0f03c11c6e38d8a1094031c6c64649e3962232321bdcaa71261055e1bd8156906b17f45ca425984b220d20c3c37b030d263612c898c838323f40e049c388022e22275c8f309d50dee1bd8a62937305ac4f78a610dcd02de18880b6807f0e5401f43058d9a0c1245fc33306490ca6002886f11e613f419445058a0a22fa3bdc2a3052e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ad452f80fd127e26a2132cc3b02c21794642893917622ce410c89a7154a2ad4132855b14aa2c74398886b14e628cc51887b3094a2abc317445791b604d41d68ad9091a13942824347926a0a440138161081e183c384825f0812215439483db073a0e7c20f832313de1bb44a8423b8d5615c44b241d582ba1ef457841c1927200e4013858d0ad2165c0e083bb098625d456c84e5152d07062cc8935126e0a443e3839d073e2aaa01cc027102a24d449b8209007223cc51440399762058406e893702b22c9c2408ab71672009c49c88db102a00e41378a83162a07445c38935041234241f5874502a2313c3fd82910bca321465c8c3b0aae21a459d82d315ce1c1c49f89a91612070458e8aa5039f2c9c5d88b391449070664289390e6221ac5398165155a2da201cc16101ba24dc0ac8b2709022adc49a82091a120fac01388150ad21d140a88c4f0ff60a442f289390e8e236c6428bb119722ce41c5881105a21afc3e3870903aa114c11d83470d92168461d81cf170e2a0c0e88891112e2a9464b8707162a044c31281c1127e29cc58481651936295c01c84d10e3e2c744cc8693156a18642a5895a88a705ac0b0893505220b441c58027057608a41ff86ed040e07e20eac02712721d1c57541cf880a0ff40ea81ce889f24fc226c9a916121eb439b87be87ff0fac1488253041e0b5c39442f585ea13521c1c8fb17550cd65068b2304be25b41d689a112ce25ca163cad90aa50a2645e83ac8503139c3bc420f809a094c12541c19272090c11d86c9113a321447d8b0910b903760138939126a058449b89331742236c499860309ea15a406e86ab038215a449986ab11b620542be8b1b0a0222aa0e0c29104120cd440840dd852224cc106859711b21f3436681c10412100406e41c1926623d421a867b051103762cc859701b903fe1dd82c680f7134401cc3ff124e20cc31087b3094a2c443174027841e1a9428d807b127624d40138bb9072a24cc2fe893701fe191427d86570be615dc22b40279276083c49a807b126e103401283670b2a1a3c2b481c11006079c013881b07160a0401c831108c20e4c27e88ff10861c0440c88390b8e02c412f896713cd00e6204893b073a0e2c40d880302c2083c2ca86a5163624d42b4868f081a146c37589ef078a1a5c3f38a3f097e12443ea8701050e20ec27b8039076d0a0649d8027071633e440d81610bca070455a8a651672292449a820f00f624dc20681e7164e2bd4508851b0d4a165458d8803192e1d14012847f19721c241a28771151e0a040b0820f0b2a1c2440185670d4a2c6c49a8569081a146c1e28697147e12fc284853b0e020a1c4a485e309ee22341db83ad0dbe0d7c36387850a261c541c186f885031bac230839309fa30ec4ea851713e2313c51f88690f1e20143c188c9104d009e49d820f00f610340e08803004a2d9c1c98161041e24d449b807b052207045b38281100616543528b1b0522146c1e28697004e12fc5628701050e1c2427b888d076e223c5764281850233e4226816b174911360b0820f1672070455a8935127601ec49b897f03ce2c9c57a85e514ca29245088b6701722a3c5c38657089e114c64b874508fe1afc1f783e51142313c47c86cb0bca2c9c6848cb9167230ec43488c1127e2a9423d43938796118427e8517147e2dca0f3c025041600ec578861d03ce00ec148869705ba276a0f3c4db0dd5070603d897f126a24dc02383908173159c2ca86a516361a3c2fe81c10b8213ec41a83450172192432786df114624343cf894681ff24ec14680a506ce0e5414884010b2a125c34a8a0b16ca195c1f783e50d1e15a40f3806d0b62114422680ff01c10e4649d839b0dd6166c00b8aba868b16542fe86a10ae21742023c0470d2d0a0649d838b14ee194c18789ee83232c9c439407b927224ec1c8820f126a16543478569126e0a44012873b00f6102430e8345072a11540958695084e124414085b103ce143c2cf84e703210d160b0893b126e24d403d84090c3a2c9c1488b4519f224e43a2820f08fe168c61d8c4f0ff6120455b8b39132e1edc49c87370bca321465c8c970226209c48a8ae710d227cc5474303954a11ea170c5950d4a2c6c206888d12962c8c27f850880f724e439d820f126e009449a82910ad21a3c2ca893b072201ec1ca8455007e04ac34a842709220a042d881e70a1e167c273819080f7083c352816100f6206c3ef893b127215a41d0820f081a1cec2ca82e1127224ec03d816110361f7c2b483a1041e1cec34785950722245c575843085c3146c40182990576143c2738287060613fa0c8cb25032101ee49c873b02c2083c2ca86a505322bac0b0820f0b2a124c49c88e51876143c39b8c97190a24d449b874508fe0a4462787fb022624ec39d82e116722bc45938481156e265c3db86cb1a1200942b4868f0bca0e4465c8431111a2c1c36f86d305ea0d1421a87af0e5227cc1ec8369151e079c03d88690b622b9c48a8393104a33e440b83b5084d0b8614885690d1e05842ca893911ca17f435082e1148a174434a81e7072a167e01285690d1e165449c88e515e204ac2db82810b62167a2e8c57d1769168e2b4868f0b2a239435082e10ae210c41d086d3151910c61db894b0f310e4610783910d1e24e447289330ad20b842ca893b126a10c41ca80250c8a) (q (ReplayFast.packedGroup 6 0x2054250890f121207044798a290ea605646848039126e24d40a887f90d9615a4148874506ce32e409c82d303a205fc67c825d08fa074c0b681610b32325c59c8b27090217941c48a83162a2ad407e8027187626f449a81510ff20a443a28367197209743b687b512ce02ac627893f13ea1ffc3538a7302ca2da40e785e116362eb44f341d392ce02ac1ed86830b9e0e1c2f385fb105e23643708a1a83a330ec07e8c4f127d073e61d8ab501fa313c49f8c97170e24cc2f28b271672294c52b8c9b13c62c74552855a82b307046848039000e24dc5d8816116722c9c24085e507122a0c58a8ab501fa24d401381510ff2205436585690e8a32e447984a1145224244878c3b137a05641f58cf902fe313c49f415997622ce459384810bca0e245418b15187626f447987531a122ad440a86cb03a22e1c49982910e8a32e41ef87c70a42270c2fd8acb0d3e073c3a2836704ba0fa42028c970bca2c9c65c8b391876259c4de8159189e1e8c17f893f13ea1a9c539816516d2295c64d89e3163a2a942ad41cf99f205fc627893e838324dc0b089350522100455f81d3072e1bb41048027102a15a446b875311e6200c0e083bb086a05f41e980b103420e1c423884f177609f20e0c039000e24d449b8bb102c22ce459384810bca0e245418b15156a03f4013881509421ddc64b8209121e30ec4de890919f205443fc874506ce32e40e089f50ffe1a9c52f8a7311de073c00c801b1411073e0b080271762001c2c688d70ad224dc0e988f3126a30ec148899b0b32100455f83970dda1d4c0e088030436058449a82911336166464b8803004e23cc3a9820912661d1465c86e10b060a9427e81cf14b2321c1148b091636326c0fd421b95b225b425e821b04521fd210dc535050e1424580831f129507ee5298a5683832ad407e81c083a7100449a8209004e205446b829102c2125c0958b7502fa02c40d088471096213c35d8753100617842e241c1989e24fa0bfcc9713ea1a9c3ff8baa82fb205442880b082b322442f185b4800f001c49a8039176224dc14881d50a3a05644d18d090a8a24d4013815103ee058459c80a5156a29945418b1507e6205447c8c4f0d9633e43a288d7190e00ec1b38cb90bca30ec162886904be2b9c307892317262b2c49f8a9f154a1302003c935004e24dc0ea81f7126605741f98291102a1d1c46d803b041600e41b386bf0a3a05642a28409080a029428f80090ede24244ed89ff0a1a0bbc12f8321012a07ec100821b02fa08a440988030f2a284c0f884671122001c293877e81bb24fc13240398ad224d449b8745004e054462787fb12721d1c46d8bb1197205843658815007233e42808c3b02fe09bc0e080dd07e6148c43c887703a634243b28ab110a218a400486bb0c362424293894b0ece0a0206ec1c1004e24e446d881502fe09bc01c8c3b19f21b2c49a89370e8a054462787fb01ba1d1c5d88cb9058e0704013893911b6205401c85690a0224d449b829102c21d1c01d815d101e28d411482bb09ce1e6c3a742c783a6342457581ce83a7058459c8b2709022adc5418b1510d209940e9893e84cb3214573844d1271073e013881511b615a428081611296163449a82910802125c4cd8abf072e0efc1e189ef0dda0f2c0e7881511b615a42b9860f10fa164436681cd0ab2288c5db41cf876e2c6c1148a590f6213f440184570dc215ba0e0c17f0072009c40a85691272236c49a8597039e0fcc1dd85230382130c3b282c6839f165c2cc8039004e16342b48935126e0a4449c87c7133634240e085ab039e120c4ba41cf804e24d4148867b001227042cb88150ad21d1c46d85450b5616a405580af09862b3441e8623095e097c25d89090e5225c417a41c1804e24e446d881502fe09bc01c8c3b19f21b2c49a89370e8a054462787fb01ba05846428bb119722ce45938481156e2a0c0e88b1510d22b9c22786b30e0d05fe49c80391876009c40a88db0ad2140467c86cb02c2163449a89370e8a054462787fb01ba17943a38c85176232e459c81c103aa2c9c2408ab702fe0eec291858710f221dc0e7822f0482139c24186670d922e1c54181d112ea1c1c58a84bd0c4a24fc55282fd1612297c47d842b14e62c74510873114ae20c451887b3094a18bc68d892b156200244a4852709d9073e261802711b614042c6894b0c4616d4256897515b2139454b417f82c224d4013893703aa2c9c2408ab7038224e401c8c3b102a236c2b4850119f21b2c3a28151189e1fec14880dd0bca32145d88cb9167224046848347159605fc11782410cce1b245c38a8303a21c1c58a8625127e0bf45848a5f11f620a45398a3314621ecc252862f1a3624ac52b8731039e2c720bfc027102a24e446d85690072140406e893703820d1c565893505222404684816103aa2c9c2408ab7187633e4365858d0e8a054462787fb0e8e32145d88cb91672252c11d8a83162a21a457383b709762c6c11486b10d3e28d40b6816b04ca111409a8891112e11fc0bf88550dd60f2c1d686cd164621e4232447f82c22c6c1148027102a236c2b485010476163423f800108ad11fe0b08b1b0d3e1ac411485690b1a0eac37683cb0f62111409a8891112e0eb429e86ac839f2a940e74265989e30ec5d88161164e120455b8b3915062c544348b871272086413289a71052) (ReplayFast.packedGroup 6 0x56c46f88e312162a9423d40b18faa10242b48b67118e0f7c21a80b110a609f20dec81706be1b8454a8640836b16543528b1b0ad21a3c39d8aeb036224f45cd83b68363090c4e9870905c2206c3aa41a180d227ba0becab510f62b2c181415b941a097c3dc4089811201b20a8c5950d4a230a08fc93b011201b6003806d154103f6212893a80db325c036893b000e05b40b5851102c224cc49b84731a122ec459c80b30a8a2c9c24085e507122a0c58a8993126a30ec3a280a7023e27c455a8cf901fa1b2c4de81511266001c059893700da24ec0b6816b0a2224d414f8359069a0dc425488af02fa06f4375896b0c3e06d42c241519272321439b8ae70cc224542638829123a12944538a311466134c64d8b09189e24fa09ac6cb067101b6499869300da24d208fc16b02da0d6414f80b3071612a41fb88110a2222bc1fe834d0a8218aa036c007154220543a988f3126624dc08f800701660d641af816b02da16644578803053e151403683eb03a624b40fb838b0a22073c1a6406d902a1d4c4798933126e047c00380b306b20d7c0b5816d0b32235c2a2856910060a7c2c68135102a1d4c4798161126624dc08f800701660d641af816b02da166446b88af10060a7c2c684dd06a20dc41ba806d125a252c0d0817d037a1bac23084fd0ade16042c1876b0512284c25e87a5109a175a036c007126e02cc0b5829f02da0d441ba837109ba20543a988f302c224cc08f835906be166446b88af10061634643815102fa06f43758415079601b4230832b13ca13f412f85810b061e1c3078a0d075a211442687cf0d6d05460b08b391266001c0598545164e12042f28389126e0d6464b8c3b1762264c5418b15156a03f43fc8af514c226f43a28ae702d60a7c0b6835106ea33e440a875311e6047c2cc8d0911ae1b2c2c6875b0de61f5c0ad800702c22ce449980b30a8a2c9c24085e5071224dc64b8bb113262a0c58a8ab501fa1fe457a8a61137a1d14573816b053e05b41a8837519f2047c68488af0d9607943f68c9b03a205420adc1d11612056c64d82f105e61fb419b8a5303f208a458d4135927224b44a581a10a220d340d883bb039e1bac1e581fb000e02cc0b084bd0a1208a43d889e7026a0924446833483f70eb42c184fd00d61e9a0d8c1fb1356130c0d8821a83ef205446b8803053e23cc3a9858d0c521d6c3eb82d504d20a2449e89731386259c1d283de83a70fac0b5816d06b20a7c059893907d209744b184dd06a2031417782d906ea25141ef843f16fd073e0b0894b000e0d6414f80b307be148416c82bb059208a401e87b113cd06f61ef8b4107fa080c219894482fb0f4c5a086fa82b71ca4164825f007a25cc361411f82b6001c3e28569102a235c401829f11e61d4c0b0858d0b32047c49c8501125a252c0d0890102fa02c442386ba82b7001c479881511ae200c14f875301661a544cd83870de602c43ed8909121e213c0ad81f08343200c00386290eb61f5c16a8269112622341dd8334823f02cc0b68599053e100455f88f310061d4c08f84dd053a1bcc4f787db121225ac27e85810f0e14e4430886707020ab425986ba833f13743b441658b2e164c4ba4151961222720a7c3e507f60f7a08fc40b053e02cc1858901115e10b4445896e804f053c4a24007804e1dd4003409192960aec35d82290c71016e29f848e8073150c2a8400792fe009c4798753000e24d401c8151126e0a440b0881500b60294023839b11e2269c375859902d627bc10c84d904a20a3413a8a15141e21f44018787054a14bc218405b804e059446b815111e6001c2c68753126a00e42b489370522200c0e783bb086a068402d8165004e001c40a8039126e05440e783bb06a624d446b80b1100623cc0b0858d0ea615a41e580ab08c213f42c186650f0e1e944b688d9075a213c426853903ee12f42eb82ad0b79016e122805b13de11bc51a405b93de016c0078aaa80b700e449a8007126e05440b281cf07de0f944f78a35044e087411482910d2a009c40a83bb06a6235c2b4843504be05842c683670dd60eac56281d3082e10744e7826f12d207dc2cb81fb00ee0c9419986d1033e024408f805b037909be10381f4848b097c000839d009a09d40c7827d11b20eb42f0821b8ec209a20fdc51512e907de0048803102a235c479858d0ea62c6c2fd82bb14de1a6448484f10dc2179c12285be839f009c49a829106ce073c01388150ea623cc49a829112020d7c40188d70b1a0d9c1e580ab00da118427e85830cca25b41d688d90a720d1c1568543076e036c10c8134839f073c1ce8251009a221c1ef82d70e51073e4f781ce83a724d401388d7102a0d9c0e780b110f221dc2b4843504be0f941f783bb0522282c5628b41001219444a282cd08ba00f42aa85e6839f24d414883db07b21bac018869703830b74164416582a200e449a893705220e2c53b816d02d613644088165086e24d449b8209004e1d4c479881506be05441f5829107161f1c53b881115d6114a0b2c38b004e24d44f783fe82a307dc0a8415990d224fc0bf415192661a4c0e08d09126a009c0a88bb102c22ce40038b27090217941c48a83162a2ad407e87f90d9624dc3a28cb9187626f40ac83eb19f207440bf41599762058459c8007164e12042f2838915062c5455a80fd004e1ddc3068c3b137a))) (q (ReplayFast.packedGroup 6 0xab649882ad153224cc4be800f13050ab649880bf16360a7649880b305090a362cc8b1a85130d7c320428584521a942c24281971a24d41ac803b07e6203c1648709056109f60e68659126509be446894b076e15cc5684265852e22341db89c30aca2d345b287048087010c1d8400f801e24c2122c2290cfa16120f2cb210b3502fe2cc85951541003e49a800f014e24da007c313062a27bc007402b92060792007c00f083624da007c00f053e24da007c773126602fc4e5822b154215f40158229001e2a8411e8243073e16544a58b82801f003c563893311fa15f41858939062e2b142ca82fb12321b7c2878a1d076e1eec14286e48057144449b802b126909064998455049a1b520fdc0b30b0a22bc1a788b4836724cc3598b8716e2127c054813f03f5067628f851b03f103764a788e681a710042704095926e025406e80d3126903760038b71126a0fcc593848101520fac67c8c3b00661d14148816b0776025449d893904822a8465c8bb111aa081c40a86cb0b0e08d43f78abf156a3424565847501ba132c58a89f104ca313c49f8aa50a5903765d88b71164e1204054847509962c546278868812b24ec0b5800704822a8404a83cf146a067410381f5048a33e45d88b71080e2ce424d87ef156a29942658b15047e1acc49c8747081210041dd81b3170e234c38387f90d96342465c8c4f169e037449a424582460ebc0cd40dd98761d1406e41b3845224ec1e689eb0afa06cc30b811d149615ac2e984bd12e906761208bb1000e2dc42038b390936081c0b580950fde2ad453284cb162a08fc2048aa11276100451a8229079e1b2c40a8d09132232e44998b8511ee15f44698a29189e23e449a86a904dd02560038b71080e2ce424d84010d9624ec40a8d09132210240b58241154232e45d88017001e004c103827d1276100440a8991081224e40b5800704821d1c46a82070d26002412288f7133e27ac355857d1452263c484863715820f6451a851f10fa21dc43c8095034e016c0ce8537019619a44ae424584822ec40038b71080e2ce424d8693156a29942658b15047e05ac55084010d661b2c6848cb9001e004c5c388d30e0e1fe4122876d19f224d461d8745137a0994627893e84fb24cc5c288f70afa28a43f78a3512522ad41148cf914ca132c11f88d3189e2c5447c826f926a30ec3a288690ba6099425d8b29127d092612f8a12848b26440b583d8848315d449c40d3852205ac1ed40b5816a034a01cc4fb007214ca11dca8b15c9086e0038930843324d461d874500661fea101ca05075507fe23a8b390bca2e72028c0a500a107ee23a8a5a83ef00a404383b083cf2df41ab41e596e2179425a41d796e2127c0548a6509962ce459385e515ea116a0e9caa503ad074603880fb01b5073e11486a103f106f649c83550f7105ce03b821708920662013c17302ee009a0dcc8ff113d03f65738b0901f906de0b683d302d6222207ec7ff166603f20dacb0d036102e626380b8836327d457b871a834320144c4880683232ce40c8417d897609e429d416196362872056c85b127e24545848a731936295c05640b99052134c05c415b989e2c2a09ac39f0ded047e4888304815b1c3458f865b015903f652f8a73105202e651980ad923a02b2058c7b30c5e1292056ca31114e1292036cc4f0ff5018e5868a5515ee2c22003c0070ae201b2003c0b11276018c0038937053e01b40b08935014e011c0568ac702d60ef456283451541018e058893b00da001c49b829f02c225fc239806316a204d2031c16100da056c00380b3016224ec0b0811f0b9e15a44bf893708e612a403684fb0d5623f42be829f06aa0c2c07e834d100602e43a8837103e607d40dc81b704061bd403183fd103622544768a6d078a16bc577839882b72a9c49c4135868a203c49a411f80da058435585990ac22c6c35588fd10061d444b684870bd102c6058806d04821d4c47e881506be0edc0b0800701661d4c036897f0d562c6c2c685950b3211bc0f940b182c201b400389370ea602c43e289348163090414f816f0c6a240434a83bb0b320d4c11d4089963e04d2036c93500da0584044811f126e2084003820b016605740ff822916aa206c0f38ae1127223942ca8a0d16361cec3f24089926a02c449c8007126e0a7c0b0806d0b2a047c04482d1071629dc39d816d02d61444416817c811302c449c811f126e02240ad806c82fb1a9458d87090c85056e003829f02c205f4401815a82fb1a3c2ca823d0361056e30385950d4a2c6c4728569053e143c0ad874b062a0c4c49e858113de13c41db83a103b2215c554415b8e762bac49e83b711fe0e8421040b1926a0584003806d023e24dc14f80890efa02cc185896f101606d40b0806d000e0d5449b829f023e1a94499868f0b2a02c420789d30bba1c242b183bb0eaa125401e839d11da068436e40b1926e1d140038c9702c201b408f8933189e2ce459384810bca0e245418355053e2d8455a8af5151e30ec43485ad099223e46438ae7101a2e1c05985670b2a1a9458d830b12de202c044877d0d96103467c84731a121dc448a84c71052247425288a7146228cc2698c9b161224fc3ec881b02fa056c21e881911fe0e4c54283c5147e179459c8b270d4a16540be815b103223fc20681bd16722c9c55a8b1b0bca228c3ea80b11036) (q (ReplayFast.packedGroup 6 0x288c1ae4053809a014a11dc3ef06c908ce0b7858683b724cc15f82c081b3003c0ed8233126624ec30a80d88467146c28f8207154205ac007816d000e1f6c119893906aa01dc26e8029140610f406a4233801e1f6c3b7421592721e5c385420b8bee24ea100c2071729076e0ed800f11e624ea0fdc51f13ad076e3ed87d3001e13ba0e0c5e5164e120455b8b3913e622c208ccc970e6e2e22042c57d0382176408c88a3010907062f085dd143906f649c8c850e6e0ea2082c931020a05745504105926e24c449a83590b86001c399800f037a24ec489864b1266041421e80d4837b1d4c007893a832f065c32341b99276244c06ac0d51275007e00c801f0042051a0d4c207076a0ee41298b3d0755068e49a8291139d060e49c84d915b905e64c7893a82eb206c28c4009914a00220b8c0970da105260a487b882b3233449d41538a1e077a0a7c7531275046e1038a99044606743ee40d98ea225b206ac7530de503361ea8b6d0549030e203816701860f5c1ce8aaa819324c403b8207027207da05dc5990b2a07d2016cb71005900566278b4e8017004400a800b12761bac28c8934801724c4489814f19f205745d88011002a001c1058b710016321406a8ab30d661dcc4d781f5040232e455a8b3914ca128c24d84cb047e089c58a80c90016277c06680d502ba1dcc10580bb01b200042f78637097a200c29840cd91ee24e4008801512ae1bac28c893481932e1c46987070ff205641ce811b151634243658935187622b41f9803b0ffa26f442d836306de033455280c90e5205c40a98adb1592299c40481751332329c38b8a550c160e0a0acc017002a257c49a40d5801624e446a820b02ba000449988f701aa206c1ce85530bde21c405f89330afa12f449a87fd101e060c2e940d5802e00544af893480e70d8403987c101a9002e0d48913000e082c0ae800b165610ec571830f11720564214400b835225ec0ae83d9034632e40a78cf9001624da0acc1a50db1002e4898017002a257c61c83f1000e2dc4105815d1762277c008823b13f610146848b390d962054005849b100623cc4e185f903722ad453284cb162a27c40bc80d90176313c316800700ee2dc41058bb10d66110c1008a5d02b21c1c4698b870c6e18c20bcc0070cc610f40bc8ac28373057405286bd0d0a1b620d4c11b13fd068e489815d1565053e1c683ec821f271c38381e70c09041e4fa8d090d962e4a06ec51f0a3607d206cc51f0d1207d205fc2290d4628d205dc2290d4a28d205cc51f0a3611a2046c2070cba140a030c32b005201844f4408b90b62b9c4008b34810b1b8c33f40639266085450f4059822a068c02c8085011608ca016cb090822018a007c931000e081c059808d055a0a7449880b3126e0a7c162802d072a100449a8359007e037409580bf020e2cbc39d80b9126e24c449a81070e760d6414f80b3069a0dd41b88803058a00b41ca8b2f085e04ac1fa8401055a081c56b85251202053c37d81fb0a3602ec49880b3001e1bf42c484fd021e14e205dca0b0536097c15e86910f3626aa05cc93309f6116405c840f035221fc4ac825f007a12fc4e780d90175023649c830b08760d5457180770f1619cc0de808d0931041e49b802d08020e5452740dd805a0e5416340b989f6200c287878c8063161c4e187e6805b24c405c8a99017e0b1449b829f055a06e41898317062a27bc5758aa11006095406e82ad126e0a7c1628931000e02e454c80bf03720c5c18a831313de2a84401825515d60d0c05986eb082600b408383bb0fce24d434b80310381037656280dd0511041e446858703b61c1206ec0dd020e176a12ac81b158a1c24287893d14e2215c130888e837324c405c8a99017e0ab414e81b91036205439d842115d6200c47f8953127a12f42498bb3111d06e649880b9153202fc1628937053e0ab4059893506b20d34405873b15d60a040dc82ad058a223449b893106b202e454c80bf053a081c059850f0f2e124c2b985870aca270c2ee8265114a228c44b87e70b220e7429e89ef05f201ac1bd85b88373160427e86fd04aa1b4c49181b906bd095649b82c5055a0edc132858713860e744f787e6817324dc49880b9009225f205cc93311fa003c27d8737192e0b3440d8b85058a1b2c6848cf9126e313c156829d156a127c498800716e202a43f58207016629942be84cb11a618f4536894304fa2d6c57184c911f2321408980b9097a200c243894d04aa25641db40b99006127c0548a6509962e144698b5b0db224cc2be88fd0e6e325c39786e1139217bc5d88b47173e06443128999122a018c64d80b8859b2e1449982c50d96342467c8937053e313c156829d001e2ad424f8931000e2dc405487eb040e325c39b84fb11fa0b1c532857d0db2132c469863d059a05742cc81d70322132447c88030e5e1b7c370894304fa2cd45718b4f03423214312891505ae2ec44cc8063193602e439f85ef127a12f44ac40b98e6e02e216bc93309f6145c4e442cd926615f447e8aa1158a11dc5c782fa858f241c49b42c587160ab4162874309d6200c49e42c590060e2c498874306b610e449b829f053a02cc1628243047a24dc14f80490c820b4449a42c5954225f42c2816b02da16642888727056227740bd84bd07c60b14498854103f50b16499849d0cee2dda158c5dd0a11) (ReplayFast.packedGroup 6 0x13ec3a8896d090e29d202ac055022a0054499893506d2081c2be80a50cda07e404e839d00d9027649b8207014a07441488015126623dc4f7806b0b1203a407280e70b761bf41918417115101ee00a88b90db1018600a81551265016e454806080b324d41b38213032d015e5a4878c809b24d41f5813c802b24c400a839d073e1bb420f81e5082a1d4c4798803009a03244f783cb0dfa0dfc27e851716e50136103859d03ca0454100858500d61bf4113805914cd005649a8207002a1674142804d127201ec04e83cb00b623cc39f800f15d60b945b5859502a217743848b3f05a21d542a7805680b7016c1488936813b27bc091820080f724d40268939040e00542ce811d00db23cc14a80010e7e0a140078aeb126e016c28d82e50b2a05440c781650bba2cfc1d6405b8e7e2bac142820703ea166458d809d0e120b443aa89aa809b24d43a9880300b60044026405b840e0454571801500da004c0b5805a80db01b4006816d00b501b621d83ab09b21b9c0d6842880b703241004015926a081c007811516e232e435985e5023a342405280af01562ad424f80a9004a2ec42818b3914ca132c11f8b1500b610ec03b878b15c61ad464b80e30ea623cc401804d13de0eac11b82030182069c67c8c3b164e2e1c49b86cb102a01b40ff8af505220d7c00a85ff158a1c5c0d887df0d4e1ffc565887514e6131c5528a33144212145008c9b14ae24ac68d87210161016e0128bb1001e04545b880a5156a127c054850314ca132c58a823f167224d428f8cb90bca04746848939190a060402d8001052a28d42518c970b322c9c401873703fe2bd43fc8113126e313c312891514e61c340b2818f075a121c61d8b870bfe24fc0168b1d00f5060605282070a060602026c36700ee10ec00b804d03060a5444382510dc60cc43ce8790831f200c479873f15d60a540268a71031e13dc3cb86e304ea252c107825f14261e9442686ba82cb003c40188f30e7e2bac004857910460d7c4a586bb11461484168875500ae142c2af869f1172148c43c86ae80f7326c38f81bd00f5047649b805512722b5c188804d13de24d41ca84010e45032601289cb019224d208ac0071261015e46a81d916361bfa02ac937023a0a8c1ca88d102ca0e5409581d3135604741518401072a2dd458d8003023a0a8c1ca8901100624d411486ab0d4a24cc22a86d700aa015c39f890911661ac434f886111461c6202bc5e1023a0a8c200839516ea24d408a86ba80ab24c4103819d046e17ac026824d0e5609041d882bd00aa015c24441d3845e08f439f809c837f200c56a419b841a25b45cb418180b608da0b2c209126904f649a8439000e06a43a681270a99048e0f689ca823b24d419f873f126204742cc816f072a200c49b812b0246147c1428b1b0412161c4aa41238e7e003c08e8395126e04ac08a82d5100623cc2cc816f11aa258410488b903b2161c2858aeb12aa252c13486bb10c2063a08ec3950e46100449b411588020a441ca88bb10a2219443388630afe15cc2be85791266115408a840105222d1208aca130d9a25b436986cd0e7e200c08a800f10061cfc28787630fc622e40df41158f2613c427b88d901210276401895480b724dc0f582910d2a0a4405780ab0dd607ac5628815023a032402d8aab03aa2c9c3a28007176205941f58439024626141f0833d0336045404e81810279059668489390452124c58d86c916e22ad424f80a914ca132c58a823f03fe1fe40078c851972179467c88d50d9630ec0ec885b05fa313c52f893f10522c245d48a73146605945658b39156a1cc40e98b1c82cb295c4958d1b0e4202c208ec0c903d6016c55583cd052202bc05586eb0a3e24e43a382291382165c4dd88151732239c00488d5023a24e42c388d503b21d1c11481ee823b05941d6856b0b4a1b3408e8a130afe21dc43c85d3097626ac15a82a90fe2149c29f86b883df2bac40184f71479016e14880af01561bac0f5800f0a3e000402681ef11b220545cc88e7044a24e446a81d9000223642c389c10452097c50988370b4a200c49c88d500121d1c0fb887910ee24e434586af03e2016c15a86b8844b23cc38841ef815e02ac37581eb03de102439141ef83de08a414c893907d60eec3a38aeb135507de48488b909be07c20f7c0af01561bac0f586be83ab0754064c93103da2dac1fa893906ce07bc21d800700ee081c0cc81150f162e2c11380c9126d07b649b82910e8e07b448982291732205434a804911aa07dc4998225100624844798681145223cc58d80310a1e0edc27885170f261b8459841f791aa23dc30988151195032649c81f70192095c1f288be846f07e451a816b0dd906fe25d81bf14fa13f427d84f7037624c41118225045222dc48789090976200c10382370a3e07ac05780ab0a7614d4375893705061afc28488d511b224d436683eb141908de146898e837f24c44898693040e200c0df80ab00d607e411485330a9212ac49a41bf837e09543498930837f200c46a81bf0a3e146c4988207120a07e406e84e3040208a425d8599000229ec13f82470a6609e42b6896d08120ae411b85b4837f091448981be848b24c4401835d045229f449b81bf121e2424001822f04a6091451a86d1015e05ac4f7826d0a721bac53f804d136e25c448f824884ab244c0df42539006)))) (q (q (ReplayFast.packedGroup 6 0x55205cc11516e2147c28d8bb1126202e423881c0816f325c089405f816e07da02ac115040e24d401d83f300be210400789350076200c39d805501d612dc06f8369126e04943f1405588e20a1449a82a91082089c10e815d126a00ec1fa8055072a04840c783dd12be0d8c4414055954a0c144208227126a1b3c238803b050a24dc1488af10c3a04d41ce811106d21f2444182dd00a9044649a800f1006023449b8291101e05d43ef815d07ce2ce455a873b040e179408a83f516e21f8c343817d0a1e1b9403c82cf02220edc26082f712060a0a154c93309f624dc148803f101e05d447e857d05ee1f7c155863c80bf24e421d8367045e0aa402f86dd126d0bf649b8c4f05a907be0078cb9126e313c16a82fd14be20a40f7430589ae19ac31d4303804a2ec20f7c00f197207bc5188a3314e6325c48a42ff926a0a4408a843b00b1090e55a80af0dd6009455189350522146449a8291022a2dc406181fe847b08f412142fb81360ba20d2c115040e2b8c09e81a5146a08dc0b5839d02a90ac6158800f197233e452f826d058229ca17cc7f313190bd61ca826c839b073457142e58d4e22720fbc59b002207da171c71d04d7280413542e1963e20cc59681ee85bf044c33088e910b60cbc38342d982ba2aaa16ac93518761c92092c29105420492166c7030cc1081655b8a6509022ad41028b26859704543598b7116b6234c55b8a6509022ad448b8b26821f2ad45c288d3021d0b1e4188abd177e07ba0d7c1af170d05ee0bd80f284df218442f89d88327086c5b8819283cf2e145b88ba703cd090e121856504dd07760c88b42811f2c6c0474063926623f43088063058e1d440ee42c78b2a1a941678a9a83cf2ad44cc81e717010a7649a83eb0aad022e12c857a805b271c49f8869192e022c016891500f629cc14e42c581f20b7a161c43b07f10b0639b8b36857f216c17e42bd992e0a3215cc9f513510ad603b825d1136290a149c323013628da017c293005d0ac639b82fc855b2c740de40b1990a02c2154c07706ce038214ec83100290a6e67c8a73098e09b66848cf90d9609b2056c6cb015909ae64d826a853327d4353428d900a203439b8af28513321c64b8660850f24cc5c38a4c850724cc5c385e50ebe1acc59a4193964e064c4f98b0e84a7081c1294281926e0bcc171406592721c4c26c8065075509fe2be88ea84fb0a1c4a54279966a17943af4275859e0aea0afcb2709022adc2f28b3913e6240c58941258dd6002c0af406f8cea24e2032c065014201bc21d805d024908860e2822084db20a41364269905209a2136ca6303dd09a653c81ee81fb2b9c07e8b9280b7016c1934043926e0a4402140158fc2005419c41838022005c0c1422f840e001c3c541ef845e07bc4244067944e019a133c0150f41015601d805484cb25e44984261800e1802039c073126106a600381a883c700543744051840e0142031c1e300c506860d08936836f00540db4187942e24ea0abc18702ad095600a8ba484a7001c2e54101872a0054080424d802a1d22124c00714cd091e0038a66848b0054211423f800e110a0dac1b5126d054e0038976826303ac55a402b96e200aa096c4cb047e2c0a04ec09d12621aac49b830912720c4c09681310002091c55085991636091408e84bd0562054a122c24506120c4c10689571271091e20388ba813b0c2449c8313013907fe59381fe82af2ce42608156845f08bc2524245862e1572109c30d06120904122830b0425091649c830b061a0c244e2824193de2a82003c007126108be1658015114d027604e893a844b027449d4213813a24ea0a9c1531275066e0cd893a841f205449d420d91ee24ea056c015015903f600a80fc811300540444203902a24ea0fbc01507210026004893a83df005448e41ed8ef624ea0f5c3291275077e0ef893a83cb216449d41db802a2aea0eac2e51275074e1c7893a83a32dbc49d41b18be224ea0d6c5eb1275067600a899c832f1e4449d418f802a18fa0c0ca89127505962d9893a82ab005455d414992c224ea09ec015094d048e503893a823f26cc49d411d8bde24ea079c015084d03c640e893a81d3185449d40e7902a24ea072c8cf1275032640f893a8183243c49d40bf921224ea058cb0900f5027600a857480cf0eac03384cc80f7325c39b8b0480c322a458c405589d2294451540538e5a172c1d54015802a018402989330c2623dc3a9805480a7014c0b38061002a24cc47b84fb0ea6200c03d88b9126202fc05c8a4080f7200c3a980531262003c05c87dd126e0a8c061406192622d7c029405d82920caa02ac51b03b5014e49880551272045403b843b0ea60054499820d0afa2054007820714ce017403680a515a602ec03d80531269017600a89330ea6083403680551272045449887ab0ad601dc21d8a67040e0054499857d102a24dc47b8a6d0ea608340528ad30176163c03089190bc2102428484b904ce0eb449a86e10a3a014c50a85b51056017203dc8150ea624cc47b86130a361c3c02e8913023e0b0c32f8655119e228c43085290f220db43f14061926615f432c826f09e617b2029c939002a24cc47b836700a6081c11b893705220fd4336822d1372026c07980f10b7501564988061001e0054499820d0e7e01b440a807b00aa200c3a8896d0fc501b649986ab1006) (q (ReplayFast.packedGroup 6 0x2c540068aa5098226045d885950e76200c01f808d009a2e1c1654015822a2dc40178ab5093e02a43f58c3b14ca132c3fb800d0e6e01544f882bf002a24da029c00d0e6e04545b8802f156a127c05487eb00aa30ec28f851b176224c42fc84e308d2075c4f880530876321415f8c4f002a24da029c00f001a00bc28d8931040e32e461d80550a3e138c08a8ab508d2075c49a808700b60194539873716e2127c05487eb176217e44f88c85057e1c3404580f30b0a05ec1fa8089115e093422a8a5d189e014a044c00f001a1cec01788030a3624c410380dd197230ec02a851f09c6045455a846903ae24d4043805b00ca29cc39b8b71093e02a43f58bb10bf227c464282bf0e1a022c07988ff125a166459c8aa51266079c27d86c5078229544a5807b096202241378d0880b730ec02a800f005e146c28f893109c6045455a846903ae26f45b8849f01521fac5d885f913e2081c06e816d16722a940068737192e32e411781e301be0694071839519f2079c3658d090e2e099a006c935022a24e421d800d0a3e146c0fd8931040e01dc1b381e3027a106402d400d927224d44988183001a24dc01789311272200c08a809309f6121c3a8857d11fa291c16b828b040e0732049c093126a1d14017893912620d9c61d8033190e325c55a8055001e045465c893305fe2c9c0d9885b00ce026c498893900ee10ec11c823d0491026e04d82071261026e57182c304b221d467c891514be29cc136400d80ee10ec1038247046e0034114802f100613ec4fc857d11fa069c31e88990cb222341e086df13da07a2006c933034a00340578200812724e404981011265024e01788030ea215f447e810105ad0136499892f090e0132017c02f16be24c2045c38b05e9019e4f889bd0579019649c8c8510b60b0201fc935022a00fc0eb405f816224e202ecc9705c900be0178930802b24d43a2873700a6003c65c8055187624fc584885b166629cc386807b0029014e0078cb900aa30ec6848c97015900be007811516e22ce424d8055187624d465c803307ea00bc5d88693040e029449982050cda161414280bb0996087c11680f501f203dc58a89f100a61cdc02e839d052a24dc0f18745190a216c05b805f126a0a54200818f04e60baa02fc2f7189e24fc5848b3314e61c34055827480bb00bc33680a50b0a24d4075820713de01ac2554053926a24e40c189b8805f003c08a8b711672126c02a8c3b126a32e40178939030601dc49b8c4f0e8a0a4449f821900ca2c9c2408ab7192e132c02e8303014603bc05080ed144e2c544de828d053229cc386805f00ce1a74067805280cf024c49c405f926a24e41b38115087624cc377808b04d90176017893900be24e449a818300ee035c1b3843b040e08bc09e809b073e106402e8066813704f447f80770876091c49a893705220fd40f48255174605ac37189cb045a03e407b809b05cd017e02f893281bf081c1c58110812724d449b8291022a10ec1fa826d027a1a541ca8401033a23fc22881db0eae2e8c04986e305f61b0206bc937008e24d2032c93505420192031c25904d900be017816f072a1cec35289350b2a24dc0958b1b0f8a161c28782cf0cca17240a8852b10be174a026c9330db2184447e8a47111e1b8450a8afb111900be49b802f187624d401980550522011c031805f0ee632140b5804d026a216c4f882b080c724cc17b8062805f029449a803b108203dc075893715e200bc06f86ea802b24d43e28cf910621b2c00a40b993520a22055c93505a209b2016c00f1972325c49c873700aa30ec642885b122a29cc38689350e8a04540568d0904121b2c67c802c80cb045449c818306ce0192046c935052200fc47e8175101e09fa02ac05502aa049461d808d13e204846848937080224d41488811007e0e540958695022a0f7c0db893904662dd405c81e910062dc449880ab02be0a1447e8160817301540aa8125187602344f881211a120cfc49a408d987624d4019893080ab023449b8931017202ac02a408d954a05f435585e5164e321c39d8c85100624d408a8b710c7624c403b8367040e08bc0468bb1060616540878b3913e6240c06b805f170a09e45be89d10de2001404740d7964e179431d808d17621654117893506ce045403b8ab501ae24dc245803d05222bf4086887f077604e2087cc87009224da046c11516e222c44f98b39011a2d7c087417d990e04545b8863b02be24dc0248bb1050d055649881150e6e24e421d8ca9194e0cec49a807706ce081c030803701af081c49b80ab01ad049608a812512661acc5c3893116e2023459c849b0f120b2a092c9310172049409a8055015624da09ac11516e2023459c849b0bca2c9c2408ab7099627cc0154125970a24dc49885e5017204545b880ab00aa2c9c24080a9024a2d7c59c8ab7099627cc0154125822a2dc459384810152081c3558935156a27e40eb847508d2012426588d312722d6c03b8367152200dc06b40ab814a02ac12141219262048467c86cb03dd048609080a5126e02ac1214121926a048458b8936824302e402a8b2709022adc59c8115071610e407988ff03d217945b88aa502be27cc1e08903024224dc1c58115087203cc49a8b710522011c14e8b5704f22e140d7857b0099048649a8ab5091624dc16982910539044608a80770b96) (ReplayFast.packedGroup 6 0x8c0048b1b008600640d186dd04be0eec015806500b6030c078888d10ee14fc01281be805700ac06a4043926224d41b389250762051c2b583d5087a03ac07f80aa807b24c449a893705220d9c006808700861654352851b007a00dc0228b1b009200140458139077621fc1db880302a213c402b4049926200540158207010e24cc0a3843d01a9011649a80251265010e0828043054603ca021c931008624e400a8087126624dc02c843d0269010e01580ce808324c40508b62805327f449840238292008a012c93106ce0092011c9310056081c28d8007004624e4225807701e6200c49a82a301ce0fac12e804f12c627340a58060804724c449c8355008224c4103893906aa112c03b825b004600a2020c9cd110224c41a4834b040e001c1aa835b089601dc0cc85cb09ba05b43378937080a0ff401480db022e0cca014c0070052036c4548af8804702cc498400d801a24d2010c1570e060b3449f8a5f05ca09a2006c00d01ca24ca006c21b01da021c5b88041156a127c054813f0d662e1c3f480430366132400680210056033a010cc8711f20bf4144400d80421cdc498893701da24e4010851b001a01dc20388e9100604cc0114021808600840208ab501da021c10d81b3192e2454022802b019d011664382fc804300845398cb9153224c2010c70d12622a6401040439262086c0158b27008624e4045810f126e016406f843d01ad00860218939009209b40798223126203b4020851b001a01dc201813b100624dc011810f01160d9c043810d009600841388045012e2b7c01e84bf0ce219e4340827d13cd012e043886f01ea13f41808093049e19e429840239262021c10d8023040e059c111867910de02d40b48184809324c428d802b1006039c49b8259009224e403b844b0491010e0248936801b010c111800c8087007400d8019000615fc09d80430dc6200c0458151054a018c436400d9262020403f8037003a006c00c851b01da021c015893700860a44203804905e61b8c14088031272022c0a8878701ce012c27e81bb038605dc0e5800d08c609ec13b812904a228b419683e5004d0036006845e8103007400d801901da021c02186e3078e200c045815102a901fe498821103120424110404b92620d9c1f782c8808324c4025893906ce0102025c049126d0116498802b020a1f741518ab8804b0564067808b12621a4c0ac80e3127201dc49b804500960c8c14880ef087a0c941038025049208fc0378145038a0ba420283fd15b61bec1b2404b92621a4c0318159039203b400a804b02b2033a025c939029e0544103868c808b24c434981590116045406780ef127210f40648257004901060568931126e1a4c03f8291080e050c022825f02b2022c07c80cf01de03b449c843d04a2020c02089310462006448d8081063204dc3e840418082085c4988159011603bc064843d019e24e40a88063126e0a44025821b01861a3445486d1100628e40018037019a22344c583bb01e10106498808b01de10f4067893902a2018c49b84070522012c10d83b10646200c0018041006e0a040c580cd111a262c1b9837902062372056c0ad040e24c2056c931126e03a40d180630d26012449c8077015a012c10d815902a203bc346843d0da2057c1924083926208c40e3858b015e020a012c931040e009400f8afe80ff097403f415f926e0a440118021028a2b7a074c9310d2603a409a4159926200ac34940b993ea02e203ac93900ea0d020aac69b0f0d053e006814e82a300342a34149801a089209ec00d150d01b6006806d127504d600681b881ab003406a4107801a041a04ac00d012904660068118825700340cd4125801a083a091c00d04190486006817e823f00341014009801a002208ec00d16d104460068186821f00340f6410d801a07aa080c00d09dd03e6006864a81ef00340ef40f5801a0792079c00d03a903c600681d281df003437940ed801a177a075c00d03a103a600681b081cf00340d640e5801a2712071c00d14d1037e006881512750376006819681af003413140cf801a1dba064c00d0301030e0068164818300344cf40bf801a29f205bc00d029102c60068178815f003409140ad801a1572055c00d023d028e00686288137003408e4093801a082a046c00d01e1022e006814e811300340744087801a169a032c00d02b1018e00680e680b700340724055801a0322029c00d150101360068780807f0034060402f801a02fa016c00d13be24ea015c00d107d00560068608801f0bbc45a400d989e24dc498800f001a24d414880490185003e08a8b71005e2ad424f80a90fd630ec53284cb0fee2ce40068737192e015400782290d561a944998b871762234c58a84a313e226f4593819103422bd44988285126e02bc0d2802c801f24c40078cb9192e30ec02a802b137a24fc00a8c85126a24dc3a2829914e6003439b811516e200bc55a849f01521fac53284cb0fee27c40d0870d00a601345cb84bf007d013649a802b002a32141b3800f022a01dc0068737192e2dc40178ab5093e02a43f58c3b14ca132c3fb89f100aa26f40d08cb9127e24dc3a2829914e61c3421d8933048e0404031403f811624d4148843b048a1a5c187831101be13644f780d304d900ae49b802f167204545b88ab5093e02a453284cb0bca00ac49881d700a6))) (q (q (ReplayFast.packedGroup 6 0x164988207000e0e9c02b83de800724c40018367019e24e2001c931000601dc06789388007000c00280090546006e498800d02a2313c49b8007040e30ec10c801919f2018c06786cb01de007449c8c87004610f401d8b910d1a1b4412b806f060e006a00ec931001a0544003820700c6033c49c81710d19006e00d800d12622c9c0038b710d262ad424f80a9192e313c49b86b3176202cc65c80c715922a942e6846d0a5a07845ad8b4f0041006e45a81f8803324c40068207000e0a745214003801a24c4004800716e21a4c55a849f0152325c6278937040e2ec400c801b003a00dc013801f007a24dc10480271006000c17989310546001c103815100c6033c07780251272030c078802b0d1900f60a8803d126201dc0678938807b08642e186dd131a2c9c1f283ef08ea018c06784cb06fa24e46438b1510ea1a3416a8113007a2454549829a807b24c4006820701c207e4113810a803f24c401b801b00320eec36e4005801a24c440189370546001c1038d0904120544051806301de24e421e80c901861a3400f88a90ad60c8c0028003004a009c41d802b87760052013c9310546097c4e7402582a2213c4d640059262003449b8009040e001c454801f0646071449c8b910046054440182a30da21cf412b806f064a0cec07b82db01ba13c44308931001a13f40a68271000a0c1c45a8027146a29641e4859901210056006893106ce04e43ac400d801a24cc36c8089011601b2006c935126224dc3a28047189e009421e800917622e140038b71001a0cbc3f480a5011624cc091805b1672126c3c48b15099223e400a8939190e112c67c803d00c603040268685008a00ac1028cb911a61c1c5a78107161a01244cc403d92620024052820703f224dc2008291011624cc09184cf05890056006804f0012016c5c2800716e22ec4197801509f2266200ac931126e002402d8291004a02941038933024607e40e7821f045a0054220844707d60e8c1f189950a420a9c2be80630ba60dcc01e40159262003449b80a50e6e00245d88007065e2e145b88047009e016c5938481156e234c3838c4f1672126c3c48b15169e06d4586805d192e1d143f484c911f20ae4012843d19f2131c00a816b0096002449b800d170a001c5b8832f00b62ec40278b2709022adc4698707189e2c343a289e31639012e64d84d3058e01ec65c828f055900f625f85ba804b24c401e8737192e24dc0048bb1170a001c5b8800d065e1fa42f2893300b62ce424d8789162a132447c805100ee01ac6428095126a30ec17e8113017a011c027874505820eac59384810712234c38386271936134c3868025126224dc023893300961004545820904e633e4174813d055e32e404e824a804b009465c809d014d0146498800d000e081c454404b880202641cb83de80830dac498403d9262081c003893900ee22a4006c931126a003400480a5040e07e4116893705220fac003803d06de0104498804b126a003400480a5008a06a2020c2930e5100f64988935001a24dc052820705220a742838264801b24c449a800d014a001c5b8820712662e1449b8c4f052200f402c8377014e2ce404e8009093609045d881cf0176084c0358205190a234c4f08b1505aa01445ae804080a324c462789370432325c39b811300122ec44998cf90116048c68480a30d96046401f802f0f96189c04287350e0d00f64988c4f126e086449a874519f230ec65c8009009e016c01e89311876313c0048bb1000e2dc4006804b126a24dc0278b27090202a402d8ab713c22c544348b8511a632e410c874519f2029410382f305de0c8c17681410e0e24fc15c89f514be018449882b3056e0142030c1f900c2125c545805d00fa29cc163805f06ce0c6c498822d043e33e4627893704321d1461d800716e22c9c24080a9156e278458a8869170a234c383893f0572297c4fa80fb040e125c545807d00ba29cc163805f013e0d943a0406193ea0ae4160829a807b00f40458933024624d449b829108020ba43718ba2807b342436580091762001c5b88b27090202a455b89e1162a21a459c8121007a24fa02dc931014a059c11581f280b300244c340579262081c00383b3075e0652027c00902ba2d62025c931126e011c49a4049800e2dc45c284f8808b24c4103816b03e9010e04d8100805724c449c829f033d0096684815b05c1004e4988013002e0902006c931001a002449a829712720294012816d02d60e141a84025954224c200ac931040e02c406a400d926232e45c2800716e200344698015004a24e449a8367040e01dc05286f10056007461d803300122ec424d89a5162a27c46438c9711d20b7c17e8b5d122a0a6a01ec0091762064a015c931127224d41b3898d126d00964988935187600cc0048bb1170a001c5b8800d11a6005424d89a5162a27c464388e113a21c1c42d82bf126224d449c8367197224cc0128cf90896097403a80f6804b297c4708c87192e245453982c714ae189c64d4023926224e4103823a802b24c4004875d167100364988009001a1d7459c400d926202944988939126a0d9c03b82070bca0e2423c8481164e057401d80e1026207f2004c0ed001224e40298134801324c400a800900ee081c454843d026900264988937126a0a441b3803d012e00540068595040e1a9428d80871266) (ReplayFast.packedGroup 5 0x46498800d0006003c0088397126e24d4148840100162d9462780091762001c5b88207135e2ce424d8159156a11e42658b1503fe2d3c3a2812d187624fc05c8cf913ea32143138b33098e24e40298063046608d45658c970e6e006c64d8b1d09a606f416340119262003449b89350e8a313c0048bb1000e2dc41038003135e2ce424d8159156a11e42658b15001607fc5a78c3b127e27d46428627127233e409680b91a121b2c08c400f9262003400b8011126e000c49a8291005a081c00383eb0352006414e8729001e0bcc521401b9262003400480070006056455a8207135e2ce40058b2716e217945d8801a801724c40068937000624d41488009040e0574251800b07e600ec1f382d9044e025403b801f06ce054c097807280372a9426240159262002437682008007000c0678938800724dc49a89310e8a022c0048007040e0a4400c800300460bc41f28015023e054434640039262003461d803300122ec400d800716e21a4c55a849f015204fc58a808b0006200c08d8a65050e019c4de8b3919f2325c5c385e5197202dc52f851f0d9e2c9c326871713ea017453982c7163a09aa00dc9310006006c28f80b3016d006e0458931001a0024003820703f2069c34981230d1a040402a808d12da026c25e8b968007022c00180cf1271000e0018b87003624d2001c003126e048c2048407080215f45a9831d0039006e498800d189e00245d880070d662dc43498ab5093e02a43c48b15000624dc2038a6511a61c1c5a784011a120ff451d84c911f20a8c3a280231972006c1f583f303ba008200dc00d12620a8c49b8c4f000e2dc43498ab5093e02a451d86b30f122ec458a84c911f200941fe80231972101c2008d09001a24c449b874506ce001c5b88693156a127c0548a3b0d661e245d88b15099223e462780770546006c00689311762001c3598b710d262ad424f80a90f122c5453288d30e0e2d3c03b8253004224fc61d401b8dda094444d801a804b24c41fe8405040e07e400f800d12620ff40118cb91762001c3598b710d262ad424f80a90f122c542038a6511a61c1c5a784011a12081c0fa854507a206444cc8b0d0049007e498800d043a081c0038b910df6007c45a402199f20082012c00d12621d141b3800700ee081c0108cf908960ad4067806e804724c40068207000e2e440598aa1031a07e40b688b506e2004c1a840218d9603f40678c86803324c403b80290031007e2248040801f24c4006893900a624d40048007040e0fac00f8127088e11041da80c501961ca400781f8803f24c449a83eb00e201e449c82f906462b3c36d401d8246010a001c0031269)) (q (ReplayFast.packedGroup 4 0x3e0068931126a00141b38009126e0a4400c8207000e2e4403b8001046e089c10e8013004606341208069061a06ac1f282f107fa03144098261027200d405a80d0800b24c40068009000e000c0ac8803040e000411b8229126e24d43a28c4f17622dc44d78b3909362ad423c84cb162a002c0ff8b4f187624fc4fa812d01722c9c57a8291005e00fc01685e51272321404a80530e6e189c00a86ed166601ac05d800f197203643e18215192e326c269870d017e2bac15d81f1011e10244df8a9d000a18cc67c85ff055a0b1a007c931001a24dc49a8745189e00245d8800716e2081c00189af1672126c0ac8ab508f2132c58a800b03fe2d3c61d893f13ea32143138b33025a02e4539870d00be0b1c5bd811c800300440068931001e33e40008937126a1d1462780091762001c5b88207000626bc59c849b02b22ad423c84cb162a002c0ff8b4f187624fc4fa812d01722c9c57a82910bca094406280231972005c0068931001e33e462780091762001c5b88207000626bc59c849b02b22ad423c84cb162a002c0ff8b4f126e24d43a2812d187624fc05c829104a203140118cb914be00044fa8b2715ea00b42f2840104e6325c02e8a73058e0b8c2ff81110256006c23582ed05a5005e083829b190e2ccc05f89e3163a17fc09584bd0135) (ReplayFast.packedGroup 3 0x68931126e24d43a28003052200240038b71040e26bc59c849b02b22ad423c8bb1025a313c2658b150bca002c59381ff169e30ec49f80b913ea001400c8cf9001e32e4000816b024a034c083829b190e2ccc029803103b2278c5658163163900060068931001224dc00189350522001400c8cf9189e2ec40038b71040e26bc59c849b02b22ad423c84cb162a002c0ff8b4f0e8a04b461d893f0172003c65c8a5f06ce2e444018001046e089c10e822913ea2c9c57a802d0bca1bb405d8c9700ba29cc14d82c708020b8c2ff8123034e04445d181730dc6265423589590071))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a0088050000000a0009000000004000800004000000824000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a0088050000000a0009000000004000800004000000824000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a0088050000000a0009000000004000800004000000824000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 59, 86, 107, 122, 156, 159, 173, 175, 204, 206, 215, 219, 229, 231, 234] 0x4a0088050000000a0009000000004000800004000000824000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j16.mp hpred)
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
