import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d232463889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x115195) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x2023c470881)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x19226444809) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1e634c59873)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1a233c2884f)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3746684d)) (.fork (leaf 0xf21dc39867) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1e23bc738af)) (.fork (leaf 0x1762bc558a3) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235464859)) (.fork (leaf 0x1762744d893) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe619431843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722d454839) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e635469893)) (.fork (leaf 0x14224447889) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x101153) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762d459893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1c22844f89d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1a632c61883) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da334658c5)) (.fork (leaf 0xf21d439855) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239c64869)) (.fork (leaf 0x1622a453889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x111197) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x610a212422843084)) (.fork (leaf 0x1822e45b8b5) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e234467891)) (.fork (leaf 0x19a2744888d) (leaf 0x12589a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622bc56831) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1be27c4d81f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3446784f)) (.fork (leaf 0x1021f42e83d) (leaf 0x121892))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ba2744d895) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xea1941a825)) (.fork (leaf 0x1f62ec5589b) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3646a855)) (.fork (leaf 0x1a625c49883) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1722d4598a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ea394628a5)) (.fork (leaf 0x1c629451883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1b235c6a8d3)) (leaf 0x1181c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be35c69897)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x5b036)) (.fork (leaf 0x1ee2dc53837) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c2344678cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x124818))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x17e2844f897) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xee1cc33863)) (.fork (leaf 0x1822fc5d8af) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc33837) (leaf 0x120810))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1da2f4588ad) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be36c6985b)) (.fork (leaf 0x17627c4d88b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd219431845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2ec5989b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e635c69893)) (.fork (leaf 0x1a22c448889) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762dc59833) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3a472865)) (.fork (leaf 0x1422744c821) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1ca31461845) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 98 [97, 114, 34] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba344668c5)) (.fork (leaf 0xf21d432855) (leaf 0x11e80c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d22e454889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1722844c889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x18620c21803)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ae354698c3)) (.fork (leaf 0x19e27c4888f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ce394718c3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x14227c4e89b)) (.fork (leaf 0x2023045e8a1) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de33c6584f)) (.fork (leaf 0x14624c41803) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17e2c45788f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ba2f45089d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822f45d8b5) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea35462855)) (.fork (leaf 0x1aa2d44a893) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722d44a835) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee39c71867)) (.fork (leaf 0x16a2b4528a3) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xb0d5a2b2)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 0 2 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b234464889)) (.fork (leaf 0x1e61d439853) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1be3646b897)) (.fork (leaf 0x1ae27c4c897) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x85)) (.fork (leaf 0x16e2cc53837) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x13623c45883) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x106605408))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xd219c32863)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1dc39837) (leaf 0xc758723e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de39c678af)) (.fork (leaf 0x1da2b45582d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2f45d89b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b635c69893)) (.fork (leaf 0x16224446889) (leaf 0x12781e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62d459893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1822844f891) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1aa324628c3) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3346588d)) (.fork (leaf 0xea1cc32855) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239464869)) (.fork (leaf 0x1722a452889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1b22644b889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc5a839) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c234466891)) (.fork (leaf 0x19a2b44680d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822c457891) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023846f8a1)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2dc5783f) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19e32c6384f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xced96242))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xde1ac1782b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3646a895)) (.fork (leaf 0x16a2644a893) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ea2d459835) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c718c7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 95 [91, 87, 31] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b63346588b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a473869)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x73066)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c2344678c9)) (.fork (leaf 0x15a2744688b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622bc568a9) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be35c6785f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021e43b839) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1f636c6985b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x14227c1081f)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba35469855)) (.fork (leaf 0x16625449883) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x112a23)) (.fork (leaf 0x1e62ec59893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d239462865)) (.fork (leaf 0x1822844e821) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1be35c678c7)) (.fork (leaf 0x1ca354648c5) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1942a835) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3945686d)) (.fork (leaf 0x15e2b45588b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c4c859)) (.fork (leaf 0x13e2744d893) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45b839) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b6354698c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1161f5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e639c718c3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x18e31461883) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19e31c4784f)) (.fork (leaf 0x13224444809) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1de2c45782f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c23746689d)) (.fork (leaf 0x1ba2f44e895) (leaf 0x103e00260))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x20230440841)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1aa2d44e895) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2944a835) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee39c63867)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1378be))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xb2d5e2ba)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 0 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b232462889)) (.fork (leaf 0x1e61d439863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1171a5) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235c69897)) (.fork (leaf 0x1ae2644b893) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x20238460881)) (.fork (leaf 0x16e2cc53897) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x11e23445883) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15e29c4782f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822f45689d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3344684d)) (.fork (leaf 0xf21dc33837) (leaf 0xc658523e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1762bc5582b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b23544c859)) (.fork (leaf 0x1762744d88b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13a2540e815)) (.fork (leaf 0x1722d44c839) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1a224447889) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762d459833) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea394718a5)) (.fork (leaf 0x1822844f899) (leaf 0x110619430))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x17a2ec568ab)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19a32c6284d)) (.fork (leaf 0xfa1d439865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1d22a453889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1422644b889) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x640a813024043084)) (.fork (leaf 0x1722dc5a899) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c48851)) (.fork (leaf 0x19a2b44e88d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x116a2b)) (.fork (leaf 0x13e25c4781f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1de33c5788f)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de33c658c7)) (.fork (leaf 0x1021fc3b83f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63d479873)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13a26c4681d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xee19c1b827)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235462895)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16a2cc52895) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea39452865)) (.fork (leaf 0x16629c51883) (leaf 0x115623444))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19e3346588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ae27c4b817) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x6a054)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233c66891)) (.fork (leaf 0x15a2444688b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1be2fc5089f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x2023e440879)) (.fork (leaf 0x1822fc5b8af) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be344678cb)) (.fork (leaf 0x1021e43b875) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c4768e9)) (.fork (leaf 0x17a2b44682d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xea19431845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e636c698c3)) (.fork (leaf 0x12e25449883) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1e62dc59893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1c22844e891) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1da394668c5)) (.fork (leaf 0x1ca334648c5) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a23346288d)) (.fork (leaf 0xfa1d432835) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646b899)) (.fork (leaf 0x1b22e44c889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1322240c809)) (.fork (leaf 0x1f22e45b899) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae35469893)) (.fork (leaf 0x15e27c4788b) (leaf 0x12681c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e22c456891) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e6394718c3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x202304588a1) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be33c6384f)) (.fork (leaf 0x18628c41803) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63cc718d3)) (.fork (leaf 0x17e2c45782f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1722d41c835)) (.fork (leaf 0x1822f45d89d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1aa2744c895) (leaf 0x129822))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17a2d452895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ce38c63867)) (.fork (leaf 0x15a29451825) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xb1d5c2b6)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 96 [88, 80, 128] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 0 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d236464889)) (.fork (leaf 0x1e61cc31853) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c63897)) (.fork (leaf 0x16e27c4b893) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x87)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x19623c45883) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14227c4d897) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2b44e83d) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ee1dc39867) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c5786f)) (.fork (leaf 0x1da2c4568a5) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63746d85b)) (.fork (leaf 0x17627c4d893) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2ec598ab) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e635c698c3)) (.fork (leaf 0x16228448889) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1762dc59893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ca38c52865)) (.fork (leaf 0x1822844e899) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ca334628c3) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [94, 89, 85] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da3346584d)) (.fork (leaf 0x1ea1d439865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1722c454889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23646b899)) (.fork (leaf 0x1722644a889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x12620c09803)) (.fork (leaf 0x1822e45b899) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a233448851)) (.fork (leaf 0x19e2444788b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622bc48831) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1be35c4f897)) (.fork (leaf 0x118a2f) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be33c6588f)) (.fork (leaf 0x14622c41803) (leaf 0x122814))) (.fork (.fork (leaf 0x101147) (leaf 0x1f63dc79873)) (.fork (leaf 0x1de2c4578a7) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1422744a81d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3746a855)) (.fork (leaf 0x16a2744a893) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c71867)) (.fork (leaf 0x16a2a4528a3) (leaf 0x11762726c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1ea3cc728e3)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(conC h 11 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x10213d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ce2bc53827) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x10d197) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x79072)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c234467891)) (.fork (leaf 0x19a2b44688b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fa3d479875)) (.fork (leaf 0x1622bc56891) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1be27c4d88f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2ec5b83f) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be3446788f)) (.fork (leaf 0x102a03) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x102145) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f636c6585b)) (.fork (leaf 0x1ba2844e89b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xda19416825)) (.fork (leaf 0x1f62ec598ab) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x13625c49883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023e4748d9)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x14e29451883) (leaf 0x114621440))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1ee39c6b8c7)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [121, 126, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 95 [93, 91, 31] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da3346284d)) (.fork (leaf 0x1ea1d432835) (leaf 0xc4581300))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3345686d)) (.fork (leaf 0x1762b4558a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646a899)) (.fork (leaf 0x17627c4e89b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822e45a899) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b635469893)) (.fork (leaf 0x19e2bc4780f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x14227c4e891) (leaf 0x134838))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1a631461883) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1de37c6784f)) (.fork (leaf 0x19224444809) (leaf 0x123816))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e638c69873)) (.fork (leaf 0x17e2bc5588f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x131832))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xea1942a845)) (.fork (leaf 0x17a2ec5689d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x2023e470881)) (.fork (leaf 0x1722dc53897) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x11a804)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a232462889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x10f1a5) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c698c7)) (.fork (leaf 0x16e2644b893) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x2023c460881)) (.fork (leaf 0x17e2dc59837) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1922a444809) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2bc5382f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746689d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xba16c2a853)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba3344684d)) (.fork (leaf 0xf21dc39837) (leaf 0x11f88e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23bc678af)) (.fork (leaf 0x1762bc5588b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23646a899)) (.fork (leaf 0x1b62744d893) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xba1540e815)) (.fork (leaf 0x1f22e45a899) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e635469853)) (.fork (leaf 0x16224447889) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da39471865)) (.fork (leaf 0x14227c4e821) (leaf 0x110619268))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1622bc568ab)) (.fork (leaf 0x1c632c61883) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 97 [101, 113, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21d439835) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c54869)) (.fork (leaf 0x1722a453889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13225c4a889) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234467851)) (.fork (leaf 0x19a2b44888d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822c4578a9) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1121df)) (.fork (leaf 0x17e27c4b88f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2ec5783f) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233c4784f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xcd593242))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63d4798d3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13a26c4a81d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xda19422825) (leaf 0x7e0dc17827)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1a62cc49883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea39462865)) (.fork (leaf 0x15629c51883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1ba36c6a8d3)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b633c668cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d239c72869)) (.fork (leaf 0x16e2bc538a3) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x5d03a)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e2344678cd)) (.fork (leaf 0x13a2444688b) (leaf 0x124898))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c6789f)) (.fork (leaf 0x1be2844f897) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x2023c440871)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ee1dc33837) (leaf 0x120890))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023c4778e9)) (.fork (leaf 0x1da2c45682d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1b627c4d88b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd219431825) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e635c69853)) (.fork (leaf 0x340580a012223846010) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1822844e891) (leaf 0x13583a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1aa334648c5) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1da344668c5)) (.fork (leaf 0xf21d432835) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c64859)) (.fork (leaf 0x1b22844c889) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12222408809)) (.fork (leaf 0x1722dc54839) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19e2bc4888f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822c456891) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ce394718a3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x2023045c8b1) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19e32c4784f)) (.fork (leaf 0x18624c41803) (leaf 0xd159b244))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1de2fc588af) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x17a2844e81d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822f45d8ad) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1aa3144a855)) (.fork (leaf 0x16a2744c895) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ea2e45a835) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xb155b2b4)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 0 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d234464889)) (.fork (leaf 0x1e61dc39853) (leaf 0x11b806))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7)) (.fork (leaf 0x16e2cc4b837) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x15623c45883) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xde14427847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x106e06262))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xda1ac32863)) (.fork (leaf 0x1fa2f45689d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xee1cc33837) (leaf 0xc758730c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de39c6786f)) (.fork (leaf 0x17a2c4568a5) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1762744d81b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b635c69853)) (.fork (leaf 0x1a224446889) (leaf 0x12789e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762dc598a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ca38c62865)) (.fork (leaf 0x1c22844f891) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1aa334628c3) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0xea1cc32835) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d239454869)) (.fork (leaf 0x1d22a452889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1422644a889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x11620c05803)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e234466891)) (.fork (leaf 0x15e2444788b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e22c457891) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x2023846c8a1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1ea3545a895)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de37c678cb)) (.fork (leaf 0x12622c41803) (leaf 0xcf597242))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1622bc5388f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x17a2844e895) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1622b41882d)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3646a855)) (.fork (leaf 0x1aa2644a893) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x110a1f)) (.fork (leaf 0x1722d452895) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c718a7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1d239c728e3)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b633c658c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16e2bc53827) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x7506a)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233c64851)) (.fork (leaf 0x19a2744688b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822c4578ad) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1be27c4d897) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c6388f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1422744d895) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x7a0d416825)) (.fork (leaf 0x1762cc5589b) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1aa34c62855)) (.fork (leaf 0x1a625449883) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1d239452865)) (.fork (leaf 0x1c22844e821) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1de39c678c7)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da374668c5)) (.fork (leaf 0x1ea1d432855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15e2b45582b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13e2744d88b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2d459893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e639c718a3)) (.fork (leaf 0x14227c4e899) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1da394568a5)) (.fork (leaf 0x19631461883) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1de37c6788f)) (.fork (leaf 0x15224444809) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e638c698b3)) (.fork (leaf 0x15e2ac5388f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17a2744a81d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xda19426845)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1aa2744a815) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023f470881)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xb355f2bc)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 0 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d232462889)) (.fork (leaf 0xea1cc29833) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x16e27c4c897) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x5)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x13623445883) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1de2fc5788f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x20238440861)) (.fork (leaf 0x17a2d45689d) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1dc39867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1da2f4568ab) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be3746d85b)) (.fork (leaf 0x1b62744d88b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xea1541a815)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x14224446889) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea39471865)) (.fork (leaf 0x1c22844f899) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x17e2ec578ab)) (.fork (leaf 0x19a324628c3) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 98 [97, 100, 102] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da374668cb)) (.fork (leaf 0xfa1d439835) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1622a452889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1722644b889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233464851)) (.fork (leaf 0x15a2744680d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1622bc54831) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846f8d9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x133836))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2dc5789f) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19e32c6388f)) (.fork (leaf 0x1021fc2f83f) (leaf 0xce595242))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1622bc558a7) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1c23746d89d)) (.fork (leaf 0x17a2744d81d) (leaf 0x130830))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xda1ac1682b)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235462855)) (.fork (leaf 0x13a2644a893) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1c62ac51883) (leaf 0x13683c))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1be36c6b8d3)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b6334658c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xba56d236))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12b826))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x6b056)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233c66851)) (.fork (leaf 0x19a2444688b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be35c6789f)) (.fork (leaf 0x1be2844f81f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de344678cb)) (.fork (leaf 0x1021e43b869) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c4748b1)) (.fork (leaf 0x1da2f45682d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1b62ec4d893) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1422741081d)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e636c69893)) (.fork (leaf 0x13625449883) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e62ec598a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ea3a472865)) (.fork (leaf 0x14227448821) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x19a32462845) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 98 [100, 102, 34] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1a23346284d)) (.fork (leaf 0xfa1d42a835) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da394668ad)) (.fork (leaf 0x1762bc568ab) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23646b859)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xce19431823) (leaf 0x15222414809)) (.fork (leaf 0x1722dc4c839) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ae35469853)) (.fork (leaf 0x19e27c4788b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e6394718a3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de33c6384f)) (.fork (leaf 0x10ea1b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63cc71873)) (.fork (leaf 0x1622bc4782f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c23746a89d)) (.fork (leaf 0x13a2544681d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ea2d452895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13783e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xb255d2b8)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 0 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61cc31833) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ae27c4b893) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x4f01e)) (.fork (leaf 0x16e29c4b837) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c668c9)) (.fork (leaf 0x19626c45883) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14227c4b88f) (leaf 0x107607262))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xde1ac33863)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ee1dc39837) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17a2c45688d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1b627c4d893) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xba16c0e81b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ae34c61853)) (.fork (leaf 0x1a228448889) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1c22844e899) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ca354628c3) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [107, 97, 41] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19a32c4684d)) (.fork (leaf 0xea1cc2a835) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1d22c454889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646b859)) (.fork (leaf 0x1b22644a889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45b839) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15e27c4888f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822c4568a9) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e639c728e3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x2023045e8b9) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1be33c6584f)) (.fork (leaf 0x18622c41803) (leaf 0x122894))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1622bc5382f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1422744681d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x720dc1a833)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea35462895)) (.fork (leaf 0x1aa2744a893) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1722d452835) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c71867)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11762744c))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1ee3cc738e3)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 96 [94, 92, 128] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba334658c5)) (.fork (leaf 0xf21d439865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1f23a473869)) (.fork (leaf 0x15229c52889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x110197) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x2102202402803004)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234467851)) (.fork (leaf 0x15a2744888d) (leaf 0x12581a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13e26c4781f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2ec5789f) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be3446784f)) (.fork (leaf 0x1021f43685d) (leaf 0x121812))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ee3d479873)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1422744d81d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x15a29416825)) (.fork (leaf 0x1f62ec5989b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3646a895)) (.fork (leaf 0x16625c49883) (leaf 0x128820))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10f1b3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ea3b472865)) (.fork (leaf 0x16629451883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1a233c668cb)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19a3144684d)) (.fork (leaf 0x1ea1d42a835) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1762b45588b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1b627c4e89b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x12223c46889) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762d4598a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1181e3)) (.fork (leaf 0x1822844f89d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1de39c578a7)) (.fork (leaf 0x19631c61883) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be33c4784f)) (.fork (leaf 0x15226444809) (leaf 0x123896))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1e638c59873)) (.fork (leaf 0x15e2ac4782f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ba3546685d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1318b2))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xde19c27847)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x10e195) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x2023e460881)) (.fork (leaf 0x1722dc53837) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xb4561234)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 1 2 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12367d1848c892b1c74588448f885e06c2236c46d1f5912362368faa8917267458b448986661202243c41b16e2104a242c65d02b2196a241c16102b61962240cb1d089610c223fcad308c911f631b879108f71a6c34944798d361a7c59444779ea20eb47a9447191162e94444446f90922f7c423446d9f4e09547d4445f88be2c3a235c141028a196222ccb0f09761162232c6190e25117e2d68bb10b5d1166587879f0a7a16b222bc13b0cb5115651e845386720efa226c68b17861a32220c89111262ca221fc65b1786196221dc7ed110110c658e819f086110e64418bdf110110de3be842886cf0d9c58a443188561062042c0851622145c58b442f90221f2c424442992e215242c0442189461a74331440f8d5e1acc1c243ff8c2a1a2a1fecb1707e31fc448943d992362f7448c43cd8e760e7a1d0c88517b622221cfc895111e06da1cec44b08250e6e4c3898f16510e662278ad716210e164918384872f25ac4b28b2887230ae415d81ac87172afc3f58a1b13fd0d9e1b388fb070b249c0db43818d2a2efc347437f81d603b40d9437b956a10621bcc8b1116a06c21bac327162e248c48e4367962a23dc0bf88fa86b73f247ec42c7858e387a1a3c2c71c390cde1638e1a866b0b1c70c432f858e385a13cc2791a610cb613c8d2e865709e4696432384f234aa18cc2791a510a361468d22862f0a34690430d851a347a185c28d1a390c261468d1a853f0a7c6804303853e33fa176c29f19f90ba614f8cfa85cf0a7c67c42e5819a33c2171c2b119350b861588c9885bf0ac464b42dd8562325216dc29118e90a961528c6485b30a9463142a98552315a15ac2a918a90a2e62382b5051630e216bc2b518690b56586851a85a71a545d2869285a30fe4167c60f0d250b3634c85f90cc10b2e3ea8a0f101d0b260708b0e858f384c0ff8e14858b22a44558b28805b2c3c06e802d01c50b0e3308b9b0cbd0ace6368c6f055b13ec58a42a38a2a2c5a14fccf503c233da146cd171a321872143cd0316be341213ecd330c7634d213ccd25046a349a13bc54b162503466708cdf16ae32d2065ccc90196332a066c0cd19b633246658275019a0abc1588cdb01a2322c64d8cad019a0ac41488cdb01a233746608cc3196a32a464c82c3190d09d664f8b55194103466658cc918fa2d2c63f40cd858a03341588c9d055e323c1568c7b054a31ac068827904fa0a1c146827704ea3f5c7ea8bfa84eb09d4604427784ee305a146c29f18410a1e1468c2e84fb0a1c61f427984f2313a068c2a318b9033615882af05220a941548cb11966327c6508c9b1916323463e8c7f18ee319462b80d1051609f461b8c391866309c0668c2481a3311c6208c4301a20aca162c2b1055e0a446628cc7196a0adc6568c9b191a0b0e63a8c6d168a31ba15bccb5193e2d4465042b5856a308c0e28c24856b09f461342b38b322c3a158cc910466324a157c291055a31e2148c2af05620a44145827d1892312c6218c37187230cc61380bf18490ac61548c58855f0a9463342ad855a0aa41518c5a855b0a9463442a998a2080462942a598be071c63042a384f20a446264279850e09e461e4287851a0a1c616428d853e0a3460f429f853e0a8c7ea8fd317f10a8e13a8c06853f09dc60a429184f20a2c61d4279850e09e46154287851a0a1c60e428d851a0a447e98fd117ed0a4613a8c04851b09dc609428b84f209f46144279850e09e460d4287850e0a2c7e88fcf17e90a2e13a8c02850f09dc608427d84f2306413e82871f9a3f2c5f8428784ea2ffa13ec277181909e613c827d1f9e3f345f9427d84ea300213ccc0f04ef2c2c6054275960e2ff212cc0091732002a12bc009172e002a12ac009172a002a128c0091726002a126c009170e002a124c00916f2002a11ec0051672001a11ac005166e001a119c005166a001a100c0051666001a0ffc0011662000a0f0c001165e000a0e3c001165a000a0e2c0011656000a0dbcb0d16122c920d9cb0b160e2c8a0d8cb09161a2c820d6cb0716162c7a0ccc00b15f200220c9caf50015063640680068317202c00341839012001a0c0c807000d05fe402800682f7200c00341739002001a0b8c7ff000d05a63fe800682cf1f0c00141658f82000a0b1c7bf00050586317800682bf18b4003415b8c56001a0acc627000d051631080068283187c003413f8bc6000a09ec5e1000504ee2ee8002826f14bc003412b8a56001a094c529000d04962938006823b149400341118a46001a087c4e10005042e26c800282131354001410789a2001a082c4cf000d040e266800681f7132c00340f5898e001a06dc4c5000d035e261800681ab130400340d3897e001a067c48d000503362438002817f121400140bd800e120c00240b7800e1204002409b800e11fc0024099800e11f40024097800e11ec0024095800e11e40024093800611c40004091800611bc000408f800611b4000408d800611ac000408788ca002203fc45f001101ee22c800880f3115c004407584ee0012035c23d0001019e11a800880c30504002405f8276001202bc10700010156082800080830244002402d80aa0012015c02b000100860028021000d0076002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x18b47ba461b89a23e221a3c3471efa18b47b9434789a23e1a19bc3370c5e3c5219bc4bf1e410cd619a862f1e250cd625f8f1e86570cac19a86211c7d0cd63258e4c8657393c72c432386460cac3108e3c8657192c72543239c9e395a186c30d0646188471d43238c963922186ce4f1ca90c2e185830d0c4238e2186c64b1c8d0c2e7278e52858f0b1c18586731c050c2e3278e1085d30d1c17486731c010ba63278e0e85bb0cdc16e86731bfd0b763278e0c85b30cd416c86731bf90b663278e0a85af0b5c19580a31a1a0c3216bc27d1a750ad615a832306160ba468442b584fa34e2159c2dd0c360acc16c82b505ae19a23f9cf7714963de2227c999162d04be22785a2821b07840a7812f02191f960e384eb09c9178e34c85e28fc7071c03980708bcb1a742f247e1838e027404180708a7f013425e853e8a77078426d45399416283429d85388a4f150429342cb847a0b2a3efc583175216223ebc0e101c9106620c8b1c8827104c58e441b88362c723eac71b16211c5e38b8b108fa31c6458847158e2a2c423dbc2490f6d1f360ff87c48f87094452c47c184aa2b7a3dfc23d101d118e12b84628ecb1d9458947bd846614da3ddc8fd16291ee648d8b168f6b245458b47b3923a2c5a3d8c8f916290b5626182d4848b07fc12247af91f62c52269c20109a51eb612689ac8e9b07840864633846a18ca39fc1c700e11cf60e2802e828708d40a1473587822c6a397c1e10bd107ae0f58b108473092411c472983de2c4238ec3c716351c4612b8af08e1b246458b470b92262c5a383c25915ed1c163b58b1281bf037c58740dd81ba2c3a20ac415163916ce2d98b0e87b30f6458b4701838e13922d6c5ad161d1bfe3b68b128dfb16c458746a78ece2c4a176c76316250b7e12c846885531a7c518865e81470bb40518ce901a2337c6708ceb0b86332c6678cb9055209d664f82771941028e35382df1996332413a82df19921a9c05182a91976328c16e861b05660b6415a866905ae30c459d8c3284eb32d465c82750551028e64f80a319411bce5898765178e1da2378c0ab015206b218ac31512d20be236ecd670d4235a2364c33d0359038e0718b0e859f1a6416746c58702172c34e81b68d6b24f44a18b28878b0f1458d46698cd2311216fc2df19a518ae3158f9c8d6718ac7cd46a785be3352159c2b318e1186e30d8c808d0f2c543ed897f11ed1a160df8b6103851a0e58a83150fb623fa030c11f00c2070233ecdbd0e5236fa33dcedb12523b7233ccdbd0e5e36fa33bc79f095e1a52339cdf9055e37da337cdcb1b9a36f46df8db116ee36a22f0ce83112e3a122c6c7131621121e17a8b4f05fd0e763cf876285cb13dc4bf82e1873e17840db42db924a248459442b7916e0ac61ce8b1c855f1e8c589429f890e2c72148c6190d150a3607a8105108d0a1e19c83d306d509e60e28490819b22f445c81b081970a1c3378279051a0a9468a829f05c20b6c0668291055e0ac46788cdf19e6327c15b80cb194233842ad8c6e819731d464680cb1942327c6708cdf18fa31fc064858d161d032e64d8c87193232bc66080cb19ad0b6e16d8ca905ca034465e42e185ca03441708cc119b20334679466f84fa34fa143cd531aa219bc1438d408cdf0a946888317065a0c0e13e8d3c854b0c0c33782df19b20a941708cc28cdf33bc16f8cd31992332c6768ce116b2337a16fc2a5197e32f415b82a985163292152c28b05b632aa145c2df0cde19cc15282a90cd20a2a339c2b318e519be30d8c828cd3310425e8c428c9f38141248e068c97390411e8e428c5f18bc5878f0b064e3c32317cf0b09163c32316cf6d07ae3dba315cb1d1f3210b47cb46279f72095c7dd42e39f8209647e142e185b632bc171861b055e322a16dc2e10c4e0acc16d46278c36321a310cb171c661fdc71a461f962218643cb871a841336f41048dbe8c3731f42618c7e8c0b337c67085fd8bae17440db45f7893216022fac1b70bdb08cc0d945e78fb223fa2f2c49f0cc5178e30786908bc31f4c42845df92f625d459445dd885a106a083c68f0b96041c0db45db8b921cf422045d991ea2c522e5c68b028a1a3a2e4c73f0e860e7a0f8c1f11621171e58d85c587da0f1a20bc417163916d62de81b68b57066c0ce81ac8b471fd448e459b96360f740a583be8b2704cc0f3457981422c3a2bac3d506760daa2b9c3a9075606ca2b7c34f069a06b22b6cb1511f62f5c47e455d961e16c408e85ac8a9723dc58a454383ee06ca29fca490d1514ee2e985d5165114e65088a0d1416283c0db85cd0b9e2ca2297cf5114263d4a296c1bd168207021ebc3d7163514ae1df8b1a8a5306dc11e837e8a4f13bc2c045258d6a1acc59445238d9a1b2c28ec8170361146e3be87648a2f1cd45944515942a286c5944501922e2c5a27fcd6d1b0513f66de81fb1b7d13ee3f884f3923a2eb448b40e581ca2c3a276cb130c6e1db2273c8ff1629138e19c843089c31fd4524843889bf2c6c1a283ef09a9115e48e8baf123504fe09f845689b717cc2f444d996360ef45c583c085a30fdc16844d5877a2c6a268cf8104a23e0a267cf511ea6288451181b6899b2c3c11380e68997039c58744c7836e1f4c47f44c5962e26441ec40e1961e2d24070445588aa2c6a261c08505462c3a260ceab1d8112fe78b824d1e31) (ReplayFast.packedGroup 6 0x1d143a081b6819f1b2c36687970c3222b40d88901019e0a42595ca4b09a92c963f78a2896471ec45e987ae96432c3c05080e2963f198c58ccbbb0cb90a9e74182a71d092c0658d83f702a2135256dc96d15b52bf66de82071b7d2bee28585008b8733842e18cde95f3126457ac7870cb52bce159835b05561b7427f4af18a562e3c39a4aef931a258a538ca71162d2bae38a8bc90b19209e40888150361032e1ad882715de35540c48aeb01952bbe16b80ca831306246a044a796363c8c19f8f2486b7340c0918d0485670acc253835a9437286c58a4aed9e02261477f4aeb854a028a4a3c9471629154e2a984b511e92ae655c8a0492b7256c5884adf809e00e601c873c95bb2c543ee8adb89f2152a56bcba909cd2b461f783c8959b212c0bd884888bf2c3c289845e958b1a64307868c957305cc4fe4ab78d32183416949e5873e27924f0c9e110a1289e44a8a26956b112c20e42cd8d3217e41668b9f0cc52a9e1e58b2695431a640db49d58e1627543d98129036d2a76289870a952f3d2c44c89ab15233d647ad84771e7e3d1215acdbd0e6636fa145ceb91d9e3b8a068c28b01a20ad253ece631ced06266b381891ad129ee58b838509e60f643f58509036d29d63078a0502c21a4a279c4f3162d29c649385090e1929ae7998f448e6f1cdc0db49fb852218644fd4a639b26366a530cb110c1a1a4c0af849494b72c4430687d502be1a4a52cc121037529566de87371b7d28be09083709457139c09b854a94531f2c3e64885910a2f644434a27894628f44b34a258be206c24e9c9d3162d286e71087dd1c45284e3d981290e1527ee06b869293cb06dc17087d313c32e7c427473196221c8c39849df8e5e06c21f4c3e907960f224eeced31dcd09a6134824493ab2c5c3f387b30306222a4e9c9cf070a1c324e8c39f036e1f9c44549cf962e2ebc285895893932ee432e49bf9e923d624dec321090d26ae453834708da1acc4d4c303091a0c5a4d2c4a908dd260e39281b692e718d431c81b092d7366c6d848d991b22c6a4b3c84b17a621324b2c4bb09c12586094850b025e2c424adc7250a161f424a8cb0f132e25424accb17070a06dc3f387b292a32c3c28984bb0b59125e24b827892972c4430687230fa9252642480fb10a1131e58a8367070a13dc2634947870a06dc3e987ba92772c6c1ea852a92732c3c2dd85090b6524de58a87db1566152a49ac4a5146e2122499c97d094a24be27c87870b0124b61f383cb0e39141e2838b10922f1ddc276490f814a029c0d647318c221f52395c39f0e621caa216cb1d085a067c20b490594920a42481c49b04f124063218641036123fe322852a91f7052c0d648f98a72237c24f87de91ef18fc31e81b091eb127413c48f38c7a14ea478cb150fb62022476c4f50b761612475c9b1136606c2473c7770c761bfa470c3d311b1141e2838725092a2f043e848df941e28440db48db8c76146a46cc52b16d21c72364c33b0d91069e0d481a70359235e58e842b0346105201dc03b02a21cf246ac54d0e01233e4bf8b148e571104395839e917b1fb43e648ad82c6059c4fe4809962a25a42a54807962618dc3bb87048caf2c4c321855905d9192632b86490e0920161e98b1b0662171a401ceb51d9520067448e9e8fff397c739464f9cbe39e2325c64f0c951ff66e18dd68f13370c6ee4309861236b2339cd971b5919a66cb8db28c4f35146af427d84fa3562310cd451ab10cbe18588091d150c2e16c86731ce90b6631082d906160cbc71446218c42398216cc5f505b2201c6f745f58a3e20146ec451f8632200c6e24319861220046d7430986121ffc6cc430986121ff46c2430985560c646b742ab84fa0c246ad427d85ce09f46a3402f838a013c01742a78556226c45282a70be9095e3c4825712f628ec5588af0865b2bac28f428b85160cb215ac28b199e0ad43348ce685cf0a2c173862719a118ae30d862a901f186c40748a7901a203a44ccf4f1ebd21ee7a68f5e90f33d3c7ae48759e9a3d72438cf2d1e7921a67968f3a90cf3bec19b48659dae3bb2430ced91dd5216e76b8eea908b3aac76148439cfe3a52420ce811d2920fe7408e9690770cac73542c79bc60b1a41ccde5058d20de6dd8dce906336e46e7482f9b763742414cd8f1b45032e0658d7a904f032c6bc432d999e0b9a145c32d0516329a196cca319750c5e7d782e286073ebc7da40a38146358a16bc0a31ac1032e05180cb1ac90a9616b8d488147209c181832d062e028c1528d12904f0b5c6a7482585ae352a171cfb305c511b67d2846c8c573e54315480f9f2618aa359cf8f0d65186e7b5861a901b3da430d43479eca0d1a19bcf09066d0cd6783833490173c14405862f1e21202e25f8f1c901339c4339c6211cb90cae717832a864738b4191430d9c560c32325ce270615188619786730c9638943108e368c97192c72246739c9e3942163cdf5058d0ba66f982e885bb37c416e464f9bda0b62197c807065e193c6f586731bf5193e3278e08900f3754402cdc1100736ac400cd950fff36043fecd6b0633355c184c27d1a850b9e67282b484fb19a413e83190612341c67182e684fb09f469b4669999a189e6518cb6856730cc159435b98620aca171c35b05c6189c7df42e385c63f1a1adc35b0cd2189c7de466985c63f1230dc61b1efe))) (q (q (ReplayFast.packedGroup 6 0x2c5c7cf8ad51f412e7658a8e99162e22dc74d45899b6e19ba103c585173a1622102c207040a06ca640cb150fa6318263fcd7d034235fa456cb1b07ba2362368cb111b5236d445641a196261b440d08b10971b2c745c6841296c30dcc5b0836e98fb2e4c7a44c7b903620740d84397872e139a47dc14d11f531e63fe864a98ef05a40c58b7c98eb0ce42158a2e98e705c40c68b7c98e30c8405082f898df2c6c19c8bfe8f9b06c446287cc85ab13cc16a850098db0af417a4c6b82320432634cba903e10b9e173827498cf12ec4cb888c98cb22bc58b4c63966239ea630cb1512fa13e42ec4c5f8f422ca262ecb410fad28be1ea8a2e971b2e3420b45c38d7e1b040d842e785ce03442e18cca98b72c544b484e68aa720642a94b83962a2b5c5c1856c903f207c411858097bb280c5ee8a0498b3053c0a8839098af0c6c62ac30705f1314e0a6814b0721314658e83451731240e2a38902989f2c4c3bc86f2989b0b746e38dda85bb301c16e464b980e192a174cc0705d120e66038838858f301c163430b980e0c2a197cc07065d226679f880b1e922a5c44c8f3313563cbc2978f58989702ac026873c8a4720642914c4992fa12942c04c4787ee1362622c11f07560dc2531cdcb0cde19f45314c43873e0b84251896698830cfc58d4bf189662fc261fc399089627fa61ecb1715a614443da4c3b8c1e1a8c3494a61962229845d78a5a98732c5c3f3892308ad30de25d879f0b95229674188a51d0930d658b892702221ee24a8c9510f4e2c3a619c42708c530c640e84b9110130be4fe8beb13fd245e35b8b130f2e2d2c5db8916983f3d447a98a23183d30b63318b9f973e1982615c099016e251a614ca7112b1309e3b9877f16512166259869d0d1d041e42c81069843308458a4c25962e0e14604850b07b1308e28785ac98432d341b34c0b962a248c6054b9b81022cfa030c7710f221c12020c04100c206ca476c6170e5d20de41b8b9b11d9301e6f4878d1bcd028e60380a316da3572051c0a31ae92db66b38d6916da355260fcf5116ba3d4a60ec5451205306e08181b68c8b2c4c3cb864505d9306640c849695bf053456f44e389c62c7260bc54d0aa206c260ac4ef0e011ed658b870b17c21ed25bbc4bb16ed304e34c85fb0cc130464c88c0f889e0be2606c7f5162d302e3ec8ad698132c5c1c281b70fd61eca5bbc7a7052120de27a85bb0b0d117e587899708bd20be41b882f1b7a36fc6da8da916ee369a438c58302561602434c43d1731219e4338870866f0cdc438430d866e21a216ec2dd06190b5e16b8d74980f028c6bb4871965e21c2405cb2f1e710cae4058edf1de90c8e1918a1b065639b2602c3231cd12cc61918e669017202c59843359df20cd259bcb130f3e2cda2a9c6390aa52b7e04f8ade964b20445924c03922e2c4a600c6c109e223525ffc8e116352ff652583c6828f01340a34b5d87762d72591cb23162920164028b1a8c4f209431347398d761ce2575caeb16212fee12281ac97f315bc122445788ae2c5a5fbc3d30a552fd677b833497e72ae40db4bf18d3a1a425f6c10301aa1a521a0c341068606b239cc4f10e710c061908300926b1f6c49a4b3d961e038c59e80e497cf219c4344147813e051c01c4be3962e19ec58a4b3f961e038c59f84ca97bf3b8c5edcb311de6202a5ebc77d17912f562c28b9b0b0d2a8634e8aa097a71b3436581b081ef338466f80f70b862c3a5e6caad0e212f263538bcf0ec92e067418b811d09232e4658b168a3b206428e4bc396260bb45d9870497831f445de8716808306ec02081c0977f2c446d3867d177736c46e34af5894a2bd25dccf59166500fe01f818702d52b6e56d8b14975307d42a14ba78c1e29243468bc70d212e9634c860d0d252e6658e844b033e106223fc47f1621231646288c903611ce646485110e0119e66de8dbf0cf21ce45944aa787a22a9a337cdcd0cde369c6d84b97856a29540db4b9592e212942c147419b7a1d046df4b5d877206cc5108b5c97272cbc79b4b898ef628cc3884b4d89ea06da2acc5590aae06c206fc0dd169a037a5c3c4c30e152e164c6870a970713bc3e781b096ff1e642c64b7d940e2efc5004b7980921f5a5bac77909f2160232bc65716252d9602480e496bf04640dd4b5d840206da5acc7f10f992d5e4c684e096ab2c443948b4903d52d4610881ba969f04641b545a3931a168a5a5cb4b162510de25284368caf1e5c32b4b4b8f2e201a5a3c5e11d192d162dd85b480bf06ec02f81be968712ec37e4b4181de03c45934b3b88562ad225bc5510c7e12dc47a4b39855e1e5c3944ad7962a2b5c3d84a978fe62a5a59bc53d0dfd26ae3f989aa90cf2bb4433480b95da202a412c35b1049192e50d864a966b0d6c50d82b305b239e2186ca1b06190c8e50d83229077286c41d42d786b60b5a152c35b0549028e1ad80a286170d6c50d82b306150c261ad82b306110c661ad82b306310cbe159835b14360cbc74f427d85660d6c13e451f85660d6c28f8dd685cf0d6c15982e681a30d6c15980d09053032c41448a78fe6229a315c7f30c55203e3f9880e96671fcc1a34871894e21c2434c4a710d10cd65768334866f2bb477e83369663129c7944b2f894e3caa596c5410a8a06c258cc7dd16290e761ce8b12915b13f46e547458bca127c34e8b188e83) (ReplayFast.packedGroup 6 0x360e22787b48937151424d4c6185ce360a5f0cbe118c1361e74888448a3f147c184867d18f136163ed8c8a9b07189c6844d8187ae0f746bfc7db109135f619c893a99af39bc2f08cd69af70c445a94d79860e0c7417d46ab870a1aac16d4d77867614aa6bacb970402081266dc43519b535ce3868bd90a0135c6259895892970e7c4a5468d89421a342bf4d6f887a2dca391cb110f2e1adc3914d6d88562dca619cc3319c125964cb89649ad72acc6694c238f3e19044808c171845359625c8c1c9ac723ec2954cd389ee334a19acee306690ad615a86049ac302841804d198f3e34626afcc051cf506a60d487e0929712cc443472396221834391894a93a30e7c4e884b311092ebe48089de892b2ebc24a4b358c0a2cd26adc901036212e46acc7970521355e21e8414926f24dc18b4d438c32350a6a9c60f13fd2efe58986b70f2e1bfa5baccab036d252e24a8baf12951a965df8cf48d471a8c3528b28893725f424d8b74870f0e341c3841297232e4420a4d518ef22cda6a7c0d10c41353673d8d4b9d22324a5fdc39117f535261c882b088bf2c3c25d87a708bd351e72d8d3c9a8b130c5754d4395a61fd46174d3f9daa3b9a69ec64f168d3226588844b033e2e640da8b548a3f364c18cc31918f2322428f4c5b92d2316c65bcbab0f7520e625e82c88f73249c3dc4191832208e2104c541196d080e6de8dbf0412080a191c83906450b1e1638322907720e441d4d3b858e20ea49bcc990605211649b88449a7324dc75f4c93926e3af216bc2d71925028e0518c929a6f37841744c919ae63242646c277191934d6620852a9a2334445894ce399c62c4a45ec8b11179336666c8b1c985702f46154c47988e2c6a568c33102920f5456846db83421b6a2edc5db1629240e40c8902922f245c58944b7902a12da699c6cb1366185c47947fd8ffa192a698c3b3076a0dfa697c96915dd34b65878b41164134ae58886cd0a221e5c23f4b79961e03b45bc4d298f2230ea50eca1d0f81125e25584968bfb15fc61585fc96ff2c442898b7e992b1ffc4008eba979b10ac20a43bb84c20912153c3bb054e32524c0c9811799349e1c2812e91333e3444c451f8a3e192a692c31118e133c66788f5095d72c44569879715d5333e5678cce8f13371c3c448999daa3b9c5fa83371132348e5ed8ee31a433b1476747d9870a237c3ec81b68f931f243dd434188560d0420a47bd8a121ef2446c8950966223268fcf53099e27a457d4d1d82c227fa334c42b14b113fe27f86689a37263461844c5813613123fec30909fa1ff268cc4b50d151f663f587d90f7d345e5888ad30a261e9c575c61915d534567478c949a2314f467144638f2e2f0a212cccb01a103f667080fd19bd0f7e21e854a84330f7c21283130432118a619ccdf01fe30ca346c10301aa1a322f6cd110c950ee67a88f53099e0eec1dc85ec85170a2c5ed4d1390163d22688cd010ff9226e7418e85114a226a07ac0f50b012d1e5a38c949a1f39dc6834d0d88660e9c1b64d0b9bbe0ba2684cd711921341e7468c948a07140c3f24d05834606940d64cf199e23d4a681c4ff1b39340627f867299ff296c1704cfd9cca39da67dce8d192a3ae253ac9fb14e933e6102823d172d33de7678bde99eb376c16e4cf389fe36746d84c3382022c9a109c21318652fce215812107c20d041b54a7594ea2fca4d5c875172626fc4d54cf187720eec0d94cef870a27440db839f17b21f4c3df4ab78f2e2ada676c6990bf6197a2e4c04d013e00ea1e6c5c9079933ae28483d8983312ac60c4b4f88562d3a674cab115562ca2673c1b119cb143c6004ce38f3e0e745e586a699bb29ec53880990d89336e189846299b3110c211841899af1ffc4004cd58f962d6235cc6b90d7606c2262c095162e0e1428484c499a7249c59140df81be2c3a668c37f0fad33163f58cc4999f1e843834ccd82321d32663c6130e5d30a658b899718511b1616781b7095e1b12662ca2113fd330e3f584f299832c4c2e18c4e997f2d143ef4afb962e249c57d4cb78d9a32da65ecabf165132ee34e849f0cb932e651087be995f355465740f581ea161265bc51118290a9e1538e8c995f09f46574c8d8a7a15246464cb3915e274a658c98512da0be245ec7cf1179176e27c85da995f1b7427f42059b7a08146df4cad822a1d32655c0d502061a3a654c0d50afd328e6518b16994f28840db489b913606da652c9fb036d328e3fa8b17132e32862898ad30f691ace3598c96993f2c7420f84430831327620f8425164d326e21e8ab306d522666418898952f320c54b4af398fe09d457949ab990626aa400cb9d10012cd663f8275180e2cd2422cb9d108913065ce84c0861309d463f8308863309d463f831884fb09d413e451f84ea31fc28f40d184ea034227fcc7f09fd20a663f8828819731fc0658d8f1b493266641846c992f320c2464c95973a3a8a649cc7f1b15324663f8d86926f2e7475345db92fa24da1e6c5db079a11025b9cb1d08362dcc20a4c8f95aa1ed2646cb0f06420bd25a9c2f716a60bfa5eec60f14222f724c1c02f072100f63918982805f00f4055802e99170484215836a824f049c3a6432f8de20bd2185cc7f173a09d4185880117020cba644c4fd1b4d321e2e18c028407080c59347898f120b72642c7db18b52e065c08e6e9907)) (q (ReplayFast.packedGroup 6 0x1ef2736cad5083139ae05b8099017a2c5c5698cc28d6322dc5e6440f881e1ac25fbc77d094a37bc4be8dd5085e1f4c47b81ce96bf2fdc58d412788562d7a089c113024d39a65258e2696eb30dc5ba4e67811a023c63d898d1101331e0d888270c8525ce4b98cc69cc317fc71a4e5f978a1962705c81b1c153976682834d053d39663ea81250b19395e58785551326157272ac123024210fa729cad517193946499878709f22ec46f34e4f893a37a26c5cb1b07a6362a726c69d09561a42725c4af1c931a741c04c67932e1fd4509870b073e143c4138c669aa7288c6a94e47897a013c5ab4e458a16249c48f4e4395a61fd44ff4e41833e14b2698cd3116811f360d887ed0f990ac60d082b09c7f2c443098797007a12526b9cd73162d38f61eb8a4b078938ee4ad839e88ff2c4423f850b15a6186453089fb036e237c3f58a08874322541d04e39869e0e4271bcc4111b135fe4b48d7e972312e42704417963a2e4420b4853894a204c2a4877d1bde23dc4be8871090a19741cf8c1b0fa6214a71ac8f70cb5386e4808e1a9c671e5c2764e3195aa2b4c2718b1098371f7c4388c1a9b0b2c646c24e2f98b2137a716c4bb14920ffa1d5cc4516f60eaa5e6cbcd16392b5656a8b1698bf18dc1678d2918bd38ae29e84f512fa16ec5b5c4a50efa162a57cc39f07410b5e16b8d6701460a946a08b6b1ad10e5e1cb8b14904720843e9882315f135b66b68b1c9be332dc58a4c8999122c72606c321089e303421c4b3b833e2cea6eccdb31be1118e2318b12984701e458d434186822c724a5c0971295215e6118b0e820f215c0834d6586722c6a396c1990e5934be6ec8b1a869722bc6974131869604c2321c6431ac935466a88b1299a7334c58a4d6b9ad62c52667ca47199d33564588cd497832f045884e179c2e2c4a24acb11092a1f522d3c2af0b4d32166428b1498d70cf463549818f162602244c4891639082645a820899cb22d46724c5b98b62c52030c061162538a646f81b70fd62df2713cb1b09aa2d9c38e4e258342355a2eec3990bb9388e3be8e10882706841cc84129c4336cc26f4e1f962e2b4c54e4e1d8bf60b0a554caa9155a2ca270dc6150d2138662f88af49c2f1a9c5e582ec9c2b2c5c569850b0f69384e3be86370e89384631b8c1298d331a45884e0f867223625fccbf9035938361eb852a927324e458b451f8c7614aa15ac51f056a31e2633ca4918cd2e1e5c384ca9c17263421d45a38b462c5a704c4bd1101381e3c887a105b50e5e16d83968aeb04842ba4e059026310a701cd9b0da236dc5314d439492350a700c8df1bff1fd45034dfd84ee0bd2231c90108c535de58d814907aa35da6fdc637059937e636087009bef2c74215833308290f3e1e787349beb209c45e4df380e62d426f8cc4b035937be4be85269baf1b246eb472d8e5a1caa6f6ce5b19ad2e7e27a8de682eb11e431b8175184e2e7a0bac63708f205d22d3c4c30b4e0372647cb170fea323a6f5c7f5132e220249cc44f064224e258fc4a3163d37a651b8d7e80f301e458e4de792fa12942bf43ab823e0eac1b64d2f902634ba66dc3d1042a336a5a8c12116a1059e4be84a51bce1f2c0b34de78a821df447b8b2d027a196a0b3c167109101e66238339085601e40d08c5908290ece08c852c875f0ebc1d98b4080f30fdc26c807911b50e661cc8b1691b7316464688da9bcb0e441974de3833e369a51ac4c110b5260651a89809bc33cfc1ca4dd98026005c6ec4ddd845e0b7a6ecc34f1b21373656f81ac986b30d4493856c990b22bc5548925190932fe224832905bd3286550869695f32a8432e42618d3a197a03ccb1d067201e20bacc270cc501e657c8bb712ba25341fb8bcf00f236543be84d5029231bc03fcc49094a2e5427a84850cba2b3460d407995f225541fb871d09aa376403c8c59160232fa03ccc591ac201fc050832100a63734134824504c20f2c6508b17053e0e643da84c301be03940ba816d045e0dfc5a0811f00f137164928dc49bb32be41fb84d5161e316458089551b9a328465fcd05179932861348dd919422c5a57cc339197e2be249ac97d1269368e58b8ad315f532fe1fb8cbf161e0c8417a80ab015209dc6ec877d06821e5c6d14dd9962235b265fc339197d330e58b8385198606da6d2cb1117a62dfa0e7c53d0efa12140e74cbf87ee369457cc2b9057636420eccaf90361073e3be8cbe8383073c0ec81c098d7066c6354dd7835a16ac6354dd592fa3746252846e9b9f14b40de82ad189107760ee81d30a5937366d78b1c9b8b24841c284a30a49370e05c805e8e73155c39c46f78f761bdc2734dc189f210da6ddc5551b7132de2638385196d36e635b879911cd339e1bc8ce69b6705446c746b18d620b6a6d7c33907ee36bc5bd871c80f301e403d81429b5f0ce45eacb19094a25f41fb846f179f0f5c38e48f99ec22cca38bc49f0fbe040c58f453991f214e427a8bd48a4b149432e47158e2a1c5c5e78b109b5b06943f14dab834a10526d2c42b067214f43be8b73082a2c443cc8da39b2a36760d086fe9b33366c5dd8cf49b2f189c36e8d088263053c0d1813119992e6e58780eb173528e651c871c9b1b07d46c64d958c7613526c8c3f71602363c26a432f86420cba6c7c14f0359363608f852c9b170ce438e4d899b8e34da6a6cb311a99) (ReplayFast.packedGroup 6 0x2c5c28487b8872b249435186aa870f28dc5cc410f870e31041ca85930212043c5898b171a5621a44784593872a2c6c4fa89ef188223ac2c983ed1a362c5a2c9ce27162e2c544d9839516362c746208593162623ac51c89f513de01e47338c7b18de35fa2c9c8eb0b262c7462089b3136221547648b1290ab2c44225829e8b272c6c58e8c41147236541ca89f513ee27c44f788cb1c5e2c5458b8e4d0b2626341ca45939426302467680bf0bc50e5658d8b1d13ee27bc4d88c4116262154588844b10ba23ac47b8beb10ba2c4c4d888f711d6071458e885516220e1c26189f713de0e5459c82b90722069c2c982af1a3312e43454b3990aa2c4458e844b16712fae5878d191c5e0a7a42ec85516220e1c087810918822c5443487db12fa152a42ac38710ba2c4c1c389b31362023442a8b0f072a3b2242ec8eb0fc7144458b4395838a2c4c58d8b1d070e130c4d989b1188238bc26f88d916a6053c1eb8985053e0e54140824517f21bc468287e30e7e0ab42fbcb2d0efa17da140cb190502127423748558a262c5a3ecc0bf1afd1ad635a8aa08e2f319c3684387962a0e1c58789f513e2378c3da4387962a3cb458e8beb05722d4c4c2801700220e1c620871d07ae389c6ca8b1313ea27c44d98b170f6a113c2438dfd0efa1c5c3ec8b1b163a27dc4f88c410bf60b0c0af8715089639746a447d9870a35cc1bc849910e21f6442a885d04f12fae58d8b1d1e5a0e1c620871d07ae389c26a8d95162627d44fb89f1136627bc5f58d8317e2388c0e28b170f6a26241bc89950a020e1449286990bc6304c613885d0f85388e4d889ef13e227dc58989f5163a2c6c7968c41070e13546c18f230e3a0f5c7138d951e4a388c79c4d839b0636cc62c80a905e93ce658b8d49056e053c2808bf107093c8e58886cb1e453cb64f88f2b962e2e14759c8af162939863108d00973312747304407931a3aca1c3cb13163a0e1c58b838d13ee27c46208b39080e0ae479281c511d62e646954b3998820a7a1c3cb1b07de2c4c31b8b1d070e0e3458a82bd072627d44fb89f117d62c5c280892712462a8476b8efb16720e142fd863383f618ca792c1a1034e3c92794cda71a01358e6b18b1a9e4b2c4c791cb110f2e16326b1c3dd1ac537d61b88b7b06d932465888da909fa36c46c44b6d9bea06c2313c6271a1232445b68d4e9e433c2474e4f1d9e3a2c5278fcd4118c31b746304f1d8fb62acc5f085da9d2f20a474b42c795e6319c41786d1058d32961f68ca49e333a4c6494d399d2634e2602ce911a71210660288409e2f301473e4dc99662210269bcdc91a6d3c566e48cf485af0b5c6cf4f1385ae3682788c2d70195356e0518d9e98cf028c6d04af38146032a339caf30ce50b9e17388248c4f03443134bbd87ae292c38e49e798ce2c5a4b9ca3713cd1ae635c89728d9b2ef458d46cb8d9a1b2c6ad47cd98f61f32643cc871625397672e8b1c9c7f1afc71f4efd9dfa2c5a73dc3d31ba135f645e8b1a879f0f3c58d4b899afa2c6a59dce7b16392abe5578b8886670ccc59d494b812a252a5f9c01117e5190e40a864296eb15745ba49e78bfe237c3ed8ab313cd3c361bd84c69e1713e45b54e618eee398274bc82f1d2d0b1e68582c69d2f3a5c1634f0981a22092783cb111b4e19f47454f0595aa0dea716c6410f3e38b2780ce990e39382658782271c113bfe4be8c1a9dfb249c08e8d729df729245f84ef988822ca451f888a9953034c6544ef787aa23ec1e44ef597523902779c04f0fad3bae0cf8d8c9dc30c4417c49d59cea275276bca4910b20b3c0db4b878592113c5c34b4f86862d3a766c37f015e370a765c015001a34146f94dd187ae3742764ca491ab53b0e03a836a8f071e0c3db4ebf91b21c7447f8a4b13f513ee58b88b109f50b3655086370eee0b340db84a30842197409183d706d5328604c80950f2e18646504eb78e0a2edc37f48bd87aa05241e24165936222f40b28b249ceb39d44404eb39026274268ac4a510e1141e58886b70f32141a4b9c1b10be225ca3ffcd071a2a2e043ff4eb195fa307a5f9c01517e53aae0d28d0517e7093c5f94425884a365a72fce5f0cbd2f5e589854917ad2ef6364893a8e6721645de8bf083f71ccc0fd8b109d530af420a4ea596362c746b6c3391ad936161ea8d849d47094c0d943cf87ce0f3a2c9cb110896164a750c0ed009203a274fc4bb0e593a766aa8e9b8dba3a5274bce031a1538265878e971c12037a74cc3e507d62c9a6c2c3391b0932be657867298631fd45248c309ccf02fc7334b85962e1fd45c24e7b88560ccc20c4841907e21045c08e7a96872d0c5874de3932e2c5a64dcdcb1bc636d25bbca4916ed188617386208e571cac3dd472d932e16e2395cb191935145e44988910e5a145c3954e9780a60c8406f4e959aba3422384cdd31a151c0e38187090d153a3e589879f09d93a3658a88af09cd3a2e6da8dca9d1303f467c4e8792c21c32740ce6f1a1f17846874e7f92662c52650c637194133ae27c858a874312c41d04c77870a33ac0db42cb8fd631cc63b82ca838332b408a81c09cf339b44e94ca594960fdc4ff87eb1202329273ac0db11151c7e0db803d0a161c7a6a4cd49163939c61f98e708f7b13d43de4e7188920b7a662ccc5036d386631e8e188777129432d424b84960eea3dec5bb124e)))) (q (q (ReplayFast.packedGroup 6 0xc6257ccaf91bd938f625d85e318510ad615a809915f138263ed8a371ba937ae5c48b1c97af18dc5eb4ddd8a7a1e7c2ddc5090b763a7a28bc51708e136ee30286729a3b147c3994c058c1e1a644ff815b0cc52be66c98c791d120c62512c2e71d3923c678986d08e7722bc39d48b797ea31f43c1c86117be2f9c799887b1e8a3d6c45b462b93ba2fd436e85e107423404683862a8e772b4c39d428b9b7e0a2a3aac8af1be11c5e74d87168e771fd44c68e448c5731e44788bde8b1f2c5c457885c8a0f178460244ad8bc2361a1d0cf2f0c55076658e81d9162a2c6c2568b1713220ce440980790a0e0e843fa855506962b9c5718777115e131478c873909c6122446c8ad5191e04bc1eb8925124229242078ef91bd605143ab873b0b1e1e0a283c07906722c5c4c88b110d6e1e646dd881318de25a43fa85071a3a38f2256cb1d095a2c6c58b87f503b2263458a881308560ce45b984e31bba0bc45248e08895b2c6c256873982922e22256cb1b03b22c5c4c68b15067222bc63780790eee2c443fa8ad31c8a1ce435b84ad0e621e6c3c7875516221adc56987310f1e1e6c4578ae30eae28923aac34b04ae1d54512cc950b4512b640989690fea263457c839f1c7a279406b84ad13c218ec61687cb144932562078c2394620b6a5cccb0f01422e6260fc7f519292ee660f8bb8916f229c45b462b9e6618aa37fc85b13ba2f9c37f48b7916e24da0ecc1d9162e2c6c58a807912c91cfe487873e83b307646118b1483b3076458e440f9b8a17e42078c2c83b33dbc58d8b0f01422c5c6b681d9089e303c7b9cc6b1ee5076658b8a490fea076421c4f7385720aec58780a10722376402680b50fad3dbe58b8d17162e2c545888b1d161e028458d8c6f067223647b682e51ede39d62278c0f05ea0aec15c8e7515d53dbe5888b17162a2c747b5cc6f161e028458d833911b23db417287f5187a114a45bcb330d650b961eb87f5144e22dc2278c0f18da0c541728da3128d22de3fa8e1515a6309417088b71ed53db63918b169ed725fc17b4e75961e02842618511167a209c05a81e11bb138f662189e51c7a39d2315cf2f1dd22a4459986b3126e18ac7b4c87b1eba3d9e23b8f3e9ecb3ccc7744f5f9cde1784421432b9dc60caa43cc80b10f13d765c988789dd32e4c7a54ed59daa3ba2432ced310c92bce57988309e233c444184f4f905220c27a6caf3105d3d06788882e9e7b20a441748a79f1a229a407cf8d101d1ace7c686b29d573aac58e41c1833607021cac92107293cee7108b1a83c7078c58b4e339c662c4a5b0c62716c1346e68d8b1a870f02341c3428187ae0a0279cce2f16353ade75b8b1295e32bc458d486990d22c4a0f1c997191d07560f181d508313cb64c283111c9d36fe72d8dbe9e53265c21c4e8d815e038a607c98d181d38ee4098b529a472c445698d1d1c752be64c6881315f12a5e7978f8d1d763b547738bf517262a5c7998d229c6f2c641b64e0587a60f5c6fc4d4d9cb639bc2f08d4c9bf325a47024dbf9cc63a024b7cae312dd175e67085d719bd35f67378c9b9abe326a687ce651a1d33566df81fb1b79326e2f08d4a98272c6c1f783311af91a966818dd30d492abe25a8ce692df25bc5574b8d9ba631e2274c50509d237e257acc6719361c224d5c0db01a6211a37fcbf51f1a26aa344c9691d1919fe5a08b8683b32c7458d833903b223641eb83d51c3107660ec8541162a2c6c19c8453162e25f459687cb19aa39ec71b44539636204441388d911ee17c41eb83d515e907660ec8b110d6e2c544be8c130d122c5c68e8ad312b62c74473897d036e1f4c58d8e7b08a5076658e84bb16362c544be8c13097a19fc0d086bf0d8224cc58780a106722c5c4be84f916d603cc3eb84cd089e130c647841906f62e3415e8c5907be131c5c48e0d0f9617e40ec467f8d121de433f86fe9abb39640db47ff8ffe3ae20c4cd5d031134765888ad30e6105160a28d1c9ccf292c1fb888a9a9336a47338b10997b2c741a28d488327064c65e4be1962a25f458c8be115b93c961bc87cb1be134e66838d389bbb130c6474447888e0c946ee4f239cc631ea755ceab1799399e6818e6699d7340c27f41d991ee076263dcf1718f530fe07e827c982703540698cea93e315cc4f84ab79aaa3c8413e8b608cef1a7433b45ed962236a427e85ec886310c458b8b130a92304a218cb1d06722c4c0a8814d0c762c544098a49162e22bc4c687f5111a2adc58884310d320b3c307874b187d10c61c2812f086130fe2188c2d02b630fa78ccb1512b22b542184ab7962e2adc56989d28dcb1b9437388089b3313f46cc4e679b62397627e8c4c9c9b29242034e23915e131a609c34b16292c7e51b8c1315422c7c0db4ce39626155467146cd9636004c007814b0d99387e1798eee9bf73c1c6c98e029b072c6c1fb8e2699d71de46754d7f84ee13b268dc3d5029a2bc2684cc5315e133b631b8ab6994f1ddc6fd4c95962e265c70f464f9cca193a42ec85d162d2dd61ea8c8a96872c3c25d8b75168531ee6a58f1917d72e0473b4b99961e0c845bc46c58f3e18dc3624b618dba340a5a5c2db0f812ce651b83ba93e30cc45b049b393fe354c65348f1992a3b3a434c6b7169521764c689d490ab2b542258a068f7313fc355cc4d1e2a1a8e27e8f28831334240c486268b27) (q (ReplayFast.packedGroup 6 0x13fc63c8d471d723b3c19a8c7d074221ec19588a7100624dc18586b301ee2ee20aec93b02ba19a2153ccb505ce364c6ad8a251c06374c6858e971e7e1b746658b0f1d5e2c547978d9b1aaa3bbc2c78d410c421ee442084c10c562c446d382b51cca2c5c7628c7b0cf627745fa8c7d0ca62c5458d8b130c562c443cb8b170cf6364c65a8a251b36374c36e8d550b1e350431087b905ce356c7018d0b1d5e332c5878da7056a399463d8ec50c323a5c42084c11dde3cfc58e833908563cbc1e98f611d7e1bfc26787f5054d194e6a38eb91d9e3d843c1462b9d5e32d41738d931ab628947018dd31a163a5c6cd86dd1aaa163c6a086210f7221042608eef1e7e332c58a8f2f162e3b1433d885b0ca62c7458d833909c62b5458b8b15033e1ac402b8b130c6e0f4c31587971b163afc5258291059e21fc612462b9e5e3bbc7578cb505ce364c6ad8a251c06374c6858e971b361b746aa858f1a8218843dc884109822c5458b867b1d8a216c27e8f3f199636a42f68e6518f63d8444c862b0dfd194e72d8e631e463d8444c86ff1d723d447a98d4714462884722462b9d723d447a9862b168d163e58d8b130c6e2c7419c8b1516ea39a458c858f16221e5c30c86930ca630fc6ea46a391f624ea315ca2114462cd22f9c1811949169e0de86850f1a395228fc5a71dad13fe6aa8cde87133cbc7578c9b1d7221947678be71daa2fd41d08bdf17c50ad66c98cb50c42340415a405796262c5402b83891c11106e0b289010c550e2658a8b170712015c20d8e1319da0e1410486370efa190c4be8b390be62db41bc89c517050e261c48b1b00ae2c5c20d8d43163a13fc6fb438980ae2c5c20d8b1d1636350c1a281a3034a389c1ee851f15e205340d0845f0f2e1df427f8eb7053e2d4c1c4828517f118ae6a18797021e1b2c23f45399b2632d45128d9b1b620b9c6ad8e031b1234dc0808cae8837106c58e8b1b1622112c27144ff87ba342220dcb15162e015c5888b1b083613fc3be854912da1fd452486a315c62b9c29c862b16391a8e58a8b1700ae2c745888b1b083613fc3be898d12da15243fa8a49199e260429c862b89c6273442a450398a62e2220dcb15162e19ec7628e6f1b2632d45128d9b05ce356c7018c911b5236c458884fd0dba355420d84ff96362c442c7441b9a82188468087891abe3d341918f5f095a216c7778eaf1afa3d8444c8eb91a1e2e321bbca5b1ab90336066850280af18dc58a8b170cf62c742158e6f1b2632d45128d9b05ce356c7018f4d1aaa2c6c19c80571cb617844be883b10863d8420d87970412117c76284ff0902369c6d8862b163a0ce42158c7507aa0dda315cd410dba1df467686211a021a8c6318d8710b618ac72d8e6f18c6355465a86211b2628947978d9b03423adc59b8dd31dde332c3dc8be71b7e141c54b8a4913f62be2315c6b11cda18ac3cb809501323b5a315c38513a635cc28589e5104e21b443583fe89ff3b1422f85e11cde32d41738d931ab628947018f4d1cb620ec4218b1512fa2c7419c867b0856366c6aa8f3f1492186456987f516ee24144fd8e4305a6332c0b082a7080e26cc0db8eef18ea1f4c6a08e7b0dba2794310837110da13fc61c86a3057a3aa46318b730356361c6d38dd31b7a18aa20dcb15162e2c6c02b8f610bc239bc65a82e71b26356c5128e031e9a396c41d8843163a0ce433d8d9b1aaa2c446d48c9109fa138c2408db118c63b1456a8eaf1b0e29243fa8d4d10b6106c2c7cb1d067210ac5b983d518a614aa20dcd410dba1df425286211a0230143c48dbf1d72226477788130b1d0dde58e871d0a560ddc629841a854f2b4c58e8da3057a3aa45b981a11cb1015e65a8d93144a2c5458b8b1b163a015c762889b1b360ce42408da71b6230fc36e8d551a8218846808ced0efa117c21587970cf6292439982a718d215244c688af1b3a39e2634ce6f1b260b9c6ad8a251c06366c58e83390902369c6d88d550c421a8c6af8f4d06463d7c256885b1ec23cbc7778be71d5e35f44ee8bf507422ddc5ef8ccb1d9e374c07f8eb891372c5458b8b1b00ae1e5c30c82d31492390c0b087f515a627f44fd8f3f1ec239bc6c98cb5144a366c1738d5b1c063d346aa8c3f1a821b743be862109fe1a8c1918f5f1136357c6e987b891370e143fa8ad31d8a2c7419c867b1e5e31a458e81a1033e3adc72c8eef1136133c7578daa98d31ac47578d1f15f6168c260889b1dde31a26d5cd8718d3352c37f4c3f963a0ce41e9852b08562fcc6b18c531b550a9e6e98f1480af2c6c58b8b15196a3abc1738d931ab628947018f4d1b3632441918f5f09822c4458e833909021fd452484e315aa067c358842b16e63d847628da91b6213f41e9867b1e5e39bc6aa82b9057614ac6b18d411ba61b743108c4d0bda35f47328e77054e3bbc70f898d0b462e1417884311426248c26183911dae2d3c02b82af0f3e094c0168c68854f216c79f86ff11323d447a98eb91aa60a9a315cf2f10b62f9c72d8e6f189a398c6df8e770a0e1bfc3158c3f07711a8e6c486a31a6d33862e88b9e99bf350436e8e6093d73d4c26789eb1df5273631b877d139a2ce2562c33316360f54684431994922b12080c5d71d1103fe1e983311cde364c687831919c2337c4f8810101fe0eac21984351e0127c61e980f701fa3a8c4f84e458c0a) (ReplayFast.packedGroup 6 0x2c6c58a897d056a13e45898b170ef215243af87590ec23bbc1858b13162e0adc09f85388617163c7b0830a840f03d41038523179a0af42638f051df90ade2e38539056a2c4c58d8b170b4e204415b45c7856a2c54499815d16262c6c19c8b1500f20ad429c8b170c6e126c4be84f90ef21d642a08c8d057a163c1c284c71be20dec3e58a49025e06c443f83fe8b1f1284654857f02060e0229cc2b502ba2c4c58d8b17162a126c4be84f906721de458887970b1e12cc25080f50afe1d84081861914921a5a291cb15070a25f427c8947036e14e4754446391ee06c44138c1c87172c4428587251781057615a8b1316360ce40ae8ca71712314c5e6415d856a2c4c58d8b15093605741c588110b863d8458b84471dde25f427c877908c63b1452485230616128425980f50afe37bc59681031c35118e40885c3162a2c441048462861732d45128d5512ca332c78e8eaf067217847378e5b05ce18ac05b86050e82194c6d48af3156e23c46d8883b1b12210c260830a8a47204419c877911b21ce41eb8522856f2c544be84f906721de422582b708320f7c410881f165a078470c8d1b19790e2e5898b1716360ad478e838b0fea29242e38679194d171e58b815d0fea29244a5896519962c4c58d8b15088e3bbc15a8f1d093625f475783390bc239bc72d8cb505ce163c76285c70e6e0ad45898b1716362c5424d815d07161fd4524894b067204fc2c74737944a319c7a6862b016e18143a08ab71ec2162441d88430982194c6d48db11b120c2e1858dd3189919e671886739aa631d2329cad30c321e5c38f462b962a0e144be84f9128e06dc15e8d6f1901171e58a86bf1e4a170a1c5cb13056a2c5c1c584890e450e2e58d8b1702ba0e2c2d3cb1512fa0ad427c833908960adc1bd8c2b184222542598a491109163e58a8385086e0de47548e3f0a7310f464045239cf63864596881e888f15241a54437962a13e44be8c2b16221c8c71f82091be21f2c663430b9cde0c2a0aecb15056a2c4c1c5897d09f2396c65a82e702ba0ea615a8b1316360ce449d8c53191a39fa0aecd41126639446e08c6104ee2c3c6658eef18ce0c847a68b171ba634ec58d8f6100f212246368d551d5e3c747628c2b194e1b7443486210c0a340c6d488f1192235243fe815c87172c4415a8b130ef21adc31b87970e0905766e48e631e46351c260815c83f707ec39b42b5805a04067048b14805b00b40808c6f1639040615a802d02020a2e6098b13162a2fdc1eb838b1635040658d82b5005a2b4458b82b516262c54762867b0bc200b403c8e6f1cb632d41738d93054e356c6a08c611c0620ec42184890202318c6c3885b1b36369c6d88b11163a0fbc5878447094a25f43be852708560cc46658f2f1ec23abc6a689dd061a0e2c1eb83cb07a239ec2178e3516321f4c42981231a1a0db47778c3307522fd43398d7507421e24145438b8662236215ac2b5162a2c745898ca30715105e60f8b1687172c44016813f162d0e2619c8b72827f1fd42158b1b067238c45b98b1518b22e2409f430b9b7e0e2215acb1b005a0ad4168cb1d0e710ad658b802d16262c5458e83390fea0ad462c8e31027d0ad60168b151d8a178458980791cde396c65a82e71b260a9c6ad8d4118c2380c41d88431d5e13047b084a512fa2c7419c842b16e61c246d38dd311b2353407e83d71b7e10bc15a815c827f1df44be84a50a4e23645248e0d085e23dc1028167165a04fc4fe42b590a63bba102c97d07ae39ec242865d0fa6306a0aecf2f1e7e3ae40ae41019b26332c3138d9b1b4e36c45888cb505ce356c7018b0f1b1234dc080867281fb364c66586271b3636c45878cb5056a313478a823d040a03f433942b58c4e366c65a8db1189a3c5466a8dba854f356c7a6415d9d9e2f8c69f88b6805b00b458d8b1d067210ac58a8057162618dc29e879f0efa392c2528e2b189236741568bcd08320af456a8cc30d320b440ae8bcf090901fe0d0819f16fd00b6016848916220a9c58a897d16362c7419c8057162618dc3be8797056a152421b8eb71b3a0ab4291815d00fe0f5c2e342b5805a12245888b130f2e1df431b8dd31d5e32d41738d931ab628947018f4d19962c3c6d3853906460a9c72d8dc90982366c6d88b1b00ae0fb436e8b1d067210ac58a8f2f1aaa3bbc58b8ec50cf6216c5f3830b05760ae477b8d4109fe0ad478a8e651a8e3c8c75c89dd1d9e2fd45ef832b9ec20e82185c417191a3672153c02d01ef201402b402d8dba332c58d8b1d067210ac7578b151b2632d45898dd30c6e1df4153896d0a9203dc58982a70a921df431b8b1b163a0ce42158b1507a60c2c58d82a700ae2c7419c8b1508562dcc5af843109c6067c1e98b130a921df4587832105e60e4408c8b4f04a6373c0e881c9005a2ea2185cb110f2e2f5c30c8d9d15c61c7458b86b11cda3afc52582cf0d2611f4612869f07360e2c2528efe81ef129421b8b951a2a0ab47b0830b1ec2364c36e8b1d067210ac27e819f09c62dcc58b8ec50cf6057407b8da903a6373c2d3811907ae14ac218839086172c446d3879717ae18647198d9d17da2b8c5738523179a10640ae8b171d8a01fc15e8ad50cf628c407b8cd50cf2261c61240f79a820b9c6ad8a251d2e380c6858e5b1b92130442d8f3f1e5e366c6aa8db1189a398c79189dd061a))) (q (q (ReplayFast.packedGroup 6 0x334c5898637194e362c24a8a4b13a220ac4168837098d05d6329859d0cf1018603089171621018658d8b17067206440d08b1518ca2c4c0ec863712d20184587879f132205d42818ca71c96203a0bacb1300c22c3c0c88b15067231941c481930342394c58989910c6e338c5738ae312d22f2c0ff87cb07fa13ec37283df098624840ba82ad0d9a1cfc0ae41938aa6170a0c8c06116262c3c3cf8555180501860308b1682eb30b423c893f056901865898637162607640c9817500c20f5419c8b15115e028419085031c4e0c040d483e7060e2dcc64e8223098a0642030c7f510262634524888b112622445898b1516ae12cc39c83390a0635bc410860f1a520b4c0b0815f00c22c4c55f841308821dec75b406193fe01845718b4b1df101863fa8813131a2924445889316262c545ab84b30e720ce45c48c53056235bc75b806110421dec22082db079a2afc50e41a9845639c20bacb1303b218dc0c987771d6e06a439c8b15194e0c8405081fd176e2b8c4aa820f0f96321c2a98b1512d22c4c35f86c10a3a1ddc31b8ca7092e23d424e875510420e1425e8aab0dce1f5c21f82a902ea03cc41987ac83fb2c544578969162618dc3bb8eb70d7e329c70b82570ab21f2c0fe420f962a22bc4b481fd98b61d5464a84210d3a392437080d50f6d06a658986370eee3adc0d08ca706f5064e58b883903262c4c3cf82af03230ce4338832101422e6410c85031c4e2e6c6b08b7307ce0c1c0d4841f193a05745a0820f049606cc0fe819090732c544578b130f421e443bb8bc710722b8c64a8bb70f3e25a40c982af064225541ec84c3164203cc7854839962a22bc58987a10f221ddc5e38257192a316c3e5879f03260abc19080a112d22c4c2a484f919822dac48180f31071223664d8b811a951a06186888c8ce30fcc65f4193962e2c4c3c88a490fea2d5c3408813131a11c444888930ce2064c19c84b30f422c544b488af19d2131c6538be116e91bfe72d8898832725bc0c98c2e8ce32c4c5628813131a1fd4238889311222d5c33886ff14921e445e38ca70eee30b42f888c513aa064c5718257162922667918a7d13ba33ec5fa8ecf1131226e58d833918a62d7a44ccbdf1131223643a83351119166e58d834f0b351ce6573873891330cdc68988790f99223663e87cd8b4e194c3e4c6b3126d131658985550f3e18dc3bb8e8f1c96104c38e84c51986292c05e86c48e4f1bfc47587cc8e4302dc29141a98352020c74645df99de06dc4f2897b0a291256227898d1dc10e2e58a86b71492186456987f515d61254691838b12961c8439384710e3e33bc4c489951222285467485df098d0dee4c68e4d012a0dea23fc7c91635043e524810f08fd21564c68cb286f72c5445789691aca0dea3fecda916221ff472e482190422c523aac75516290ea643f83a890a721fc482483789461a744e482609047353c355426189460982410c9691c45203e53d8ad51e190dee1bd84c68f2b263440989690e761fd4524888d13c911ee3ca847a8fff29242f189e68ffb3c846aa8d410dba353c67947c986722d7a184c96d06111ba65898549189e1ba456d40cd97a603340d8478385ae3d023a0c1891e251aae67586aa8e73263c6674737962a248c3e4472b9b522c4427e8af28e4b2c3c4cb8b428dff263461843098a8e0c2235ace6f19fa1ad2327c64f0ffd1ae635c8b1486f7349c1bd46b986ce0e14395459d88ee3cfc53545998b3a16622f1c5e317420b3a2ccc59907b11ad62f08d388d4b2a8470e81b6840f2f4c10346a3906e24e434bc97f05fd06267908f0903111a367ad880e8cf33d6c47c46539eb223e22e3ce651e2d169e7b088a68b1f361c42d453b9b0e218229cc43d13c638da291c6b70ca50e261c48b1c870f02441c344819d2e3d7a21bc8af18d90ea643e868a840f081c0d843a199621eea185c4b311050c2624c892e856b1a6c34f86b4827f04fc58e819f162e0ad45898723163a2c5c15a8f1d16360ce41848b131ec23cbc5888b150412126c33d84f912fa3abc33e8cb505ce369c5798779027e068472d83a11dde1fd45698797149218641c58d2309020c2458b82b5027e06845898b110f2e348c569838b0c3e186452487f507423bbc58e8f611e3a3cbc58a8209093619ec27c897d1d5e19f465a82e71b4e2bcc2f08e6f1cb60ea46e98a25061634ec57a8437099e0e140db88431a9a22c43e98c810f7e130476286ed0dfe148c5d744819e3e18dc6338dfb15ea20ec6e48d4d098214e4408848110461ae41858ed71d8a27ac1c287bf0a461bfa29cc94b13c9148e4f68f3e8903209c46c83d71c310ea658d873887430ad458985491cfd0c2e15a8b130ef21a32184ccb505ce0c2c6a08c6118ce3d3458a82b5126609dc7288ccb161e1e1c25284f912fa04fc72d8b1d1626370458d8f611dde01e41908b171d8a32346aa8eaf1e3a31b433d82b90dba329c3108f2f185617f45b086050b1220ec3848dc90982216c5f383091de6069a184c62118c22c446d386a50cfa0c247318f2313ba2fd41d08bdf1d9e3ae45c68d3c86172c741d442b796222b4c72c8a4b07ee27ec53088df1949081e309853a827f2c7415a8b13027e359458b8b1b0e46329c78e848114921fd433c415d8d462c6a09fc2b516262c6c58b83390ef22c5427c897d040e171c0ae85391d8a) (ReplayFast.packedGroup 6 0x2b8c58b8389162e2c7400880150ade2c4c7138a4b1b060fb423f8011002a2c742b78b131c4e360c58b8b1512d2292c5738ae30fb6033c0cf847b02162b5420c843d0d1228dc31b82cf060e0e12085c011002a2c742b78b1315c62b9c7138a4b162e360c067819f08f618dc5898b1d00c2115c24b8ae315ce2c543ed83ed115e25a45db875d0ea60adc1cb860f0216251c51b8306872f033c58a83ed115e07fc27d8b150fb632141f688af1496186438189fb14ea104c46f89c1145a329461d839689f70adc30786150db606c436f8c19065a0e140db87eb05a9125e58a88af14963adc3ed8969146e0b3c32a83071bd2254c604447f98ea2dd421586371c6201ac5e68b7303422c443cb861908fd0e264c688130022005458e856f002e0e4414f8ad508562f341c481a11622125c30f44c58022005458e856f002e0e4440988af1c4e292c3fa829f15aa30bc307885c892f1fd428b447f93f6296c72c8cc488f72c743c882b9162a1f6c64288af1aae1a241cb8395145a282c44987c288af2c5445789270b450ade5258c2f0d261fac55040cf962a0fb44b48a4b03fe2c446958ad30f2e186448082b7019e393c5e94413819e1f645e943df8e763b5a1d4ca49161e12ec3cf8e570d890e8658b892113160f621c5cc1115521a0a1bdc07916250c2e34c83808613237c55081b70c1e18ca183c69d13560e02158c9e50132310c0db83d7177a3472154cb17174a0e143fa86191b46115c23d83a9131226542ef4107962e26343fa8b851426147a043c4c30a1614a4590407b92460e14484890d020e0c2a033c06700f6021c59340f781ee06ba12bc6271aaa1b74411424b9ab6380c74d41fd95e63d3433e8d931ab507662158eca827f31d403a8b7481ef0764589402d827e00b40d7825701ed015e19c8bcc805b095c58981af00ae092c016813f03fa166c58d813f050b314c4c1402d962e2c3c4cb84590a1e06bc0168e2d162a04fc58d83dd0b3607f46298391038a34d45b6424b96262c5c0d7802d1c262c5431b81fd057a092c4e389cb1386302c56b89270d49092e58b8b15035e00b452487f516362f741c28e31041e281c27a89d713b21ec20fecb17035e00b46a18b11163635b20d7cb1d162604fc58d81fd068a0a1431b824b162e362c1be8393071a122459d842b191206840d78797021e37d2142cb1b03fa0d145ff813e83fb2c745898b1b027e095c1e9833911fe29241258b1509f2086413b8b170fea38c421581fd0d6e350c30c879713f6390c34981610e3e0e1451081811bea06bc7548375074107f62158b1b162e38c409f83d3067223fc0fe8a490ef22c5427c87f51622067c1c48ea90a06379c6538efd0c56252c4168cba84970864587853d16250866589821883fb2c4c58e8b1b043232342818b1d05522c6c09f8219191a0ae412583390c6e2c546888b0f064209dc6368cb107a613e43bc8b1710d22c440fe809b012a1ae45af80551bca013c67087d683fb07f41548b1d04962c5431b8d11161e0c8410c827705f231b46588b1b06722c5427c8779162e04fc65382851856251c1668cbb107a0f7a10ccb150ef20862154c24b162a152458b88af06121ba43e58cc084971e1c58e813f16362c5c1258b1509f22c4c154809b012a02dc2918b11060e0c84158833908fe39fc13b8c8d0a7a31b465882b90d7201546f2804f0fae17446f34307962e2c54154892704962c4c31b84f90f0e2c74587853d0f3e2cdc3de86a30dc60af459142a9962a0aa4589863709f21e1c58b83071622345c5df8797161e09dc1908cb106f62c5409f8b1b163a092c58b83071a2e2c3c1908b130c6e1e1c5888bbf04ee32c4636879715a618643918d2b09f2148c1c287370f7617cc6c54307962a0aa4589863709f21e1c18383211cfe09dc3ac8cb106f60aa45898e7f163a2c6c3ac82b10c6e2c5c19c8bfd059e18aa1bdc69d19520e02183cb13161e14f449942b196360f4c09f42a9963a095e637813e84971e1c5898bb7162a086627c8c48841f2c5c714419183222c5c587896483233b1458b85e11cde01847778b1303b235546e981910cfa1adc3cb8b150cf607f479782191b4e1c8c788820f1626064410c8b170e46095c58b8b1303b208643918b1503221e5c35b839f15a629243fa8d2b0c3e0e2c4088827120227ec4828385036e21b422b87d30f7e0af44f68e3b11da233c37686eb0bb1083e79f8ad31946083c4ad8ccb1cb6092c3a08d3b1e0e210c6858c630b1e2f9c43a85a7126e1acc3298c7d17ea27746a68eae843307f458b8191162612245698a490fea086465386728433064458b8b1303b2086412bc0950e4108665248b170c320ce43cb862b0431092e52486190f2e133c10cc4b30899083e58b87f515a60ce4050849507a635ec70a8ebf057a30220fecb171e3906460308b150322083c5888339094a25f47528d8508de314c70641919622064415e8ea483233b1458b8b150cf617847378b1303b207f44b28ccb1e12374c79082c7108601847578a351aaa23c468587fd1afa27747778bf5066e329c3fa8a491e7e028410c8eaf162e19ec76285e11cde01847778ab30a5e064437f42199e5e31f47b485a7126e1acc33c8a6b17be3b3c67d8a7d1cb63b8424a8e31181a284c6b8420f913635ea0fecb110911064e58986371ba61ff46a88cca8323)) (q (ReplayFast.packedGroup 6 0x328c5878b53018600b417780f7033e2c4458a8ca3161e2d4c4678b170fea0ecc61e8487064a02846bc8339053e3b14757867b0bc22c4c03c8e6f0082396c6e98da719963c240fe8d3b108628d466d803f1dde07fc0d88d331e5e2f9c0b28b191cf623620b2cf2f0022364c7848d5b1cde2c5c33d819f1b4e06940d1833908563b142ba8bf91a8237843138dfb12d6342c6a689dd17ea31f443d8457189a36f410181ab07960daa061c0c31bb1042e58b87f5008200fc01687db02ca328c0d88b0f187a028422783b319620ae44d28dd8808300b41778b1300822c3c58a80790216067c0d7cca31621010601685c9008100fe01681af161e02841778815007e0a0458a803f038a0e442238815005a34bc0858934850326f458a8f2d05f6113c5c88b16808335ec6928447098900fe0e2802d01ee10ac19c82810422052463a83d51aee0484149803f1a0a0102140c5e101ee06bc0668e6f1b26332c7848d5b1e7a374c6378e5b1a76210c79781c505de3bbc6a086271c06342c14082bb084a0ae41c88b151d5e2c5c7628dd7026235343fa867b146a2c446d38f3f13ba368c5f3896b17ea1422140cdd301ee364c0d78ccb1e12356c6a086271c06342c2f08b0f019a39bc79e8c6f1cb634ec4218339005a336c40a80a1038a0bbc7778d790686015c6b6829f034a2c446d38b15090e23645a9896b162e3b14757844f064a0f2c51388cf0fea19ec51a8e1504060a042678c4d17f2378444c450998fa3da422b84fb189a3ac432941af896e2c4a0c9c0f70325064658d8191035d13ee3e485a6855327ec1544207840e2c5a270c92d163510de21b8b1c898b042c0164497845619c2241c0f70ff911fe0cf8cd886870d0c46b41fd83fa1caa158c425162e0ce45898ced0562142c4938d7315a511ee2598ca088af3cbc63e8e5b0bc229f467d83cf14d61a3449b86790d65111e0d18390884b0af458e441799462c5202bc0571639104e1528d5b0da2380c20b84248217042c209841588562c72209cb1d0832105458b842d0826292c6c54413963a2c5458b82bb05720af456a8b130c6e358c20987f509c21ecc50984b3124624941c289211542183c4ff8a1702b630b4637877f18bd10b64cb85790929104e58a82bd15aa2c4c2258f3916221ccc67689d2879f0f3c58b43a1962e14241d043db8c9e2ddc2f643cf9d8a19ec67b43b3889e2634243406180c206ba067c0cf161d0e5e42a8b1687131df41dd42ef962e3acc58e82ef06722f346b68b171c622c4c15b85a3019a2c5458887f5131a204c1a5892512422b8c5738ef90ee61e3c31b8d9c85df2c7458982b700ce232c62c8b17162a263422a881306962b9c79c87f506721364718852b1656399c2d18a131c0a22444498925184e1294235848313fd0b465878cd918b90ade2a48b1285232c5449185e6840f30d458a41d983360eca0e0cf2f091233c479f868082bb1a7434c8c24819f03b45b240cd86f62c52033cb13163a0e5c0308067161e1e7c2aa81d90a060ce45e6863703420bb4067815c80cf2c54223843d08f603340e0863700cd07061cb8b1d00c20844588819f03820e5c58b80a108fd07061c88e3903821062033cb1d019a2c5c1ed85130a220b443cb839700c20bbc1c482b905e211ec20987db088e10f405084c300ce186425e853f052238e47344067880e039406e83911c72341407881e1022a1064393852d079e019a066c47b0826111c1cb8b1d0142115c1ed84c305a236b40668c41068a0d341a7856f1b9a00e425e8a490c6e081c52484bd155a2c742168b1715aa2f744c689611c021fd42d18883114201ec44042079ab22c4203dce0700f503361cb8b1d07b6130c0508dad088e10f46ab8b730bba389458880cd163a0e5c0d1847b014207fc6828dcd007212f45958e0b162d033606689010fc503361688b110f2e2c7423d84130fb603345888093011e104c10340cd8ab20bb44a6895d019e0adc7138e0d1ac607145258949019a33fa23dc44708260e5c21e8b1d01420f6c261863b029a314c6d688fb0ade07fc0678b731c4a2c4432286570aae081e10388ea8827111c21e8397163a01841ea81d9067223fc5ba8b191bd6053462988fb1d562dcc71280cf162225a43cb86451d6e257c3248412888f2c745c48447072e2c74030833916ea2c640ec8457029a314c47d8341019e068423d8808888f2c7422380cf072e0f6c26180a1092e36b447d8b88892f0e5c22b8b1d088e25344ae87db0142314c58b88090aee36042958e3908ff391c01c4447962e111a23dc5490af61bca22bcc651629104e32a8848880f0534053803887b73cac7188b1687130f6c10942b7819e3412149c3d502423b0c517410b86722c72043c385161e274c6b9844f010d033e1cb8011002a2c742b78b131c4e292c5db81ff019e0f745f988ff02160fb458b8389033e2c54457898d0fea25b41498b1900d60a7c6ab8ad5025e323c15b854b185e248c084860f0c2a06dc60c81b085270a4c00b8011002a2fea1cbc02d16390e260088015163a15bc7138bf302160fb458b8d431621042e58b8b1d05722c540088015163a15bc7138a4b053e2b544c688af0216004400a8b1d0ade389c52583dd11fe22b414f8ad517e607fc262844b1622190c3cb8bd314b5042e203810a856f2b5458e810b924e3a1a067cb1315ce) (ReplayFast.packedGroup 6 0x10401c87f51b2635540cf82d7098a396c4b28b0f199602847908e031a1635344ee80871dde22bc5ab898d102612f42388637111e38c46b682f1020d021e58b8b150cf63abc7628dd31b2600e46aa87831a7617844218a3519963c840168a490fea015c5898bf5066e3a9421281a5079e33ec53e803f0f2e18645698067085612244fd86931dd607540a28086834b0cac297887909f6194c1a08d1282bb2c5c718890f1822178c66e410f8fb6261404a809913560a3203fc07f09aa043c5878321005a028402b8b9907e60f9c295801d07a235b427182d1009e0e440898ccd0366077c5cd410f89aa01fc58a8a4b07ee2c4c3cf8b170c6e38c43588e4b1c79030e35f8777194e2c540508321196210dc2638df10dce1f2c21f849d19cd01fe0cf8057962e2c445698b110c322c540878b17162600b431b80c30a26345c33b807f0e2a0ce421586b100ae39ac0fd852d02320e440e28da5132e0ff2061cb110186043c58a8b13162e2c3c01680a1064210dc31b86190f2e057408780c3162618dc588879710a505760ae82d2821f2c541bd80c3962a2c4c5888797005a00e452480c3098a068431b8b170fea2c44569842d0f6a328c58789fb14b6273c1cb84251af5030e58b8b150cf63abc76280391aaa2c446518ccb0e8201046c98dd31e42120451a8f090496342c52487f515a62c4c30c8e6f0f2e396c0d28d4d0bc2070477789dd1e5e0c345fa8067120a27ec25c80c300722c5458b88b110220aa2061cbd314b639641bb839f070a1f4c65c8c751a82095c53e8cfb079e0caa033c6371625007658b823d162600e458a842b0c6e1fd45248e31056200746288b110f2e186476b83771b4622c4365401d8562374c06180411b2600e46aa82d7021e0ce409f8d41054a3a747018d0b1cde0a4c66582571abe353c24086dd003a00846788f2f00ce2f8c2f0823d1e7e0a0400e8021021e33c479780671dde2f8c2f08dd3018601046c980391aaa0b5c19c813f1a820a9474e8e031a1639bc1498ccb04ae357c2408eaf1afa14ec5f38875162a067c76284c513ba2fd422b42819622369c5cb8d0118f20a02158cdd3018601046c980391aaa0b5c0878339027e35041528e9d1c06342c73782931996095c6af8d4f09021b7400e802119e23cbc0338be30bc22c4c0b28b110bda122479f8280852700e458986370f3e0a4c25d8b130f3e0c62149ce4b047a2c4c6ee81b6818710ac06141278fae351407240c3821e0ce41498039162618dc158834300720ac458980c30d322e9a061c2c5056200b403389bd057210946928b15064202846588c7100720ce45898637047a030c589879f060d030e252877d018a02ec06087d7052e013c5e78391034e10bc65d81e1024e06dc061846286872c4c588830b8f2e2412162cb15056200e419c8b130c6e08f4587879f058a2dcc212830b060f265c10342c596262c3c588853d12a10ac625e810f067200e40168067097621cc4318b15161e028469289bd064231c462b8cb106260ac44f08b111632125c3eb83af01de0dcc23f8aa6851b1f6c1468b1f1542128c183877f0ee6134c3d088a9058a22ac55489250d050d062448f3e85df18dc3bb8b1e840f392c63b410f820200e4589810f007229243fa802d020210b458a8067047a2c4c6928b0f040e22c42c986c4821f13140d0819f1622350c3cb8637021d081e5248b0f132e1e7c25d8e2d182e215c39241c1949234ac20d406785de2c4c31b8b15047a0d04589802d00c2067c31b8067162a22bc66d83390856136402b8c9f1c62138c38e82bb05e211241e5843101ee07840ec81c903a21ffc69640679496019c0168b15115e08f458980790c6e0a5c14a83a901420646718810680cf2c4c1778637162a08f41a087f51d8a00745f18eaf00c2364c0338d41054a356c6e982ef1d3a120451a8e031a1626347378b15115e0adc2f080211626067c2628e5b1a9a064440989690696277401f888b15c629f4449889119f63b3c0e08c85146e081c62f8df886832c443cb83de853f3b3c34042819dde1ad429d8be710ea13ec0f1c65318fa2fd40d5cec513b906965898b1d162e06463cb8a490c6e2c6c3ca8039059d0596524847a821706e45b881c281ef0e441a040c3965a13a2020c191163900fe5888da91b3100e602085e1005a0bbc7778dd301ee2c4c58b87f50856336c19c8e310186015c20c82bb084a316415c8b151d5e01e401c833901862c5c02b8c591c6200b420b8b0f007e07841c88b2b028e059201fc0c300ae2c5c58a8b130082316401f8455021500e65888da909fa375c628847f0892029c79f845516560fa401c8b170fea089c02681a50cfd00e65878cc91bc613cc7948a71124612f425881b70e7a133c0a284a900723b1458b867b1cde396c6c98f4f1a76210c51a8d410826342c6a689dd17ea219c313896b189a21d472f85fb08ad069658b87f51e5216940f1410b92fa0824252848e81872c5c07b8e3106721fd476280411cb6178401682ef1dde374c5898d930346067c0d28b111b4e2c5403c867b194639bc5878ccb1e1207f47578d3b108628d4061842518b20ae41c88da308aa2cac0a38d410c4e104c4b58d0b1a9a27745fa886702ca042c7978f3b1e7e14220b2c455162e1fd458986171e7218f44fe813d0711030e0d2802d05de068c0cf8b11162a))))) (q (q (q (ReplayFast.packedGroup 6 0xa6e14d8b1085df2af45618b2885d7204421d4287947a0a1c5c783be85a305fc0db42cd962e246c5f48914858f2c5c52487f5158e092c1488a09122a15fc085818d831a06da143ca3d050d0b1612581de8563196c33386588553191c32882d2820f10a417c8985162a16042bf8541020e06c41cf88110f96213a14fcb110d9e2b24389429d84aa116a14dc6cf04f50a4e46885410db21392148c97d16290a3621482c905f214f44c28580850f0cc41e14281836e0e7c3f3888882e3244c0b8891884f72c44565871284e7078436385f10bd109c65518a8484df2c5c56388b3122509ae31a823e849726e44dd81b08487128c44a884c84830c4417b8390847f18544dd85e884772b1c58b423787f20f1a103c29b053a06ca0fdcb090c010796585826a83bf2b1c3fa89fc83bb22cc58b400b8ff22c5a004c00b160a00220eac00b160600220e4c00b15fe00220e0ca5700150696529800a8327269c00540078ff6001a0c8c631000d057631480068273189400341278c46001a087c535000d042e2998006820f14c4003400389ba000a067c4d70005033626480068003000c23a80008187000c23980008117119c004408988c20022002c27b0009021e139800480ff09c4002407984de0012037c243000101b6120800080d308fc000406584760002030c2370011017609c800480b7022c00240598112001202bc06f000101560368000808301a4000403980ca0002016c05d000900ae02d800480530164002402780520002012c0270001008e0128000803f00140118006803b001400f80068037001400d80068033001400c8006802b2c7458d8339002a015c58a8b1700fe18ec01680390fea259458780a1003a3bbc6328813131a2d5c20a847116e612f444782f10321007658b8015162a19ec76280570082067c2628eaf1ba6364c01c8d5505ae25946658f211c06342c6a689dd1cde396c04340158856041c58a84250056033458b807f0c76015c589802d003a329c3bb8079002a041c58a8b17005601840668b13003a329c03c83850672109403f863b005a25fc4ba897b18e22c3c3cf80550f3e1ddc6538b15162e02dc66982071556266c60884791afe1b9c616405599862b5455f8acf083211e40d080cf070100562638df1002a2eac5588aab0fa61f2c5cc89470f3e0e84103899b08f230b41c085f1155d005602a8079077200ac03080cd1626007465383391e5e2c5c0838b150cf63abc2128d551a820a9436e8e95002a3bbc7628dd3005a131c6f88bab16321f4c29c89470d720a1c291823307ae396c38b82c70ae6342c79f8dc9146a2f9c43a84fb0ca631f45fa89dd1e46120c0c98ccb01863322067c599180501e6589802b003a1ddc02a8339020e2c54212801500c2033458b807f0c7600b404a8099106e1a7421082cd07ae28c451d8bcf177a2c641b884e107e61b1458780a118e20c844c283130dee34c47038127097a0e0200ec0551e5e2c5c0838b150cf63abc2128061019a35540158d41054a1b7474a8f13002a3bbc762807f0c76015c00e8dd3162600b46c98e4109c63a5c7018ba903ba07240e88d0b04022e6401f8841146a2f9c03c8cc91a9e17b42e3888d13ba2fd419583cf034a0e145248c3680f302841908ea080ab041c58a84250056005403080cd162e01fc31d8057003a2c4c0168055161e2e646388d25146e043c03c843d15663bd203ccb150fb6261458b807f0c762c4c0168683052228ac343838505de2c7c15680cf0f1a042a02ac0cd16262c5c083842500fe18ec3cf8b1500aa026c05b830680ab2c4c58b802b020e109403f863b019a1e7c7258055162a005402b802d162e10ac7188e41019e330a02acb1519ca35ac1c388eb12e500ae03f8c53020d005600a8057033e2c5403f805502462c5c31d801d162600b419c8e311ada1ac408f812105720e44653890f00561ddc61684210d3e1a6c03c8cc314f6334c1d0899b19d101e6587832119a1005658b806100ae067c58a867b1d5e01fc02a80cd1aaa3bbc762801d1ba600b46c982d700f2015c6b6801500fe048c31d8b1318a6270c1c440799e5e0ce4718842b09c612246b686b102423cfc15c83911a82243c01586dd054a3a5474b8e031a1601e415280cd1aaa1b7474a8d9300ae067c00e8dd3005a00fc12b81d503ca332463883211d9a03a203cc841146a2f9c0e080571ada0ae42448f3f0672067c58b8b150d6238c433d8eaf019a3b1403f863b1ba62c4c016844f06420bac5878cc90f3e29c4725815d099e292c6c58e5b00f1070617c8ee11cb63c8c4ee8bf518fa3da40e08b15019a01fc31d8b130f3e1f347258f511ea6288c61441c1961e3b343eb4015962e38c400a80f78efa2c4a00ac0570912015c0cf807f00aa070400a801101ed070603f8055005a243c0838057162a01fc09180cd162e18ec00e8b13005a1094629842b1dd60b2c6168b1f0d3e1a6c34c8233124e06cc5cc879f040e0e844cd838a834b2c5c02b802d0c9e396c216812e820f35b402b40cf817a17ec1844079854a356c74e8e971c06342c6e48a350dba355412b8d4f1e460f6c4ee829e80c3018402b8b1300fe18ec58b8b1500f235b417882f30576138c016842b1c6222bc0cf801d086203dc0f081d903a22ea43ff80ce80ff0ce458b8b150cf63abc76280571ba62c4c016807f1cde) (q (ReplayFast.packedGroup 6 0xc9e58b87f504dd0c6625283c685e72ba417a42ef838a205425c8490805700ac7ce42eb80563e6a168c39108390b1e54d8a9516510ac64598b1483df2c440f981ee853f0fdc0a483c8853712744244295824614b20f3c1e716210a3673e8e911d262faa143cb110c321e5c14f427b9ea20ec47a9426b8c3a130c38781e684ab2c542ec8be511f908b65418be51515063658785b10aba16d20b9ca9f135e2a3208ecb27044607cc0f6411b83ea046c0e14071833a01c2070cb17123a0384489405d83ce07b402e8542810b25044a281b6806f1aa45944035867e0efa019cb110822102c0f34031942e2ca2013cb130efa009a015cf971f322a9458a402996261e643678768804f2c4c31b853d004b1e7c1c54023806200dc01280230052021401580e5006a0c1c013803301ee079410081c5023a0634146411d804a008c01480850056039410081c50239057e08481b0823b378c15841078fa606da073c111036d00b658d834507da1352015c11d00562c4458b802d0f4e144c0af402d80562c4401686cf162500b60158b11023a2c5c5658025004e00dc01980290046021458780e70f52057c288802d031a041c07b415d96221e9c28686d5054500b65888acb0c1a009c0e2824b005a0dcc3f8817313f900b65888acb0c1a0714007871b02ba0644135802c82e7293426c402d805a1fc40d8415f9622183414d8b12823b00ac0af81c50402122c58887a7162e144c08e415f80562c4404280290402009c0118025038a2c3c07387a9045a28f40c68b1b077e0f0419f8a4d0c322b2450289fd02e606dc58b850b02be09ea116c02b0066009c0148025004600dc04281c5040200d458780e701ee2c4458b87a913320474285839f036e1f9c1908471102214440d88635087e197434d869f16262c4458b87a91332047428886370d9e142c0db87e7073e2b2c23888110362184c09e84d914a22c5c0db87e70ed62b8411688d305e6062c504422d962e06dc3f3891d12560a1a0afc7f106e5047658b8b11023a0ebc195412b876e2c9a08ecb11162e2b2c0b88919122606dc3f6810f06e61c62083cb1108d6057c38d408b8c7a136a016cac704962802015c025004e00cc07b8085006a00a4016802b006e008c0e2811d0402022c5898107031a0b1a083c637090a0b1c58d8b17025629441cb408b84022c3c073822d1626022c1118637071615042ad856116360c9c18e8107031a0f6c242865d08de044409b81b7073e1a6c34f87c7135a0ea419883a50ed60efc5708ae507a2095208ec11d162504ae25d848b0f3e14f40958294858f122c158412b822204ac2dc4255965209545934295866206dc3f38439052a0ef2158cb1705d6143c083411d806200dc08e8319052104760188037006a00cc0138029004a008c0428201038a2c3c0738321064e08b431b877d07161504083818d0a82092c58b8ac70fea292431b877d090a0ac41638a0901c2247446982f30afe062c08e4287962e0bbc0db839f0fce222c48e881112620ea45948ae50ed506361438b1a823b04740db4107962e0bac52487f5158e092c1628a070c2a183c1a0891d01c304a40c640d9962e1fd456382d0810b021401980270052009401180370986036401a8201038a041c04280d9006600d401b8201004e00940e2828d08aa0094011802901b203840138035006607141008031006e02141468b1b050e28f41df833f147628c41838b1309860f1c2df85c107be1054261859705d5105620a8458820f2c441468b1b050e041c3d387a90591041e0838b10882b267c594899305ea2c544618a93061b2a1c5e88a8c851b2c4c1838415162902160428b12820f18641864085804a008c0188037005200d406c828d060e071418c8b0f010a2d243d18107053d10563be846f085e1f4c27a84ef036206dc31e84848827231c46982f487f328345058b2887d318d430a827287bf2b0455d8b28831706040c58846878f1df429e858282d3001c0b48846872f0cc41de434395ca2b043d28af6852727fc5f78a02826f04dc149415f82be057432c4293852606da195cb11162e0d0c369827a82b32b1c1e340d981b20562151c3971621036658b899d01b20a8c22c8b1285e726144b882f685a30d04489429385a2060c42341598066009c01b8b0f010a00d40e2815916360a441ed8b1282b32c3c0428b1b006200dc0198b130efa003458b82931332009c10081c50c6e0cac1798287087e19740ac82c687b72c5c4cc82eb050e11bc100877d0c6e10fc32e815905a20b343fa42d1826e0b42178c6990bd6198a175cb1705e61fd456382f105d50e9612883cb074a0f9420043c78fea244a1dcc61913f90d0e5888b1706822b2c1a143af8c260d021d4c6d90dae06c21d0c24b15050e5e5648464868323441a0438b8ece2f443b64387912628c4425437b821e06da1b9c6d50da606c21a1c71312261b5436987ed03610c663be853d0b010bae18c8b1685630ac409d86370a820bac32e410796221df43ce8b110d9e185c5648611020e1c62146cb130efa0a321a0c8cd03610cae58b8999038a003414983198c2a2b1c3fa81b1119a244a175c66d0cd60bac0d8430d96222b2452487130daa1b4c12581b10fde27f20f2c581176215fa005c1e500150c1e4c2897105f1042e08581b685e72c5c52487f5158e0b14178c8d11225) (ReplayFast.packedGroup 6 0xf222c3c98512da0bda274c38509ea15b2181c4b3026500ae01582eb060512be45984e886e7266c38342e18fb6152a099cc0b1841045608a8132831b2d140c684af175a0dca110c22103e6187426181f0819b32ac2c380d3019a1a3a0a1c96709420b82096c12d02850bbe09082ee883f25f426e40458886107a011c023008909d613a88008b6b286450f8b288b17221c5d1888a8607326464b830287bf0f7c64b42ef887a2a7c1b542b3973a320c177427584ea31fc15944e384ea31fc27142ab84ea0aaa0bdc43d08562a1207dc0fb070a06dc0bd87ba808b011439e446d8a7a2d142c54117822e1d321f4cc8307d211b22d9c4a3036d16c645d853e800f2c540ee800718e62b5a2bfcf451dc615fa2d7c78d071512363cf848c8b5b364c27e8d9b17750f86090821107c1169e5e88b1285fb0c8405082fc8303140426180dc800f001c0c08b7c846f0f5c11b45a5962a0be417a897f0a9e139a2cec3dd0e69166615687b088cb2c443d384648b032c4c36186f28aff2f6c79943c9962a13e41e442b3980e0aca1e4cb151546152a1cbc6c907a60f220ebc3d5072d04d609a83a2839b075c0e68684882b0f5c2528acc867f2a8c4598a8685df398c73e828d107e3a9c20a8ebd10b63b4c5f38ee710ea2fd4177833e84e322ec138457b95d2231c54145778cf63b1a274ca9f09d100b658d855716ce00b2063c575052901de03b80c68a3f2ba428f457583f207cc59345058a0a1f922b0cb1103ea04b45aa455d91d21c02126c5cf04990d9e2e685d3099d0d2622b89de8337284458a88df09ea0d9a030c1bb00c206f2099c19b069204ca2adc1bb0ab32dbc0dc426394960fb4502424584c609122abc3450b890ff658b88cd07f9154e3fb8b168a9f234c58b454392d222ec4b1434781260d1a0c6c097031905ae108816a830f061c58944a79192129a13dc49d04f50ec61d88b12814f22e405340e3961e0204071453f95462a2229dc6c3150914e65638a868a6f15243cb86cf08b914d64598ac7092114ce25d868a8a332c5c45a850f07b1139658b88b315961c32218c60708fd07ae0f58b1086b710c41ad437b92da258a1a3c37903210bbe597834682172c4406a8127021505ce563817284f718e4177412b9ea23d4c13d812a853b049c3e8837b0a01065e12584e4832b146414e409f832a065c593409d813a027c0d64531818a03040dd452989861402291ca4b07da2b1c503452187aa0daa28fc6cf15922a3a28cc929162d145e58986c30eee1bca10bc2170375142626180e489f72c4c157822709a20ec227bca4903bd13a64d784e5958e2a3a02cc2c900b203720c1c8511292060c0db44a78a9e119a20dc3d70e690e8656483a087b72c545518adc867f1fcc19f43c78fe6106a1adc4a715da0f1a16cc7f307b50ace159835b14360b62271c35b056617d2155c35b05660aaa20cc7f3083100ae3f9802a87d31fcc1f443eb88a20fac192822b05bd04ce099874c89bb2c540d884dd0f96152a0c6cb0f013212bc0c644dd917e23040d84491953e124226dc4bb1492220226bc6cf15962a0a268c6cf162113265888ac90c321f52014cb130d9e2c4c0148799178a1d8a262c79f0d2901f603e854a87c301dc0fb81c282d7048402183e102d5123658986a70e0a15441d4446d88da0f7c2468fb705c512fe1f683c8892f221c2e5839e81ab16cc06a85ac84cf1fd4504410584ce091207dc10501f615fa20fc41f083912464d78a86891f2c5c5658a9c821f2c5c0878b10862f143c0d8425b962a1f74583825a86070c0c18b448b9ace1ab46b4448988561072042cedb010a3b72093c7d1024e1632241cb1710ee290c16d87b2821f142c386810f0fa111fe2f5872e831f063c1d2447b836e0e143f3891e88eb14440d84473838e06b2235c65b019a1982121ca3704850d1e79b89be867f10641a3846d07be26a206dc0db020a0cfa0c8c4f10e01042e58b8b0f0a261c340b8810b0b6504e60c881390fa911a61b98bad0df90a7e1ea829e88cf143c3804465962218642898ad30b1911763be845c88c7228c44f8b2883d707ac5b181ec88c306c4480827888bb18dc3b7445b94961cd21e1c6d911ee23d41d443b185da2f141d840a793620f0a01dc0a700750f0e3e783c2830f1e4c3b9838a830b06140c381b288b30f4c01a4457936a26dc0d844479d5e3ae221fcf311e8d10de7988f42878f3c9c78183c688633b7c77844279d6a3b4216cc2d91ce504765b884271622108c08e4425889e2682045c1e1136e1b5c045423195b2148210fc231043d097622e825c843b117410e402b8c3600aa20dc80d00550fa630d83e8883320341f444179db23bb220acead1d810b8e7d882e288033ec47da402b9f2a00aa1f4cf9300550bae7c882ea87bf3e3c17543db9ec60f6c7bd862d1ee10f6e2688f84878f0f1c3178f0e878f12fc78d4037924a248401b838480bb01745884071838e020c03843c383fe206c3f787c487832c5454f86828687071c038424d849a24f44d6425984b20d0a11fc1e1047d0efe1f98259063e11a21dec087000a0dba119c4f704661d0c4a1853682e305c458b43b793760fa21c5c38b16250ec63b48b12875f130c5868518874b094420040638402018a1cbc3c3163507b60f68b1083d307a458843738b6e2c3a19fc5af161d0cae56486cf0459))) (q (q (ReplayFast.packedGroup 6 0x2d62014c0891b5e2c5c45983f703a602246d78b1711660fdc0148053044e26f46388321014201e4035825b04ba0b0415f80830072015c074837f017208d40328c4106aa0d5c0dd8ac70d860cfa032c97f11662c645e784d50e3a05241b1836103761ddc3618aa3196e16342d284a315c22b9449289210a4900a67778e5b011236bc58b88b30cf63b147c583f71992034441280a3019601940148c410a76135c6c98da909fa367c4188dd31b6a34ec6e58d0b16623d84198835906a2136479f8f2f1ea205246a08eaf1b2e170a0e9cb0f00a6089c4de832100f2037c035825b010608720e5c819053506e65748b170aaa26442a18819102e0ea458b899111662b1c1168a890496129c47485188053019466480d1104a028c72d80291b520a7c6a08d971b421b446e98d0b166218241fb84d5029e06f40dc8eae837b0c6c62b848700d6243a0b1cb270aea08340df402980ca36bc58b88b30d9e00a42a685510741019666480d1104a028c0658eef1cb6022458b867b1d8a36bc7c583f70b4e3d840328c41194636a426c833106b20d440a48f3f1e5e3d446e98d41158e3abc6cb833f1b421b442d6882f043d01966d78ae515c202242d38cc901a220940518e5b162e2c641fb8bcf09aa1c746e98149029e35046cb8da102c636bc6e98e5b1992034441280a307ee13540a48d411b2e368458080890b4e3bbc58b88b31d8a3e2c18d831f194636a43688d0b16622b1c032833f137226ec60b879f11cd058e243806b1b22243c75781c700ae00e462b81631b5e169c58b836106c6086c0de861b0396074c1df41639b521b446858b31158e06e43bb8aa3067e058c2d2421f90760b720b1c24b124a248424e848502c506e61fb871d06ba3d441b28f2f1ba6396c06888250146032c26a81491a82365c6d0882f1a762c0477780891b5e2c5c459867b1d8a3e2c31480651e7e04d62288229077d019638e835d1ea20f2c1e883651e5e0d8c1b08e5b01a2209405180cb09aa05246a08d971b4220bc69d8bcf0cf6186c2ba85ab00ca3abc3148f3f026a1114553820d03720ab43be897d094a30ac242846c84372b2c459833f0a1a36e42a8824a81132c44367808915d21df42a4876481132c5c6d78b1115961b3c044833f188219245ff8b0f064236bc58b8b1115961b3c459833f18822c6410f83f7161e0c8402980790e3a0f5c58b8b19014226f418a806b1b22010459e821b06fe211c11a84a3196d087e4998277079102263248088843b188c15f421b961e02841fb832100a601e4588861f0aa62bec1cf823510be0dfc28487b481130fdc587832100a601e4044824f17fe0cc419e835506ae1bc419782f909b21674188827f061e36cc14c803900ae002a044c3f7161e0c8402980791b5e2f54034833d06aa0d5c378832f0c960be426c825b029236cc12f803900ae087c0dd80610112086a005c00b03760184136821d0435192e1fb8b0f0642014c03c8b17116626f40508c7100d6096c12e82c1057e01cc0208057167a0dfc6e1464996221e64323c77d0a7a0e2a322cb1716221b3c459844f064203520ebc14903ad18ce3e08b288c6318ec26c462f8c76311a06dcb1907ee1c746c883d700ca036a316c72f11e618ae091837082c714941c240db8532204c44b885081ab2c5c2898ad30e161e640938583184a128c06d80d512ce058c60b46299ec21354159814919ea16b46a08d9682df05bc11c459d82921672312c4a3108d188e12e82c0810f2c3c668807980f2021c14c447f8c1611fa2f3c5e71ea117ce5878151029e06b437885f2872f093c1cb8d8e82172c44289879902150146028803a8c3f014c19088970531186e1e883cb06c615d429646098d861ddc2c6460193722c922d8ca8917de2a12071cb0f01d6038a2c6c765176a1c122c1cb1115a618021a4c6090bde0d22264c4a10b7a160a151cae90b6104962c681250fa904e65888ac90c320a8c26489fb024b049409c461798421f4c56b44018d7a0cfa09cca05157204e40db42e388020b8a275c3dd0513010c14441839456060c27341c3924e13ac591418d812e06320aac1c302aa08e2180c6f10601177627a85dc8a3f2a7c28f41158296045201ec6b7007a1bea308cac71bfd13be277854a8c1b21b434545b997b22bea28fc9af0a3d0086010808100b915fe04d80951841155e2bf8f54820b0ae408244019932100207dc0fb1629120e527887d09050b861708b14886316e458a44158aae2c6a1f1c3d308290d1e046834684371e3410d421387c6084a126c97704990ba631a843083f7048c0fd42dd9bbe376c17482dc8c03185c5bf45f580e61f822e1c5ad0b8516d62da8f528be7020c06e45e98a2206422f3ca191ea50fa65f38ee707d1016e0f3805b0e51178e1d484ae831b2c3c04c818c8bbf237c50343738f560dca2eec9270f7500ae59982d9005508ce119844085130c44144450d8a1a3002269c4b309a5176660a81b08ba7283c3f48a068ba3288c5ae4213861e084a16ecb3105ba0aca2e5ceb91d9d050e4be81428b8f2dbc0f445c5837a2d6c0df45c399ea0aca299c79f0a650bae1758c9685c32a7c17043e997ea21d45c98f491eb22ccc1f44435886a2c9a271c4e30c95050e1cf81428b731f6c54f8a2a8a772a8c29d44639d06118c742449f893e16f43ef45b7863a0c1417c43c99962) (ReplayFast.packedGroup 6 0x3bc3678da90b5a33d40438eae81df059c11640e58efa15042a28167094a25f402f8a8d0eb623a424285fc81ab0fdc38e406f826a09945a0843300dd01e630f80790c0221bc24e83a9034a2a22065cb1107ee075c38e80570d9e002c1eb83d302ce08b403fcacb162d017e125806080af311c19c829f00ae2c3c190862f00a61df402f800b07ee31646468bc90d4e13ec58885f303fe0ea424c8bcf0cea197202bcc4700ae0ce414f862f08561df429e805f03420fdc0a8814f05a20e64540849f179e035202bcc4718b2017c361800b00be01fc065833908562c3c1908b0f00a6053c0a88d6100ae1342065c6d70db2072c58b407f98b2017c4de8b0f150205ca037c0ef01e20dfc08f836b06da0ed4553406d849623b201ec5f90079015e58780a1044e1f5c0cf80df015e02e402b82d080bf0fdc02f84d880cb09941d1405f8016236a02bc1d1037d015645d851e80a32c440cf844303f207b2022ca41184d01063bf806480731ddc2ff866080170414005806f18820144022854f17a20fdc58b8ac70c622a1c6238db300aa01040e98b0f00a60c840bc80dc801701443be8045020a153c5e88ae515c200a41fb8d95179e1c7426a8149029e2c5c5638bff07a21294242865b1b8a048c02f8b0f00a60c843fa87b30a02130c03c806d1b221bc402b803901ba0abc005838b137626e4596400b962e2b1c29a8a87067e10f41b6838300fe002a03cc61f10de259a02fc97d094a191c18c81cf0b2a16440b482cc80a30114082854f1ec22ba47778bd107ee0144620806f004e2c3c0298321014231c462b831106263abc72d83311e7e311c5c581491b662c5c7628dd31a82010402b8039158e037c072833f150e089c112822f02da03ac07680b9087a04ac02f81bb019606cc1a982a107490146082854f15d20fdc6ca8bcf09aa052458b81bd162e01443fa8997096e01e413741bd961e0c840508c710fea2c5c5638ae515c206f2028c10507ee135458b8ac702922f3c6ca854f15d22b9457081e5008a04142a783f7162e2b1c5e88a8717fe2f3c6ca8ae515c214f40c3805083cb2c3c19080a118e21fd40dec77d162e129405d8485167a3714294405195262c5c56389970fea014425b8601088229c427981b111ba23a4471847f0c4a251a065c2a50146032c66580d11b2e36844178d3b161e19ec7c58b111b4e2b2c2008db5150e364c5318a9f1b36342c7978db116620acc67a8dc7040608bc05d82c8834b237447189e0820b01145e88ae9020a06940de8c410c5e2c5c0e988b30a7106f6587832105ea02ac05486c8834b0414646877d07ee36545e784d502922ffc62484a512fa13d4242865d0fbe042e08181b70fa611ba082cae917a207744de8487162e2c3c2278105188e0cec19e8db3121e2b1c039810b00e606f458b8ac71622069428983fc8217042c0dec34309860c9a082c10515d20fdc6ca89bd161e00963be80248283050432f418f9546131a082cae9137a14f4587404595d201145878105069a0d3c206832e820b29e45368045161e0c841fb8d95179e1c7426a814918b226f45a982f504ee1df44c284a50fbe21c4242865d020606dc604886f07c5011619c804514f229b41fb8d950e3a13541eb81490efa14f424f80d59892129427a84851985011619c853d07ee365401283f709aa3164243831f0636113c4de871d07ae14f46ca818714f229b453b8bd115ca2b84014877717fe0f2c1e8842b008a10ac1fb84d518b21c741eb8b01005204146828ab50c89011606a819f008a06f40b180731b2209a4247826f0442063a06ac0d5162106f60228aa6834b1d7c2c18c16813b1b0c574827081131b0c55185b080c32b1c116405188ce265c3fa850f11d2247a025c77d013900a631b8daf162e22cc044802900a201846208ac7045a06f46d78051162e22cc0308c4100962b1c0d28a8c837b2c3c1138053162e2b1c19e8c41049e2c6419086f101ba130c04186c9038a0ea45ac886f07f9069629e8b17158e1df44598647132e1fd419384f30b2223744748584813b2cb43b24051809600a40448daf162e22cc1fb8bd1049e2ffc26c8c41158e2a1c0e98b0f00a6089c19085f2809700a40448daf162e22cc56380510372094c127806118820cf41aa8357045a06846c6852d1752012c0d28b0f0b9202741bf81ad010613320d2cb17116605ca0c7cb1709e628044fe81a505b501865ff802880a32b1c1fb8ae90b4e0c44028825316f62ffc1cb8c41067a0d541a88357014a0cfc0de82f905ee0c7c02b803900c2363429681bb03ee07e45d48215040e063c593406592f601920e9c4a512fa1df458b88b30632079432385950b2223a41ec41cb8aaa264428e854283731b0c29f4173896e18041d440db893a1212043ce63051a39f4649883f1da6211420b83e880f3143c1254069916605ca014c029094a25f40448b1907ee2f540348079161e014c11383210be6106c2374079894a25f43be8b1711660c6429e84c90b7e170456384d90292191c3d285950b2229ec1ec8485124a28ec5188b2880cb2b8454c8710805302246d78b1711660fdc0148ae903722c3c0298065188201a429d833d06aa0d5c04e8ac70af6068429681f50642021a032cb0f12d236bc4598b1907ee2f3c0e58ac700ca014c4b4824b038e0c8406d40658af61b5c36c83a90a3a)) (q (ReplayFast.packedGroup 6 0xdc40bb852300b61742029c5450a8214f45878549191a0ae4088804f1bca07840d88053097a09dc19082f9130a2c5458b841304061f2c56b892315420e043a88759032d044611d8b17006e15042a28b1516362ecc2a4853d161e0c84085827708260be4646840d05720aec0a987d70222056a0e0cb1b0a05044612587f503ae04440d8417394d229945e1415b9636261458a8ef70e3a362c1eb8cbb058e12943e98b4d0bf9054e2a48c8d05760ae420682770a7a2c3c19082f9130a2c5458b8413021615042a2824b176608ec58886cf02b60abc58d821d050e142c0a98ef70e3a362c1eb8bc319760b1c53287d31841056e13b853d161e0c8406e84c3050d054e30c8a4b07da29d2085cb1b0a8215141258bb3162e08ec19c8c8d08120ae415d810b0c1e28441318ef714723842085c10b1446056c0b681b1145e1fc4307817307ae08dc20a89fc82170ce4307824b04c63bdc085860f04c62f3a085c4a50909039e30a808a801332ac0044037962a00dc05ac1d7165900de4dd86d703c22c6c16f8b17047609dc01b80e702162c5445982790016054c2278997090e0be458782b918b226141888dd9095202d422a8b3d08de130c4718d7282a72c5c58d80e7162a26ec36b803704f22a640a988b30fea06f40bc88dd11c60e1419c8c6f02ff10e446c80d307ae11ba0bcc339149628fc522828d11b222f416d83d705dd042e0738b1b06722c5c11d88c702f2168c4af894f02a631bc085415393761b5c19c860b02fe054c14684df03bd05fe4dd847e82170e7c46c83d704da212c0bf85b281cf08ec58b89bb0dae00dc17b8b1b0002024c19c82771492240408586150246077c13383ad13b6056c1b68b1908fa2fc458b87f5162a22cc020838501c21404227899513120c5428a80e70f7500de58d89bb162e1fd411d827714ca2b845728ae90ec21d643a78a79162a00dc53c8ae915ca2b844dd86d703c20ce458b88d907aa0f5c23f8dc509e606f42808b0f089e130c59e82f305f202d41c88c59189500de524861507fe099c34984b302c207040708037089e140417c8985020d0bde21e827916290bbe3b98dc485bf0b7c15d8487089e09dc58a8327098636b216fcb17162a22cc11d8277170a130c15d8dac85bb17441b842d187ea0b7a08bc8fb022d085e09182ad0dea085a166cb1312023542164c8b315960c32163cdd5162909b61eb83d310a1075658784b50f3e09b20e4c3450839066619483fb05bd002600481d50392066434d8c270f6d0a8e1a78cac8237084408d409d813a2fbc15142c38122023451b849d1c6909ce3098272837322cc0dc425184a215d201ac14907aa00d2160cb1504aa1ebc58c82ee80d701ac17e42bf95262ca2159c6d911a901de0758076854323ec39a4297897a0a5c21c429f8a261cb214dc465162d0a66457837a834b023c04980010dae0692146ca4b1b2909e656388b3151d09c64cb843b19cd088619c83ad07a60882137cd9309fa138a093cb110f32144c09340d58bf6035202bc6d700ad06363cf818c84db11a45874269816e025404d843d18420ac2132c7eb12561eca12fc3251681045e0d686c9022d09764cb847084b7209c5144259897220742a38639093209e20f3c5c703cd091e58b850b124e2b2c45985b909c909161b38086846b25f45568a330f021c42083cb1509ce032c083422f948a267c12c4229962a025404d838511661ec2112c4fd14aa2c42051c3110145088631e862c8217023c085421f962a25f430b406d811e01b210ec00b1635012e0258b12830726340c1421b8c8e2c4a10ac8b50bd1081e2ee8b148387070c58a4203816e15fa0b6c64102d9010651d804083eb2f2458941e58b1a2c4a0ebc8bf0c01074e0ce85f482ef18740bb8690839f2a841c041cb824617920dec23b0f6506ee2468b12834b181c2f78bae8307113c4cb857905f502fe44280bf12cd060658d814f069e13520bccb17131a2b1c3fa88c7142505ce0b0815b058505b636b823e826b1fd456383850f6504b6123824482572c4c361880682533b945ed411194960fb430a89fc821718545d7410583662ea409640ef811e0d22072c6f100e103562528a370cc903463c9838a819704440948b22814725fc0c140878b6a3d4203ccc4106722a1a037c3310ae628ba034cb1b06620fbc1e2405983421b0c2e24057958e15ea014c2c70c65002e02b80290016077404440298c6e01643be8057162e009c5878321001600a427d805307ee3124252897d09ea1f7c56387f500d21c7458b88b3161e310419d833d151a1bc4474818080d30f5c1e983d5090a19740854059804e002c02b8029161e13ec190805301be130c58b8ac711661fd428083271166180443f886f11ea0f0c02f855d0b6100a602b800b04ee00a4620832b162214f458780530642089c58b80dd11662b1c3fa84c301062a0c546870b0a021b2436b86d911c607140d8886f16b100a606a82770a7a2c3c02980cb162e1fd402b88b30642089c06e84c3158e14043eb800b07ae0f4c1ea80e507ee002c02b853d161e09dc02980cb162e22cc5638321044e037426187f504de14041eb83d300f2396c6c988291996034441280a31b3e20bc1ea8d411b2e366c6db866f10760f441e589571dde01a4797867b00b23b143eb8f8b00522de46e98cf11a162cc40378f3f1ec2) (ReplayFast.packedGroup 6 0xb1c03a801918a6008c0d9416f8dae1b640a2c1d7198d05065248619089904460998a49135e183c3fa8ac70336282201ecf330079043e1c2821e81b73cbc58b8ec50cf6216c4ee8ecf17ce2fd45ef80da81c726bc15040d99cde364c68786dd0bd900f618d88790079034e7378274812b02dc04a8b11162e2b2c1a0850b021e2f6414e40bf8d3205043484051959622cc544402180422c5c58a88af00a22c5c010808b962a2ba41a5803680a32ba404440478be230b201ec31905c500860108b1716362c5400589648053265c18b80d88043008410e8b148043332c784803d161e089c0508f6116363bbc17d8f2f162e39bc3fa80510d862b1c58a867b067e063c4598aa31882396c02388d9006a17841eb8d410c4e319c7a68eaf19a60ca441d8843098200840718cf11d8a216c5f380291a9a1c22014cb1711662a8c66986c3158e0cfc01a877703722b8457289bb137219ec3fa8ec513ba2fd47ae8319126e0a345998f5918fa3cfc1f789ef13da18c420781bd012e262441381b101a600a405f40219d5e39bc0288b15031e178472d8ccb1e122c6c58b86c3158e0cfc0dc80351a82189c6338f4d05f631045518b0f11b20f5c4598cd3065220ec42184c10eee00f411387f50142011c5708ae50cf63d847778f2f089e3b140de885b081e2f9c6ca83ef02b2374c79f80211a1633c404540298bf21ddc55186c311260f3437d84f111ee30b4357816105b600a206dcf3310f23ba454883190655022e6a6887513ba0c645fa8c7d0679014658780a1007a2c6c58b808b00a2113c60782f51ee5014658780a116362c5458b833911b20f441e58ac7007a1fd43da84c300a2102c2088c5903d6292426c830f07ea03c42ba4051961e028458d8b15162e1fd456387b5098622cc19c88d907a20f2c01e8227090e35e4192819f00a215d4553825f03e208340b78b86811731bc58d8339161e028458b8777050e00dc04588d9162a0f5c1ea8111104e036c0d8403d962e345c58b8b15007a2c4417b8b0f01422c6c637833911b23db41728e75007a2c4458b8b1505ee3daa06dc8f701b60b9201ecb1716222b4c35b8b1b007a1fd458a84d914960fbc4598aa315ca2b8403c8bff11b238341ea814503ae0d443bb808b1b8a22cc12383491ae6144441341458eee2c4435b85f90e6205143ab8c2c86a31d8408888f686930e7c6e289671ae6127423a403d962e2c4456986b716362da458a88b3154601e45ff8bcf19a600f21a3c28d126d0ca6152862718ce1b4401ecb1709f20824229803d028505c60b881b685e7396c17942e385c63d64194434397ce2fd443a8c7d06320cf67ac832b926e0ca6599828c863f10dc7ab431b90163d2a18ccf8b08310a367c583de84c7098c58d418f831e2c5a12dc6c1051903460688b12807b1ddc01e4097812e2c520f3c3d51635065e12d8b128187030c0cb40ef800203ba0d1c1e71621052e0d1814a80db024c036429f8c76116a076c7990a7a0a7a023cb0f01da011c5c340d3873e33bc0698884861f2c3c2668b3d097a303217ec4c110c103463b880d085f72c5458b82fb0d8614d217dca37162a1f6c6378dd485ef2b2c0dc42f39cc63a0475c42ef80b6331a14fc4b10b7a0a7a146c541068d091612285cf0519003e1a7800e85db1e6c22042eb8856311213ac5e104e90b7e58a8385012d0b2622b82c8812f13c445a8b22807b025c05e803c85b30e146b942c787220cca151cac7067d063e55188b3158e0c346208bfe821725e4448884a81af152406b40f9962a22cc0c7406381f2018a06bcae90215034e06b80d30cb90a8650985de852f092c19540eb85d63d8416c4021961e020407584ca80332c4400c80208217231c085408f811e02442fb429183ba2a3a11bc23716250a361b384cf0baa021a0f6c79f1995063e0c78b14834f0abc3cb81ec821b31b4591400f801e069c086410b92e2042a0f2ca6d14e60792143c1d7162909e656483b884e72c4c3618c02840f081c589426d8812121a132cb15118213ba131caa70e39096e04980c30db2012a11dc433086908de01b85808443189c0138cca842b2c6c0c0c3ef0301081e3be84ec8407240468c41c1962600dc36782ec834b107c58a404980922c6a0cbc00104b503be36980ee82ff2ba429b405b9376016a0bcc63504e5052e0a582a282ef099458b406d8da601b20adc8b50a090566525829682a726dc0d240238156008a088c6bb0429042e4098aee81f7056458b408b8d6e024c31e85f100d9017658b87f50379014e21e842b061901261ee82a0806f18dc02e8b1b0a8a150458b823b006e10342048a490c2a022a01bc0370a821514125805d0dae11fc58a8b1711662c6c02487f50a922ecc11d82771bfa161c22781bd1426302419c842b0c2a014c36b8b1b1b16292c27b822104cd014e0208efb02f205fc472805281171b5c125872f01160b14133812304420eb41b8836d05222c646e8405d8a8215141258b15162e22cc59281b080b7185427b4053962e1fd45098b15181203ec4418ca8809318dc2a4853d161e0c842a0854517662c5c11d82770216104c17c8c8d081a102c20482b90822044425e8049009e379402981c103c206c41258b1502322a7c58b87f1130a1f2c1038173162e0abc3cb805b047a248c294805c80b72c6c0db8aa119760f5c11b8e0d0e3a)))) (q (q (q (ReplayFast.packedGroup 6 0x1bcc01b40579636008c03783ed0662365402b806300ea2f3c58a8b1711662b2c252897d048e37543e98aa10cba1e143c584830e6606dc05f887310c6212a03ac023100a01ba02bc057163601bc011833107da2c5458986370efa0774402897d094a2f3c6f78e270776197465d848502ce04f477f8d15189207ec0b487d3026e180c56b832d14ba0b5202bc02300de2c5403a8b17100a015a03aceef16222c6c0378023162a32d41738d931ab628947018f4d1b3632441918da91b6213f4198847707da3abc6e98c4d108213047b088051c4e396c27f8f231cc631e46a38eb901b501be03789b9094a2c5458b8b130efa37bc177406f894a2c5458b8b130efa37bc0374057958e22cc589830d15261df42528def008218dc4be854915d2015c214838b0a3a23bc3c88849053228c41cd406f9166016c037406386620fb4713403d90c22f7c5f3803c80c313a40db402b916200aa011cb151626008c0308b1704122b2c459897d0f2e0a1c4808cc70c260b4c676869d048e274c4f2886b0c1901865898023162a2c5c36788b3159601d4030879700c5021e39981b680eb1e5c29e80ed0a26265c2dd8ced08f501866658087162a008c5898b1704121b3c3cb82070a8a01d45898023162a2c5c10488b300c1021e6a08b1500462c4c58b82090d9e1e5c103854500ea39bc65a82e71b26356c5128e031ba6342c6cd86dd1aaa18843dc8d5f1d2e3d7c2568b13004605fc7778b15162e117c1048b1b1ec22924043847701fe141c22380da80eb2a7c16440618f2e2924043806100e9021e02d86191d9202441624023804602060138b0e80472c54589802302dd01d652489f71372080c125406f998e00ae3f680c280472c5458980230c8625f43be84a50a4e092a011cb130056008c031c037040d00ae58b8b150a6a008c58a8b130efa2c5c0408b15004600ac0318d41162e2c4c0378cb516363d8403a408192fa129429384a5008225f432188b30c6e292456382cf03ae017c42c8a8703622b94549861502da1a4c133847d0c9a11e40c58441131209340db40758c6e292442c88b31dde39bc6c98a251b360b9c6ad8e0319222c4427e8da91b62355431086dd1a021e246af8f4d06463d7c256833108ee2b1c1678053075627c47578d7d01b630a475c8ccb04de343a037c54915d21172031c02b162a2c4c58b88b300c32c6c1988e2706622b1c1be8053145d00ae0118b13162a2c5c02d82070169008e5888b1516260abc3d08bc70f22008c54f802b03ba067c58b8061089601bc5748ae114da01d40318e13022225dc52487f507f22824307826b05b101be58a8b1300462c5c54f81dd0f221e84037829080eb2a7c321897d0fb62b5c13282db16da28b40a9846f094204ca031cb11163604540cf844b003215841a283eb162e084c1ee8e2715e22ff41f28c53029a2d4c0e483050846047474c84c3010607bc6b98d630c3a0e3c1ca812d0d222fe40d984bd050609fc04f806280df2af454f864312fa1f6c11a844115ae099416d890712162db4521888302a60c0a030c1dd0f221e845248ac7095e18445708a0b07f20b6c03a8989025d00ae58a8023162e14d2011cb130f3e332c1578cb505ce364c6ad8a251c063d346cd8c9106463d7c6d48db1162213f47b08b1b162a39bc6aa8f2f00c22ba47778dd3189a357c256806f08ee2c5c762867b10b62f9c04389dd17ea3d74069819f0896008c2b08eaf1a82178436e86210bda399473b8d071d723b3c5ef8f3306363d640158f55087e0d6c040880281a72c5465a8b1300c22ba4570806f162e22cc23b8e6f1b2628946cd82e71ab6380c6488da91b622c4427e8dd3189a357c7a683231ebe12b477787910f423d845638053150e2a4c23180d31b2628946cd8da91b622c4427e8c4d1cde355406c8b1b06620f54517837d0e3903666a086dd0c4217b47328e771a0e111a069c0db0275021e6c98a251b360b9c6ad8e03192236a46d88b1109fa313409d40818102034a037ce6f1b2632d45128d9b05ce356c7018c911b5236c458884fd162601846e98c4d1abe3d341918f5f095a2ba477787590e962b840378f2f0f3e332c3c887a1055e3d8458a8d551e7e29240438b171d8a19ec45984f7158e1fd4308885b0c3a183c0708385089e26246b98515098606dc30281a309ea3bf413e858501b2261428382ff13ba102c1a14087899e091404384f512ee1612030cb1300c21df40bd4061962a2c5c030402387aa008a0bdcb13178e1d9401b413b9afa3aba040c9f11bd901be589879f19961e445e387a1055e32d41738d931ab628947018f4d1b3632441918f5f1b5236c458884fd1ec22c6c58a8e6f1aaa22942eb848b04fa32bc3c48d5f095a02045748ae10e963bbc6e985ed1cca39dc6838507162e3b1433d886513ba04ec23b844701b6067c215844b003201ba09dceef17ea3cbc5f3867b1ec23cfc09d8c7d10ea3d640158f551e8a3ccc5ef8ecf088d02060408a4880df0cc4100806f0ae632ec2f283d70c5504ee2f38245010e0b6c4bb818e81032c4c1008bc7055e2c6c58a8b17116605ec0de877d17e2187409d8b1103ce01bc01181f70102066c116413b8bca04ec0dc41bd80b606e6143804a83372b540f4418f913a26243d6407583ba0abc58b81df1c0e09ac6b9402396220454198819f18ea322c225833305d6) (ReplayFast.packedGroup 6 0x3aa010c021162500b601e802d031606344028022805b062c02b89af031a008c58d803d162600b40be8e1306420f74109809b005e18dc0c5802302fa015c7098b1500aa2c4458b8ae9095e1b6436b896d0e72077404d803d0b3600dc02482ad00b201840ff85e3092612ac409846080c300f40728d6280932c540c58057162e03d42b687750f021d1c16d8a41019900be5a982f5005e261418286371cd2389c295809f07ce0fcc0388575033e2c4c3be8b13006e062c1c580f5055e0ab42e284030846047459380c904160552016c18b00ae2c4c01e8b17005a0af415c82bb081a2c546b18a9f016900b60c58057135e06340118b17162a077454f8c0b00c202a40248b53005a26146104049807a2c6c03080a907ba2c540ee818b00ae26bc5898037162e2b1c0c68023161e1e7c09d88df041e2df40a98bdd01861fc45208a471cd20a7c1a6838b00921dd43c081c705b606c409c81d480e31e5c4fd405986422c6c0d4809b007a166c109834d080a1bc41808305163600f402c80710aea0f9c02440a98316015c58a8a9f03ba26bc0c6802316362c4c58b80270c6e2c3c1908b5305ea261405580a9026603f42b780c3147101860c58057135e2c5c563806111be1fd45be409b807a166c0c74061962a2c5c457896d0316015c04d80b700c1063e58d803d05090636637803c83172c5410c818b03ba2a8c5898b17158e15042a2824b0619062e5898037043100be58d834d069e00f458d832f1bca314c017417d962e2c3c29e818c805b00f40168b1b0b360f7458b8bdd018639a439a834d18a60cba0bccb13050e05f43cb886904e629dc0bc8b2c82ff31f43298ecf0aae03aa0becb1702fa2c541438b13006e2a8c0ee805b0d86145c13d8a77036213dc04b81910c1e05a20becb11158a2c5458b8b130eee18dc1438aa300820edc11b803715ca09cc13d87910362325404b417b96261e5c31b81c082ef0fb419c80f9179e20da081cb1315d2040a0b9c22b0331055e19a8d20825b055c11c40eb825a03ac49b4171889e25620a7ca7d0bc228d46a689dd029d05be58b898902ed05a652487f505be24240b3c4b30871044e36488fb0225053e5fa8cfb02cd02fe08a8ecf13ba2f9c5ef83351eca02fc0a78f6682cf3b3c5ef8337017d053e43c814e817f344c43d812f126e0a343298679017e29aa0a7c12f0ca60d1a0a6cf55017e0c7a08fcbf518fa194a05fc52f1e5d00767898f408037047c00e801b0ae602fa0a1c5e10b1d04f61c286a90729043e2f0810e82772c5404d80b71272018434b41398ae215ac2b640bf8036007405f41379e6a3d12097cf61063104b67b083c6822b130443241119a061622087cd071d7501d6157817d00e901460288b16805300a458b40c387da030a007c017001d03be04980ee82030c8c7af40fd8efa1d14708813280c3018458a40d5965a176205acb151c261df431b80d5021d018e15781a2808f12f45c3403d96362c4c05a8101007a011c58b8b1503ae13e4551897d0c861b0c3bc87f5054622cc4dd824b0a962c8c596806304b6207c41a890908e1018e0eb8def198d011e5898101007a02d458a804700c62c5c09083d5093613e44be86c30ef222cc1518ac7188226ec4dc824b17fa2cb412d815b01ea03f416083db0c1e24344d9836e808f1de465384a50c6e37bc0238b1682172b1c4d78a9f11660c32082c2f50a9e176a05ac10b016a2c4c0828ca7162e1c8c53b8ac50c1e13da085cb13016a2c5c3bc803701fb2c5407e84f912fa03d2082c0b502072c4c3bc8236808f1de458a80fd09f225f424d8aa31bce1374081804681ff29247a984cf13d2252a07ecb1512fa03e2070cc53097d036e572837281b32c443cb86191492049206ac69901a9034e07781b08187292c5ee40b580ae040204acb17021e2c52037c44f06422752034cbff06622c6a02bcb1b00ae00f4037833111c100f60378057007a0a2a028cb1115960d0404a8170807b2c6c02b806f18262c5c7b085e116262c5402b800b1cde396c65a82e71b260a9c6ad8d4118c2380c41d88431d5e130403784771e5e035c33d8eef016a374c685803d1626015c03780b5018601a431d814f02a21df41638b1103ea00da01ec03d16262c54028403d9b5203f401e40c396262c5402b84a512fa1df429383d7085e23dc102865d0a8a0ea433a8bc2816b015c03783ef06621c745898ae501ae3bbc7b085e1162a015c0058e6f1cb632d41738d93054e356c6a08c611c0620ec4218eaf098212944be877d0a4e01040378ccb08ee0f5c73d842f0fa62404102848504ee18146e28dd31a1602d46a68dbf1d72030c0698f3901b5034e459808f089e0172061c8b3094a25f41c38a270216050c0878b9f0b9a0afa047c81305e9017e1d4805e80a3075c10486cf11ee01043be84a512fa0a5c02888150a8a023c54988ef109e1dbc3c782ec807b3b1464d803c817f007c350810480cb15cc03281b2816b364c6a08c611b360aac6c986dd0f71027e58886cf16221e5c09c4075897a1a5201ece6313ba39dc5fa8d070b9600f202bc023163601bc02b8b1706620fb403a8063179e027a03ac023163601bc02b8b1706620fb4588833305720aec77b8bcf00e9027e2528b1503ba2c4c31b877d0f2e121465d8173021d01d62528b1503ba2c4c31b877d090a32ec0878a6514d2)) (q (ReplayFast.packedGroup 6 0x44589863703c2001c58a8a9f03ba00344d7803703ae09ec0d88b17158e0b2c0e180470bc5012e5898637153e07744d7803703ae09ec1d481b1076229b42e98ed701961f92023c74b163d00a60508ee1162e113c09a401180522c3c0038b15005a1f6c54f81dd162600dc58b802f001618dc3cf827307161e34008819f0cd100be4b28b168053001c00689af162e00a40a5861d09ed00a601782bb057200b41c88dcd080e05e425e8a49005100be011802d162e2c540ee8007162626f45a98487050e261422782e1064e2e44073815e805300b4108819f0142001c58a87db153e07740118c0d04da0c5403e8a58804b2c3c3cf8a49135e2b1c2e9872480472c5c5898007014e2c52003c067000e2c3c58980370049006631e863f0051001e0038b171626022a00bc2bb03a5001e01e80a1000e31ac58a81dd001a2c5c05587f5050e089c04f801719b6067c5638339162600dc4b28a4900b609ec0d881c711b20f2c01182b9072237640268019170d008e050819f016a121c5a080471819006605980ad01e215d43424007962a00f40508cdb033e003458b8ac7162600dc0ee82870fea016c020863704f6001c1d481b11cb6056c6bd85b7092a3b84205832700ba0dd419284c31dae069c1288e06800f2c5c006800700b629243fa828703ba10ac01e80171dd6364c762819f158e0ce47978b13006e09ec1d481b102b600646a0813f18ea2d441f081b31aa60ab42e8820116fa0e145338b2280332c4c01b827b0752016c31b86dd1dde19ec6aa87831ba60b5c4b28ccb1e42380c68581010bc239bc631858f17ce29243fa8f3f008a353c53e8d3913ba2fd463e801914ee09e42f68cd71d5e043c4018427025200ba00ccb130c6e012a003ceef007a2c4c01b89bd1a4a396c638800714d22994011400796262c5c0068037000e183c00c800d0c1e2c5c53f84f68033008c53b84f6800f2c5c01e80171626006453f800d158e001c0508321062a18dc281877d03ba10ac0cf803d0a62072c6104045844235546e98b1304ae1aac665879f00a9008e589877d0de5006600b8d931aaa1e0c6e98d3b007a3abc2058b13162e19ec16b8ec5033e3cbc00680371e7e140c6a086dd0442380c6858dc9146a2f9c07b8e331d1e13b46658b99055e353c12b80190bda3c8c678864f13ba21d40ab817e802f00f40508b17162600dc08186c302f226f431b832105622c5418a8aa30a06329c3bb8c030082131c21087a10f221be464a810c801b2c4c58b8b15001a0adc574834a801b00340408023162600b431b8b1718e2261400b8ca702ed005e02283cb001a0d141f68081004600b45e78c71062626f420882b9064209b40508c5716262c5431b8b170562112c0b980c70aea09840ec8de5009e0294040800d005a26f415c832104da028462b844b02e631c41898045079615d40ec8de5009e0714208852d06be2c4c1a28b15001618dc01183ed179e031c1308985162e0ac415680af18561f5c05c8927032a0e145508263044603a426182b3002e2c5c5898a6914ce297c532839d05d2168460b83f0802f137436b82e90c0e005c2cf84c481732c545898b2304aa29a453287cb073a305c11f40a5837e1e3405c86610fae1a640f28c28808b10540064023962600b41a2809b07aa03844de401180222c54156807d0b3208a44ba8923124a0112008cac7148e036a006c00d004600440508080802f29dc53f839c80230204008800d004603d4006802307d6005c66d80d6805f0d6c0174017802e00345898637162a07740cf802308562c5c0bc852d052a04840758b13068a112c0cf848905760ae40068023085605e40ec81ad038a03342968121052a2c5c1438017162a0774052834508960034011842b02f22c540ee8b1315ca2b845328bcf01ca0e9c0ca8563164502960528b130c6e130c0d38705055218743878b54814b02946b9807f14be29bc5aa861d175e033c59140eb81d62b945708a6514da1d3c330846b0d3e1a6c34c82db1ae6041c0658171062903ae58a8b17001a008c0bc819f085614b40908b13068a112c24482bb057207640d681c5019a0a5414380170c6e077405280eb162601fc5378b550c3a15045d740eb9ae6130c0d38bc2814b2c4c31b892712462a8405287490aca198a052cb130c6e2f0a00bc00d162618dc1f58b1503ba067c008802308960d1400b8ae515c2299453681790856336c05283d701ea035c38e80e5074e06546b98b2309860ab40d385af0d0902960cf800d0046336c215801102f20fac075829503e607e405280f5863a3152075cac5162618dc1c440e5833e10ac1f58cdb07ca2c5c58a80a502c609241568b231845035e0f981f9014b0d145538f00802f2c4c31b827b0a362c4c066401196260adc5748b1506962c5a006c00d002e0044163400d8302388400682c6802700b40068013014a0902066c287075100be43d802e815702ac58a405f83ae017a022c0450d89029e0538ae904b2178a064cb130135030e1d4847e8047062c01140b58846110c19c841c8157002c58940a99c76233c237409f864a1124168409b81ae2c5a010c021031501de5748b1280e333541128cf9073e128c34e84d280af39bc02b40619bb21f6c4d24059814201da02bce5b1086053a024c0491e4101566a780498436332a01ec18b00ad00be09b8679029a) (ReplayFast.packedGroup 6 0x2c443cb807f0d9e059458a86371636002c7378eaf01363bbc3be805b040e3cbc2b285410a8a092c06c80691cb617840eb8cc714fa0bc467d80851d8a013202dc1dd0075003658986cf0019015e00e8b130d9e374c626877d1c66157c038405196262c443cc821b0c7a18fc58887990d9e01fc58b8997024e144c076805080ab0484290404f803a2b7c040402b803a16ac08d8073022606b200ecb13009e2c52007cb130efa18dc1c5400d8f2e00aa003c00714922c6c0058637001a2c44007807f0d9e1ccc30c8797028233b4587801d1cb221cc0508ee119622792018c007006100be003802e809f001c006404d800e02fa025c00700bd01260038056808f001c0854045800e0a8a01ec007061900ee00384908007000c58a403980163c82012c025162d00c6563800d0546014c01140118c6e35540c481ed009100260208ca70eee0044551863716362b1c07c8079106e10845188bbd0dde1be459182db1c0e0022017c00d00e62c6c1e987f517fe0cec3648db30b922c3c4cb873502b200ea015cb2d040d005e7978f651ed205d400b40298dba0112012c67b0355008e09082110ab22d4200ec32105362c3a009c1150aee0bf2001ceaf0025000600088110006008a000c0030046000c5878b13162e2c5400e84bb000202440158271188239a2011cb17162a2c4c3618b0f19ca0b3200ecb130eee18dc00e8421194e000c5878b17162a2a8c25d89971166334c140401d80062c5c5878b13096e17c400e8ca7162a1fb44cb837904ba164c1cf401d96261e7c60b8c8680232c4c57287a10255000e0bc8b1503ba2c54551800319a62c5a001cb15154600a42788b2300622c542788b131546004400e818b0142022457284c30006019c0178023097a09cc15784cb01e60092011cb151626008c0108a49087224240c98425134608c41d7830a80632c5404680931626075c36180d480532c540eb8038804b25f45b5401d93f227d41864011962618dc5898b150d86012c5898b15008e02245708ae503ae008452489bb002226ec5898b15008e02245708ae50042292455186c3104e13c45918b170fea2484492801d162600843078d2900620a4a00ec2df004a04f4259803d0321004600884bb0f3e305c29980d113e6136c2c584970b2e16a4119401193762c4c58a804701122b84572818b004602840eb802114923cfc5518037162e1fd4669894b01fe00440108a4916261e5c30c8ec91c860b4c0b082de8023007401484951a5211c44498010803b374c0108d5519963c844788d0b162a19ec00e89af1e5e3abc2f08e6f1cb634ec4218d4d05fa2f9c43a801703c5012e1518b16808f077458a403d8eb20e0201ccb13076e331a01bc0c91ddd00ce1e9871c805b2f9c43a811f002d00960b4809680471b0c081809c802f005c003812e803302dc04c80bd02e1005e49b828d000d004e67d83ce80232c5c16d805c801b2c5c085803c800f2c6c58a800d161e001c0d7400d9626003458b828700460bba006c02d162e00341d98e2f002100360088ad11c5e004c58c800d162a077400882871626008c47b813108560fbc0168339014203ec2618bcf09be36b40a88bf907060db409183888027005c58a81dd000e2c4461c82470022004c1438b13004623dc19c8025002e004400983ef0672127400c4025836200942f5806c804b0fbc0db84a300332f3c5a9898508dd00360088b1700260a1c0118b1503ba00b40508b13000e2c4403f87db182623dc7178019001a261471d824313a617ec077857d058606c2006ca370fb601fc237800d093a034c4e94019889e28dc3ed8a9f0306023c79680d30145004e0168017014200442e480131af615bc120841118b2006458b8b2b08b2077c30e8ccc80472c5c58a80071622082458940198142172410a8240801b28dc006401780ee001c5888b130d9e0adc3cb83b080232c4c0038b1102f629e453b8ae115ca2c5c0038b110d9e1e5c03f86191cb2292413386371dae11f40b78514801f38b4588815d1d910036251846e800f00345898037000e00440078637004a2c5a007c00f1c1d0046007833911b2001c51b8b1716262c54011802d001a001c00c800d158e00445898637000e2c5454f81dd004600b44d7832118e226f413689850d0e10441658431055a2a8458f80390f1a085c00b8684803301044d78b17149218445058bdd0fea2b1c58986370142077400c89af149218445058b1301ce07741e08e070095006617c844f00de0c9c02e8a1300f5005e1308308801f001c589800d0022003c073863714922c544d7803703ae012c13d83a903622c5c56382cb0bc6056c023400f801e0f5c011802d0032028400b85c90481005e58a8023000e26bc58b81dd009a01744918ac70fea284c1938b13050e2a7c3ed801705722d4c4c2868708de0424251849d11ee2db406181b6802f2c5400387db005a00344d7804d064e130c58b87f5158e005c11381dd149237640ef80e3095218743878243006602a200ccb0f1bc600345898b15050e07740038037009e2c4c01b8007162a2834505828703ba0062027c9af162e01743088925147e0062026c02d0046001c0508b17002e2c542278495090e0be415c898500c100665898b0f045e2c5c00c805d030e248416d8c2715c206ea007ca49009a0464007404d83c2001c58a800d0096))) (q (q (ReplayFast.packedGroup 5 0x2c5c011802b162a06d43618b0f008a3104016402b962a008c58b801d12fa1b0c5878321014222cc01c802b1882011201cc0c9020900ae02a83da8047001400e8b0f15be2c54015819d16de16ac3648b17008e00b4002801d0192008c02a80c100d500ae002801d161e374c6c98ccb162a00e401d87970f4200fc01581c703a637cc58b854f087a2b1c01e89b91376331a01dc01d161e2b7c31b8b15001600ec00e8005161e003c2b4856301420c840ce808303a637cc58b80dd0a9e09a461584bd039d00ee364800f07aa00ec295402d819200741ea821101421c746388c5709c214ac1f980bb025a08ea015c005003a2c3c0508b9b0642084458d800b009e0f545cc86370d9200ac00e800517322c3c0508b9b19e23abc58d800b07aa374c0088d551e26364c7018d0b1d2e210458b80471e5e00b438e402b805623ec2d5811703660f1430e804112fa08f45258043097a1a4455082b509ea07741604043803a001458780a10fae037c05881cc805b00741f68f3f00263c8c72d828f049e13aa009c03700260094016403b8192007400285450a82092c58d88fb03fe077463883a9162e0304018400d962a0512003cb1503ba2c4c58b820901ee001c4dc89bb11ee2cb41c54007803a2c4c36780f7162e08240eb897d12020e2c596856308fe30ac0b281b6800b01446658b1116261b3c6d380070042364c002896b0c4e35043be8e330a8a150458887970d9e01fc6098a490c3205941258124800b0074589877d162200143678e330ac615a46e98c4d19aa089458a8b171166251c1008056800f2c4c58a8011001a369c4b58d93000d003600e8b151ba600145888c4d16261b3c3cb82070ad2157c2b1822519da01c41008b171166251a002cb1516260014003c0010136075c003400580322c540288b13000a2c3c0068b110d9e1e5c10385410c6e2c443cb86cf00fe18640b28a4903ae092c1698377175e1f4c3268dd48033190c589400d8c6e2c44676809b003a0774050807f1dc229241238019010d001658a8b1316221b3c03f805b1b4e01446658f0903fa374c588807f16261b3c04d8b0f162a2c6c02f80051cb634ec2f08c131e7e002c6c98d5b1d5e3bbc0068be315fa3a2c7628d0b009100365888b1503ae00ec4dd800c80772c6c02f812107aa2c4c01d8a49162a2c44609807f162e091c459861100a60b7201dc01d162a01445878b1b00be075c60981470d92071c58982ef162d001600e814907aa0484108831103ba010c0b5803b00b206141298289000a0ef41b4843d00f1017e5898b151b262c6c0058dd300a2332c7848d5b1a82189c2408eaf1bf6342c6be801d1626) (ReplayFast.packedGroup 4 0x1c3688d0b007e357c0068be71cb6178453e8d39004a2fd400b8002804700243fa8a49099e059a010c33100d200cc76b8393071a018a003cb130f2e091c003401b89fa0012000cd9300120002007ce6f00132c4c0138008801b3b140a14009800a00740648b0f00120c840508b15001e15042a285650ac6159c31b801b0042008c00682f102da18540918c7103ba02ec06287d7005601d421e869d0129003600785410019008e1db8b1515460692010c0c9003a2c3c010401b81920074587800f0ac615142a08021003a2c5400d81a10d861b5c5a8843d0349006e0ee8b170496004e0188004801f0024157800e8017326c0094009803a001458780a117362e646788ccb1e12008c6a0862718ce3d3400d8f3f1636374c36e800b1aaa353c0888d0b06462c54064801d162e011c79786371a8234947578e5b001237246c9801300523c8a00fc88d0025002e0058b14803700740028023161e02845cd802d003a00143be8b990c6e006c58d80c9003a2c3c00f8021818231c200fc0c9003a00145878b170012007c5cc8021018a31c2010c00506620fb40e6806503a2076c342401b8366006c58d802107da0cc45e74021894a1972004c01d0642028401086c305620c1c58a8008805b032400e8b0f01422cfc05d8c708057156c00240239636)) (q (ReplayFast.packedGroup 3 0x4002801d1626000c7578b170cf63b1479780071b523d3c009801d16260004004800f000e2c5c001800d1aaa0b5c36888b3085a0174491832709862b1c3fa8a130c6e3abc79780230042374c0088f3f1a1600fc240800a8027396c2f0896503ae2c3c6658f091ba6356c69d86d11086342c6a6804d05e600fc7908c1318d635dc0a3847305dd003658988b317a200bc01a80128007003c00e8b130012000458b88b31e5e001c6a08637054a356c36887f5158e374c1108d0b007e12046af8003085a0c9c02e8a130986248c0108f3f0046007c7574003806e003c00080091e5e2c5c33d8d4104420a946ad8dd30902) (ReplayFast.packedGroup 1 0x32c5c58d801916262c540008637032e012a000cb15162600040238b168003006c00780370012))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 10, ReplayFast.get4 done.1 0] = [0x404800000a0000000a0002000000004000020085004000420000000000000, 0x804800000a0000000a0002000000004000020085004000420000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x404800000a0000000a0002000000004000020085004000420000000000000, 0x804800000a0000000a0002000000004000020085004000420000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 10
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404800000a0000000a0002000000004000020085004000420000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x404800000a0000000a0002000000004000020085004000420000000000000 (by simp)
  refine peel_all [53, 58, 74, 84, 86, 91, 101, 122, 157, 173, 175, 205, 207, 231, 234, 242] 0x404800000a0000000a0002000000004000020085004000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804800000a0000000a0002000000004000020085004000420000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x804800000a0000000a0002000000004000020085004000420000000000000 (by simp)
  refine peel_all [53, 58, 74, 84, 86, 91, 101, 122, 157, 173, 175, 205, 207, 231, 234, 243] 0x804800000a0000000a0002000000004000020085004000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
