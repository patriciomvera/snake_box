import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc8589310)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e899) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfedf63ea)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xe3dc024e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x114e2226a)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19e2444788b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x124898)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xee19c2b847)) (.fork (leaf 0x1722a452889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x10a60d264)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1488e0))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf0dda256)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xb8569236)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x12363f272)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 18 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d632c5586b)) (.fork (leaf 0x19623445883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x122894)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x103e003fe)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1722644a889) (leaf 0x14685c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe95cb252)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63cc758e3)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x11b62f26e)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1a228448889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12681c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3345688d)) (.fork (leaf 0x1d62ec578ab) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x1348b8)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x5b036)) (.fork (leaf 0x1be2fc4f897) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf8dea25a)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xc157b2f4)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x13c848)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f63bc7586b)) (.fork (leaf 0x15224444809) (leaf 0x13f84e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x121812)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x15629c51883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xea19422825) (leaf 0x101dfc260)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe65c5388)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1622bc5388f) (leaf 0x2bd))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11762744c)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de3ac678af)) (.fork (leaf 0x19e27c4780f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdbdb024a)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xd219c32863)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10ce12422)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2844f88f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf4de2258)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xbd5732e4)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x126e46274)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13a2344580d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x123896)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2bc53827) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x107607262)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762744d893) (leaf 0x14785e))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xed5d3254)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0xb4561234)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x11f637270)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16a2644a893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe0dba24c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b45282d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x111e1c268)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfbdf03de)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc4d82302)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x13d8ca)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14624c41803) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xca58d240)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c22844e891) (leaf 0x14c868))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x128820)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b5))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13683c)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1de3ac738af)) (.fork (leaf 0x15e27c4788b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd95ab248)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d22e454889) (leaf 0x151872))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x133836)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x14227c4d897) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12c828)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xba56d236)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x125643274)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd1d9c336)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xde19c17827)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x105e04262)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13e2744d893) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xeb5cf252)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xb255d2b8)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x1388c0)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1a625c49883) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdfdb824c)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62ec5588b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x73066)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfadee25c)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xc357f23c)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x12ce52278)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 35 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d638c5586b)) (.fork (leaf 0x1922a444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xce595242)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x102dfe3fa)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422644b889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe7dc8250)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc6a8d3)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13783e)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14224446889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdcdb224a)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x10de14426)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x7)) (.fork (leaf 0x17e27c4d897) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12d8aa)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbf57723a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x128e4a276)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd5da4246)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a453889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x10960b264)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17627c4d81b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xeedd63aa)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xb6565234)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x12163b272)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1da2b45282d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x113e2026a)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844f89d) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12f82e)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xc6d8623e)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x104a07) (leaf 0x130e5a27a)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 36 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f63b4758ab)) (.fork (leaf 0x14622c41803) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x120890)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x19222424809)) (.fork (leaf 0x1422744c821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xea19431825) (leaf 0xff5f73ec)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e638c69873)) (.fork (leaf 0x13e2644b893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe45c124e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x11562326a)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19e27c4888f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd85a9248)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb215c2a853)) (.fork (leaf 0x1722c454889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x10ae0e264)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf1ddc256)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xb956b236)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x13a8c4)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15626c45883) (leaf 0x140850))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xd159b244)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1318b2)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xea5cd252)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xb155b2b4)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x11c63126e)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023c4688b1)) (.fork (leaf 0x340580a012223846010) (leaf 0x144681286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdf5b724c)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x110619268)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x6d05a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12e82c)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x11e88c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x12be50278)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 3 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15226444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xcd593242)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xba16c0e81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1025fd3f8)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e27c4b817) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe75c7250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1de2fc588af) (leaf 0x63e))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x11862926c)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de39c678af)) (.fork (leaf 0x16224447889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xdc5b124a)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023c440871)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x10d613424)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x159eac556))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf5de4258)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x11d80a)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x13b8c6)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(finish h)⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15a2744888d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd4da2246)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x132834)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17627c4d893) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xee5d5254)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb5563234)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x139842)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2744a893) (leaf 0x146685508))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12781e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1da2b45288d) (leaf 0x15687c))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1358ba)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e891) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfcdf225c)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x11f88e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1f61ec2d83b) (leaf 0x12fe5827a)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 61 [45, 29, 125] (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x18628c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xcb58f240)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x13a2540e815)) (.fork (leaf 0x14e29451883) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x130830)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e27c4b893) (leaf 0x1458da))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe5dc4250)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be35c678c7)) (.fork (leaf 0x1622bc558a7) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x116e2626c)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19e2bc4788b) (leaf 0x142854))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12589a)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1b235c2c857)) (.fork (leaf 0x1762bc568ab) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x10c611266)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2844f897) (leaf 0x149862))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf3de0258)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xbc5712e0)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x125e44274)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15a2744688b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x106605262)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17627c4e89b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12a8a4)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11e635270)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f63d479873)) (.fork (leaf 0x1a62cc49883) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe05b924c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622b45582d) (leaf 0x1558fa))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11161b268)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x610a212422843084)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfb5ef3dc)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc3d802fe)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x12de54278)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 35 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13623445883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xcf597242)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xf616c1d81b)) (.fork (leaf 0x16a2b452825) (leaf 0x14d86a))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x129822)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3ac738e3)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0x108a0f) (leaf 0x11a62d26e)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x2023c4768e9)) (.fork (leaf 0x1a224446889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10e615428)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x5602c)) (.fork (leaf 0x17e27c4d88f) (leaf 0x14a864))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf7de825a)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x18e15c23843) (leaf 0xc05792f0)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x129e4c276)) (leaf 0x1ee39c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 99] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 34 6 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15a2744680d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd65a5348)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xea1942a845)) (.fork (leaf 0x1d22a453889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x109e0c264)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12b8a6)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x11b806)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x12263d272)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1aa2744c895) (leaf 0x148689288))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1da2b44682d) (leaf 0x15787e))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x11462126a)) (leaf 0x1ae34c63857)))) (.fork (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x18620c21803)) (.fork (leaf 0x1822844f891) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xc758730c)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e84c)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3ac7186b)) (.fork (leaf 0x12622c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x120810)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e899) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xd219431845) (leaf 0xff5f725e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63cc59873)) (.fork (leaf 0x16a2744a815) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe3dc037e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x114e22442)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e23bc678af)) (.fork (leaf 0x15e27c4888f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd7da8248)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22a452889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x10a60d418)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023e4748b9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf15db256)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xb8d6a236)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13a844)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15623c45883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd0d9a244)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xda19416825)) (.fork (leaf 0x16e2bc548a7) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x131832)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722844c889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe9dcc252)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xb0d5a2b2)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x11be3026e)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1a22c448889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdedb624c)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x154878))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x6a054)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf95eb25a)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x11e80c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x13c8c8)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19224444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x121892)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xee15c1b817)) (.fork (leaf 0x16629c51883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1025fd260)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe6dc6250)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1a233c668cb)) (.fork (leaf 0x1de2c4578a7) (leaf 0x2bf))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x117e2826c)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14224447889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xdbdb035e)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xda1ac32863)) (.fork (leaf 0x15e2b45582b) (leaf 0x152874))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x10d613266)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2844f88f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xf55e3258)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xbdd742e6)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x13b846)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10760740c)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762744d88b) (leaf 0x1478de))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xeddd4254)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xb4d62234)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x11fe38270)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1aa2644a893) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe0dba372)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1da2c45682d) (leaf 0x185703604))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x111e1c436)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4e899) (leaf 0x14b866))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfc5f13e0)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x11f80e)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x12f65727a)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 36 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da3ac5586b)) (.fork (leaf 0x18624c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10114b) (leaf 0xcad8e240)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xde13c1780f)) (.fork (leaf 0x14227448821) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1005f93f0)) (leaf 0x1be33c658c7)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1288a0)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba354668c5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b7))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x1368bc)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19e27c4788b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd9dac248)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1b23542c855)) (.fork (leaf 0x15e2b4558a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1338b6)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c4b88f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12c8a8)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0xbbd702de)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x125643484)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a2444688b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd259d338)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x105e04406)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e2744d88b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12a824)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xb2d5e2ba)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x11de34270)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1a626c49883) (leaf 0x145683286))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdfdb836e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622b4558a5) (leaf 0x15587a))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x110e1a432)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfb5ef25c)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xc357f2fc)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x12d653278)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 35 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f63ac658ab)) (.fork (leaf 0x11e23445883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xced96242)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1035ff260)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722644b889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe7dc838e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3cc6b8d3)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1378be)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1de33c5786f)) (.fork (leaf 0x16224446889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62b45588b) (leaf 0x153876))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x10e615266)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x87)) (.fork (leaf 0x1be27c4d897) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xf75e725a)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xbfd782ee)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x12964b276)) (leaf 0x1d239c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x141852))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd5da4346)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x20230440841)) (.fork (leaf 0x1722a453889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10960b414)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422744d895) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12b826)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xb6d66234)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x121e3c272)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a2744c895) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe2dbe37a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1da2f45682d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x113e2043e)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4e821) (leaf 0x160eba572))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12f8ae)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xc758723e)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x1021f43a83d) (leaf 0x13165b27a)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 62 [64, 58, 30] (by decide)),(inc h 36 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f63b47586b)) (.fork (leaf 0x18622c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc9d8c240)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e891) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e634c59873)) (.fork (leaf 0x16e27c4c897) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe45c1380)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b3))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x115623444)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd8daa248)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d22c454889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x10ae0e41a)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf25dd256)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb9d6c236)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x124e42274)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 7 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1962ac45883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd1d9c244)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x105603262)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xeadce252)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x138840)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a625449883) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdf5b736c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x110619430)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x72064)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12e8ac)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xc2d7e23c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x12c651278)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 35 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d638c6586b)) (.fork (leaf 0x19226444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xcdd94242)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13225c4a889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe75c738c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3ac678cb)) (leaf 0x17e2bc558a7)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x118e2a26c)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1de39c6786f)) (.fork (leaf 0x1a224447889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdc5b1360)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x2023e440879)) (.fork (leaf 0x1762b45588b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x10de14266)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x85)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12d82a)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x11d88a)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x128649276)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19a2744888d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd55a3246)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xf61cc1d833)) (.fork (leaf 0x15229c52889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x108e0a264)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xee5d53a8)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xb5d64234)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1398c2)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1aa2744a893) (leaf 0x144858))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xe25bd24e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1de39c578a7)) (.fork (leaf 0x15a2944682d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11361f26a)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x11620c05803)) (.fork (leaf 0x1822844f89d) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfcdf23e2)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc658523e)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x102a03) (leaf 0x13065927a)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f63bc758ab)) (.fork (leaf 0x13224444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xcbd9031e)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xbe15c0f817)) (.fork (leaf 0x15629451883) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xda19422825) (leaf 0x1308b0)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe65c5250)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de39c678c7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2bb))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x11762726c)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe3bc758af)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdb5af24a)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x20238440861)) (.fork (leaf 0x15e2b45588b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10ce12266)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1be2844f897) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf45e1258)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xbcd722e2)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x126645274)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2744688b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x123816)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x106e06262)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13e2744d81b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xecdd2254)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x11a804)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x11ee36270)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x145e84286))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe05b9370)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1be35c4f897)) (.fork (leaf 0x15a2ac5282d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11161b434)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2402803004003004)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfbdf025c)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc4581300)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x13d84a)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x15623445883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x122814)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1422741081d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422644a889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1298a2)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc738e3)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x11ae2e26e)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023c4768d1)) (.fork (leaf 0x16228448889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdd5b3364)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762bc5588b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x134838)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x5702e)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xf85e925a)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xc0d7a2f2)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x12a64d276)) (leaf 0x1ee39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 34 7 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19a2744680d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb615429813) (leaf 0x124818)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xbe15c27847)) (.fork (leaf 0x1622a452889) (leaf 0x150870))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x109e0c416)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148860))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf05d9256)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xb7d68236)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x122e3e272)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xe35bf37c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x114621440)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x12222408809)) (.fork (leaf 0x1c22844f891) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfedf625e)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc7d8830e)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x132e5e27c)) (leaf 0x1f63bc768eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 14 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 37 3 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1602064c0c911b90c2647487e3133e1f9a05bc0b711b90b8e17188e0860f0ee447942fd895211ba064c0d5019215fa134c269127a09aa17dc8291342209a17ccd53077a355217bc79511e90bd66b181a11ac90ba629787e085cf19dc17140b7816e02e42bf42e590721b1416342e3916a14bc31342bb8ea60aea16fc8c911a50b5e272897109cd0b5645888f4859f17cc2f88142858f233c3e3882c858b23a43e381e88587154441742bb8ea2050a08ac11511bd0abe2d2897b0b4d0ab6391872511e90aae25f897109790aa635588e8854b23742c0897b0afd0a8618b893d06310a7e5af816916c10a7638a89930e250a6e46e86610ab2237421d88390b010a1e47088b70c4d0a060ba85e90a32145213cc8df0a56169213bc1750a32155428a414982ea04f40a488e10a5a145212fc25f0cfd09d614b82930299043e08788de84c31c8c39286070c1e226c44c88f504bf190431f823a84bb1c5c4c7871a847f1f343e7814284771c9c390815c845708fc11d8134845308a4115814c84b736146ca41db83b62f0212bc1db177d094e0ed8bbc84a3076c5dd424f83b62ee20c6c18d15a909360c68ad2849706345684247831a2b3a11cc18d159906ae0d58ac6846306ac562422f83562b0a113c1ab158108960d58abe835b06b45544223835a2a9a110c1ad1549085e0d68aa2842b06b4550421380162a62108c1cb149108360e58a468417072c52242098396290a0f8c069144d06f60de8a1683df06f450a41c1838228220e6c1c1140d06be4fc81cd035e27aa0f5c1cd13cd07a647488b303cf1aa43f041e5848e04d20f1c5b30a36161a0f0c4fd09fe23d20efcbd30d562f520edcbb500022eda0ebcaab0a3a2ab20e4c6350c6e18e431d815d0e7e1d0c47a410b8216237a0ddc7d10fa6050a0dcc8470fd506c650f84831441016624a805911c106b654e8175153d06ae55d8abd015302a429988e88153237c05488e10a6a23a20d4caab124a2ab2066cad715b2033406c88dd0aa6237a0c6cac9031a2b2a040ca8b1512247c530406b810229d2005c00b150a29d40d2800b0366072c542806b1472292452c800b039601a4542806b150e29b45378a6114aa291c0eb8a36834b246c526406b94ea28bc4888a308017076c03581cb149606cc51e81c9145a06f450e81ab035206b40d881b9034a002c6c98d911359002e00589ba834b06944e441b98372274a0d8c1b113c106b60d689f0835306a450041ab8376283a035c1cb036601a40de81c114ba297c5268a49147228ec5188a29142e28240ef81af035627a44f589e513b201ac4eb41df93f2135c4fa41db839606cc0348a7114e629840e98a59149228ec0ebca27143e243451041d394c2245c52641cd839a27540b089d6839b06ac4ec41cb947e05ec52041b380d207245154069839607340d981af035627ec4fe89f513d227ac4f289d900d2275a0e6c1c11415072e0de8a18839307240e081bb141907260de8a1a8383280c0018a04837b28440b38a12837706a40d989fe835306b40d489ee835b06c40d689de836306e40d889d0837306e40dd8d911b1e26aa0ddc00b137106e60d289c6836706a40d789ec835306b40d489dc835b06c40d689ce836306c40d98d8f1b1a26a20d9c00b136d06c60d289c4835f06a40d589da835306b40d489cc835b06b40d78d8d1b16269a0d7c00b136906b60d289c2835706a44e581ab035a36246c389a2835b002c4d841ab834a26fa0d4c1a90356362c6c489a48357002c4d941a99382069646c89bc801723544d740098012256c00541a38012256400541a18012255c005419f80122554005419b8012253c0054007801224ec0054005800a2414003418d800a240c003417b800a24040034003800a23fc0034001800223f40014175800223ec0014167800223e40014161800223dc001415d91b6235c478414d91b22354477414391ae236c476413591aa2364475413190c6002a08bc6bf000d042635e8006820f1aec00341058d72001a081c6b7000d040635a800681fb1acc00340fb8d62001a077c6af000d03b6356800681d31a2c00140e78d12000a072c6870005038e341800281c31a0400140db8a92001a06ac547000d03262a18006818b14fc00340bb8a7a001a05cc539000d02de29b8006816b144c00140b38a22000a058c49f000d02be24d8006815b126400340ab88da000a053c46b0005029623480028147119c001409f88c6001a046c461000d022e22f800681131174003408788b6001a042c457000d020e22a800680eb1094001406f8846000a036c41f000501ae20e800280d3106c0014067800e10640024065800e105c0024063800e10540024061800e104c002405f800e1044002405d80061034000405b8006102c00040578006102400040558006101c000405380061014000404f8006100c000404d87b20022025c39f001101260f48004808f06cc000404583620002021c1ab0001010605c8004807f02dc002403d816a001201dc0b3000900e60588004806b02bc0024033811a0002018c08b000100be0448000805b021c000402580d20012011c067000900860328004803f017c002401d8086001200dc041000900660028021000d005e002801d000d0056002801b000d004e0028017000d004600080150005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x32f212bc32f1995094e12983e71975094e1978cc884a309441f38cb684a30cbc662424b849609440ef8bde84a30fe45f6424b87ee2fea123c2470496077c5ee424b87f22faa123c3f717f108be117824703be2f6a123c3f917d108be1fb8bf6844f089c11781df17b108be1fc8be6844f0fdc5fa41db83b6089c2028ba4844f0fec5d9421784ae085c2028ba2842f0fec5d8420984a608242028ba084130fec5d741ef84a207bc2028b9e83df0fec5d641eb83d6092c0388ab3045d07ae0668ade839b07341238227042e2ac20e6c0cd15b906c610483e1036207bc0e681eb07fd097e31a86390c7618dc1e5869f02ba111438b83b5079d034e0f883930286112c1d94007800e097a047c17501a6028404743c991d21a7c1e443d580020f5216fc1610765002600482de88cb059c17e431180120c420eec833107e20a20dcc8e903ba06e20f1c1e311b9118e54584fb1511118633e800910b21efc46942a18542239a193c7cf064d117e2d488de88bb18bc470445b8c56238222cc62d11c1115e31488e088ab001c33f44538b56237a226c5ad11bd11062c488dc84cb0994471443d80021a32218c7e311d110b63f588e888571f9447441a183422312214c0050d81109e3f088e887fb1fa447441a383460ff215bc2b711c910960bd84a6836b00040da442380061192189c31311cd10860ba808e84c7098c471426784ce238a136c26d11c50b860cd82e084d709ac471431b8636239a18bc31711cd0c5618a88e6821b043446f40f981f22372079c0f311b903d607a88dc81ef03dc46e441f82ea14520d3c007034d058e0b188e0882715fc46e44018b0e2372110c58111b9082e0d188d08407002446941c182ce11ba0d2c009080101c6110807115262a2427d8a8a80e3104c1058a75034a082c53a841300e207045338a4f04120f840d881ef039a0ffc0f589e3120e27920d2ca6114ca06940e0407180e22932078c0f111b907f60fe82030269107658685bb161d106e17781348833212420bc82b132a208a1ffc3ff13ed082e1058a7c85f30be46ac441585f2355a209c20b14fd06c60d88a2287c30f8451944118b4e237a207c6390c15103669a884b1a6d08b6612822d184d102e5af863d16c110262e3813702ba101e002814c880b2e6c0cc8b9888072db45b78b5f16c22d4c49c8b4a85cf30943948c2685b7189c47042d990ae23a2166c8e304ea0a564718233057a09b2089c11311bd0a4644d889911e90a1e47282b9059a0ada109c8e109260a1a106c39101820d8a0f8c5550ab6050a0ccc1990cf623820e9c147028a04d20e5c2d905b6124c27241b391be14bc1c241ad8ace15a40a141ab82c210a20d4c5630aba050a0c6c8e10a4e18dc315406b85ce2382034c295052223ca005c1a9080606340d581bd157206b410681f1001601a40d981cb15322a2454d81d300d6293454584bb144101ae5138a3b00d6293454584c9146101ae5248a37148e296c536806b150107c60f88a5504260204534420d842602041068a6d1506002c54d4403819a2b8a0d4caf715ea100c57281a915cd100e0de8ab504620934111c0cd15c106f6111840304162a0c0de820d14dd100e54b820b14fa29d454a8a8b12422a22105c1bd14d629a40e981c1835e29420dec1af03e2295a0d7c20b080610140de81c107fe06ba202c1b11449100e1f08a3487ff27cc22889f487f72e9c0038ba887f32f840028be287ef2fbc3648bf087cf32c43e08cb287cb34ac41d8d2c85f30be447343e39aea068c6bb42119afa00246bf420d83e2296c10883e1036628e20f8c20d07c606c40f843e387c228da0efc1df11d1057e0af88e087c328bc02c8a3087bb2a24545850b0a0a05721edcc1f186630d46128c271832250c60843d982f605321eac1d503fa06d21e9c6390c6e08ea1e7c73511e90f2e389871d088a0ed40ae872d11e90ed639583b487931fec3f543b58e6205721d9c4ab085a10a21d3c4a90956050a13cc27902850e7e028814c83cb090c0f2416582ca23821cec825130220b21ccc8b30f8e22221cbc58311b902b627480ad072b13d40ae43938d9e1b440a1438b91ce0dbc176831287130c0417f813486e30da41b888f2815b13a405684e4870f0edc17583ac870b169446f416f96be05bc5b043838ba6173c47a43818ba2175c47a437b807205321bac8e911c20d1c29788b5047e1f821b0cd5b07ae357217cc2f911c50d7e3cb879302b90446493811085cb211c172435d8fde1fd447a435b8f961f240a1435796262ca21aac4f709f20c921a9c4870c590d264b284ee81cf1aa442a829c81c7038c07386fe868f238433b848d0be60b8a19fc6a7067d0b5645482d4868b1f944c787e8868714ac3f043398e760ce21a0c4cb09ae131a19fc8e9116608fc3f2419f9a7e067c6a0433d98ee0a6463c433b9a12342c3fd87fd02b90ce627c87c4866f149427b84f906150cd62a888288667312462f43318aa2214436282fa865f32fc0cd8cc08653357c194432d8c622382195c0c9016e0c8a17ac2f51ad10ca617a8d6684d309a447143278a9614ac1404325915a229447a43238fce23a218ec31d09d50c8608281090df90c7e07680ef0df90c764b184ec838f071c473431991d21f1c45a85270fc10c4646588ad0cea234a185c8e906121f843fb88ad11e9031646e8583018a)) (q (ReplayFast.packedGroup 6 0x131a2ccc6630cd20ab2062c8dd087620e40f880c48a3f2144227871282031c0408086fe83c723742a881e28707050c0d4851f0b310b5e24982d6855f0abc46f41e18f7e07843db83830845185e07e8426875f0efc1d783ac8c2b238445a854483c723742d9851b03c625842204009915e0022309c5b302b9117e2da845e8c23345c302ccf319f918060fc81f30b9104be586812f161d17f620e8afb07fd068e1dd81a28bf7315c2fccc6b19010d4e30489730c150736470823b07a60d4a0d7c48d05b502060d78081039917de58685cd161d17d624681428bcb2c340908b0e854f31dc1538c788ae71c9c2b9459983761662226c8df0a4a0ff406a844c8ba7339c67e45a98b52237a2e8c2230499169e46f81b30a5e169a2e7cb0d0b8e2c3a2e5c6ab051900264268008840308040fd81348b9304e409d81348b871c5c4c687188b7f111438b433190720cc22ddcc6b189e315a2d7cb0d0b822c3a2d6cbc3038e2f122d5c88f134222322d4c52f109206cc2d3c083089916963e0844504b9164e31a85928b3b1f0422787168a8b238431b85448b33050c28b841e8b2718ec47a459198de32120ecc1d90369012e02588f28b1308ec0ae869d0e39021e11080870801161e0f888248b0b33ac6808d148b071aa4423871c8b0313fc24082f50922088c194824c8aff18e40ae457d8c7210922bdc19d11e515e659e8b528ae715cc4c685748aef20e43804575888e214438c4573888e214438b40e7889e039a2b8c63908b1152631c848b08b1023621b87010a9202344b384c4838311d40e0443988721c0404f839681b7036c05d845c8aa713bc4b784e88a9f10dc27a84c48a9b0dbc106437d86fa0d8a299c6610a650ef61de88e28a93023404484c08a8f13cc23d84c2825304a447042d985b20e4438945458a4e11722a1c8410a8320c441645338a9a196a07cc3b70a6503ce46e80f3124603e229fc8e303860a4c136453d885e06aa063c0c702690d161a288e8886710cc0d5453b8ac22144411453982ba08ec34f871c865b156432d4129890e18e4196897908b1048e091812904e914de09c808e8a6b238c47381c506260c6c01e82cc82c723840b1891302c9044646f8111021d14ce1de888a88370bb420d453191d222d44704515812a03da289c1bf0369144608c811d04e9143e05084208a1b046408e814c8a170bcc284c3b707590ef61de88e68a0f2374013811d01e9081e1028207026903a607480e5084d14166428c87067a31ac6268c568a0734341d9450199c633fa24ccce319f109466698ca704a111f663e8c9088f3314c636447798a6319a239cc2b1881077e0ef8c1488e3300460a43fb9802306a1fbc3fb07ed11be5b28b7888db2d945bf446b86722d3a234cb39169d119e59c8b54847308e459440cd819a2c12204caeb160910160668afe87ff2bac57f43f987ce343c23e8cf687cf0f9423e8cfa87cb0f9c1f2847919a90f9e1f38ce487cb0f8c128847719510f8e1f0847319250f86127847118fd093e127846f18d1093e127846d18a9093e113846b1885089e0f78405185907be0ef83f9182d077e0ef81ef044e093c5e541df83be300a0f7c3e103de11a45c843e1879e119c5bd43cf87960ffc5b343cb86720f945a8433986720f8c59d433984720f845954239844a08e458a4225819a089458040cd842a0334576419b8f52066c19c42fd8b8204cc20442f98ea611d40b385eb091e0bf20d7c1af093107360d78a79039a0f3c5484215835e08541e58a7a833f067c17c4485890a0be224ac19f092913fe242849489fb341c68d44e39a0a346a270cd071a31137e6828d1889b7336c67844d999b633ba26bcc9d04ad13566398c8a89a731d464444d198e63222266cc4918c1132e6258c5e8993308461b44bd984630da25dcc23187112c61258c0c83b72e140ed44a7970e076a252cb5d16e1128e5ad8b7089432d745b9449f96622d1224ecb33168d002e0058b208937002c58f449994f208520d7c499035e294a24cca4f14cd08466b68210849b35ac10842319ada35c2111cd6b1ae101c60388b0883d701c4583400b80e2002c58541bd83d62bba038c499044609341188071037a2ada24cc1eb15e5125e0f58af0842335bc10842f59ac20bd217ccd5105f112566a782f8882b353420a44919a9610520cfcd29033d1216693819e876b34941da44819a460ed21d9cd21076511fe68f83b288fb33841f3c47919a1095e657825684a732b4129432f99560cbc1f38cb8865f0cbc663447988ee11e465283e7196911e61978cc288ef323c239cc7b08e33194237cc5108db30fc235cc29080b304c1fcc1df17fd092e5e8824a848f2f3c123422f979a08ba1fbcbc9044d077e12783f707f22f1c0ef8bd687f30fe45f243f787ee2fca0edcb9703b5085e5ca821684132e4c10443fb971e07ba127c469049e0fec5c6840517390fee1fd8baa88d32ddc233cb6307ff2d341f2cb3707c72c9c1f0cb1104732bf4112c0cd15d1085654781cc819b0f3c0668239044a2abc5468214819b033456d43cf94ee0f2e5278a62836327940d8425b93c606c2108c25b04220f8c6bd42118422360a12dc25b07960f8c6bc43cb842236020cfc19f1a7a0f94699419f833e351a1dac3b51a760f9469843b5833e35121d9c3b31a720f9469743b3833e350a12bc25707ce) (ReplayFast.packedGroup 6 0x224226dcb8b0cd62e22038c4db00e21d84581407180e22c6a3b0cb0d161e2bec4998af88ebf30f41248c3a8ebb342435c8d0a896f211c47444b3896614f225ac6a30896050a08fc4b5096e050a08dc11f023623ca3adc82d12fa208a3acc1d30e5a10823abc8e504660b4416b475595ce102446e8b171632179457c83fe85af23940f682d68e9f238445a85df0a8a15fc22e41b391be113c0d9474d8c7218dc314474b8332065422c432d919a19c4256832c8e9323340d68671095a196a161c8df10a20b0a17bc79105ed1aae42486130aa216c226cc8e90a5e212421344a58cda13dc27742498492239216fc05505bd0b5e15e82b68367237c33b81b2825b1eec16b4125824a04b413a42df83e20b7a250c4a509422d7c5b08b57169624e45a440b1898202c425f44d794ea1a0c04041e1888a07821f1c4d707c5095e12b83e2845f095c26c4209841208ba0f5c1eb1635136e0388b1c87c71aac26d42518d5633b2125c2510b5a06c40eb83e2848f091c2d6824b181d1d1e1238c0a8d5b091c604432f865e1ab2129cc9b04a51cd603d87348d8301743e886b08c4321243e3862083fb07f409a841b0d811a5e2568696889b113447441e783ce23a228ac51511b9195e32b88e08d23017c348459d85a216722d2c2d10b49037636680dc84ef017413b46b986a21ae21eac2ed046a06fc1ea468d8d1a237a0d7c1af11c100263dc80088813125c204445788ae23823a2c8b311251d0e41c8100854b237421d883905491d0664c82528e7f20e421d86fe8c77177c31d473791ca0fb403e85da8e6b01f409a40dd889203720b2c8e1032a02840b2473389ce05720f4c8e901521f1c42381e884430c5418d809710760882398c27702851cb617882f30269176e284850b05e204d213bc05700a6176c13b472b89ae1362394c22504720d5c2f28af88e373204388c6ad192a0cba309c5b70c251c3e338865a8e1b0cec474470b984a250c613447d88fa0942384c44f0e2d0fbe1f788e48dfb1b1441d882c8def11644ba845a83cf211c0f346f5909206a44114241987a090461d46d991c22d2420586d596a62da233dc8dd087619ea2c2c07b040d01e603c8a4c853f1aac2c2416f82de0a7c479445391be149442a841112fe114a201cb6f08062d245a946d3846e0f341c346c183aa08d4289451d96be191c5b04097812e147446e46b9869e23a40a687fb0d711afe3558cea8d7b0e54276437b81ee00741bd45cb8d4e172a35dc8e9085a25dc21546b98006057235bc6a708791ad641c882e8bc321540f44097812e239a22fc2e7185d04fe2f0813f11c10df646f866f08bd0d961b2837c826f1ecc4718233056d04ce5868b0f026604dc0a6439589e60e522abc1c511cd13a6274896d09d90126024814c886712dc2ab844b0865098e4718263128a0992359c7a90f6223d2358c1c70cb210f22c0c25b0b01121612d848487cf192420681b10b5a075c1f344d78c92135a128c40d0c920942281c25b0a0511fe12d847e87cb075c2068649036216b41f28cfe865f1924197449783ae125a1fbc5ad07ed08be2d6822e879f075c0d883cf16fd091e2d68246896316b425841eb83ae07aa0dec1d7037903360d881d7019901c60eb807083df075c2d681b103dd077e0d881d70b5a077a235c1d7036211aa1e5c1d703620f2a127c1b10b5a075c12742278362075c2d68227188110160d881d708091abe0d881d7079e2de211cc1d7036208e2112c1d70362089210ac1d703620852040c1d70362020219cc1d703620ce45aa449f8016127a24ec00b093913fe12d84fe833f096c0cf449584b612521dac25b0769120612d848089b7103426d44d9881a1362129c64904a5095e3248c9f04ad1ab62068cd68d57103466c420b8f62082a0e3c1c711c51a5e32f868e803b03c400e80f68d2b238c0e282bd0466099206fc91d0311037625585630a7900ae06e80df026900a646e837901e200a401582aa8d27100c59a8b3c8d23018422180ac8c8f192c323815c8d1f19cc2b0865a8d1b043449781148d17238c119827504d11a2622788550e251a1e47088b50a5e117229dc8cd0a751a1654584fb15111a0e2578a4c8bf7238c627833d0bf51a0606b867f832a062233dc667044119d60d881d7044a0d5c11c841d15f519165fe8c0489fb096c681861109fa125424082f509220ca4322445788ae261416d45ed91d2211c21386a50ce906be33885ed035d19d632c865d835a208a32cc6c30d8e050a2c3c8390b0d195e31c848708b51906362882889370b4411982828017075c24d865715f21934320800a8caf07ac005464d8bca2b92206cccd0faa333a0ebc8e715562ab40eb809711b9096e20688e8836306c421f825a8b5b16b4471464999461ecc65046459ae60842320c1bd00e118fe20e8ae68c2f221443c842689cb01cc47240a7814e02942724515823214522bac7270ae91526347869b0879139e30b83fc84ef050c1ad852d04ed022e2a488e0810f23740a181f10a32021a041c0830116139a31dc8b70b5518d6241826a8a9f13d421b854f0c63259c260457191c2121c2b8462f89ee13e447a462d890609a2315c15d088a02b2275c4f3090e13aa314c2d10f8208ec2d2853888cb123423246278cce10ec155462585a221442ce462190720b0a30ec81f1032222230dc4f70cc6))) (q (q (ReplayFast.packedGroup 6 0x203a146c23300d20a3207ec10901f9206e0dd81a9082d20665c08216869313ac1ca8348902f2c5c3e2480f985e1f7a404c357167d200e33584830555200615484268fff0d5c23447f584660a2613a82888a4f149c3fe83448fc3121c3f045d18ba21fbe23f87eb882a0ca23f4cc07183109e646f81a904f11f9e11987928fc730bc3ef8c568f230c9444a444d8b4e11321cfcb0d161e04cc0bd87e285130a3414481d1073d1cce5be82088c17298453a868508d518260ea81b4889b113439945ad869e0d440a641ab886e1c0208fc11f0286112c0d545178f8e233428b45218c16182433585ac8a2f156435a44738a2e14843c84141828216520efc1df03de11cc1168bfc88e311c423947e587261c2a2b2cb5f0aca2d821adc8e9116a0d6a3dec17501a51cbe2d981428d6b1b1435a434d85520d34191432d8bde0cb22d9c16101a5110646e85b30a3611022dbc8dd0b6e10d41cb462b8d421fec214440d8e5e23a2153c19f082a1032151c2a7029a31dc1518c7884071ef410144eb89d618aa2e0c66b0311114e46f85c108a503f607e858c8fc717042e3815c8fc30194031839509de259427547b98d4a06a2348c3950d22110c3b5c96f09dd1d7e5af8b688e5f22fc0f3472982f60572341c7b70e2d19d62ef88b50b55192621f80f08c3f1ee40ae4191831606440c4461983be11ca2eec7f30ff223d21adc8e906b6050a2d6c09701ed089e11388e88b1b1c644b2871c8a7b062c0c9818889fb112c29e44658bba119226dc72f02b9124630f8619084d103617a83290ba10fe66798cfd0ed50d862488328853f1d7c1b0829e87cf16343418728865f1d7c2c68683065d092e3af86830b1a092a1d9c36109f9096e2c686830ce9075e2c686830ebe136c1f341b18ebe163434184db04b6075c20686490b5a06c41fc83b287cb1d7c2c6868309b60f92239c75f08e50f3e341858d079d13363af84cc86671d7c19940cd8d0603320efc6830b1a077a235c6830b1a11aa1e5c6830b1a0f2a127c75f0b1a1a0c26d824e880b1a0c20246af8d06163435742398d06163411c42258d060892040c68301010d5e2c68356867316343418338893f163424f400b8b1a002c5988b4685eb0d8417a432986c20ca23efc75f18891f762c68b2e8f8b163459647c38ebe311a3dcc69f0a72259438c435b86b614b421347998476170a385c7bb08961c4a382c6a9085915fe48c82b68a3f18dc2bf431781261082113c8bf09b1026e3dd851e809b026c210404b862e012c189804d062d07be2c6875f0d0607bc2398403044d1a4e3e388e888331f1c20c465988d211b623682088c7b114408542dd85ba0692201c70b18210d861b088e91ab623046ae436186c22382092cb590805048e091812500d103e61db83bd01f2267c44746218986257c26345658c7a05b447040c38aca030c46f45958126143a2c6cb23027e2c921f5c8e116962d5c349407980f2238a05ac58f0b2a139a03cc79b0f720fac472807d00f624743108d4917fa17ac35d8799027e23a442a869f089e139c05480b511ce196438c807911ca106c0ff83d503fa04dc01587050e0e10844b0858c8c43113c31047b991d2215434f88e5057a08cc35d891d0eae113c38c86210d920ada3d7c6bf1a011eb641c8334819f09d413340c7819e031a237c46f07ed1eae47381c5076e0c6a3d3c09305411e9623b847c8f471a7c38c46f58516244c14646bb81de042435d46d596be05ac5b0465582da2cd45b08b3d0da903ee07d81170d75188647487c105a2215434f86bb02121c522c6c09311b9135e04a80f4893b1ecc15b42418d0629d43428224842b1a0c10a407991ca090464688e91092139c05a84d91696195468e86bb022e31e4032806119be04fc591833b19e635742f586cb0f4621fc20c86f50c42166c2c6875115ce01cc57c8b0f189e318c0de8a6116062c5c0f58b2d165e12745a184a116ae076c34984b11702085c356829f04122df43cf835707fe135c03c82148f47152406e87648f3f2cfc5a9876e8f3703b408286ba87d723a43cd83eb1092139c05a879f110e17ac3b286cb087919565ba86550ca610623d0c44f0f761c7a3cfc04f00aa1b3444186f487d71e641f588e28f3b1ab460e43eb91ce0fac09f86d28cab19545ba46cb8d961b340a1479b8d3e23a23ccc8e911c214bc42484e6842b1a1410a479789261e0a3c9c8e5123a0ada3c8c567083d1e36191899107f91e2e1048b6916f91e261418945050908d611a88888f0f17ec38847858a5e1fb21f0c09306250096132802504d90cbe26d832f03ae16b40d883e1192d082626d82088497136c12543f789b60fda10bc4db042d129e26d84a683b7136c0ed41ef89b607ba0efc4db03bd089e26d82268ef323a445a84d8846b261c44941cf846a073c0da477790a206a441747758f8e211c416403988360db41b14035807200d407b477391c219dc297848708ad160615481d50d1223a2265c83b06de04041edc43b11b90a7e6028c1f07b612ec62384cb18b61344637872b190a137c3a0829f0b01196e256865f0cb51dc62058b6c8893112425945d5961a17545874739984a1ce4613476f96d62cd4234476d8cee14bc319476b9a26337c24c47699a12342c3fe875c880311044b084008ecf00140ae403d807a0c6a3b2c5e90bd6050a3b1c3bd076e) (ReplayFast.packedGroup 6 0x58620d854c81a70e5444e406d8ea60ddc3a8814300da23740b080d280db3474472806d11ce0fc40ff88df058a0bbc2a643779a3a239403687530ea205d416c82c511cd0b6646e81f11072103a162c8df07e207fc2a682ed0e6906de393842280db347447287530ea223a403682050e6a05d4037814280db1d443a9899b11d21f1c0f386c51a3a01b447088df058a1aa4472884701ae0ddc3dd82d909da1c1405d8583047605ec390835911c613940ca84b308f601fc2538395057618840ba86670e6a23740db850c89db02cc3b544b39a3a237c06b8113022a11443dd88e90d520b6215cc2bf0572046a252c6e904761b9405842c59a3a02a4162880d03cd10be1ca815d091213b21a1c34311d1043e0a186cb074e10bc0808395098100de01b810e80db1df403640ef81da03bc381449d8b0a01ec03e87350836144a207c5190cf50b5e42887988397257c381410988f6103a056c6cd035a12ca03ac6d10e1501be42387e480db347447487c70212014c3a887531026238c4cd8249111e202c40a806f00ea01b42168319039623941f88897015a0b4416b40ad892612940ff83f1015a19e42ca849d0f521ec43e0835d0d7916560398101072a16544b384c083971eec14e40ad815a072c24e8100911f129c084c8e90f8e216415d41058212041438341ab83560572409cd1d0d9a204c1ad41118222044c01b888e8037044c00d810a821b24b408645fd8bfa195244ec4c70982120c3d98264912f01dc47247cb902e107432a43438f9621241a144418cce11023d0c8550f410b2647182c907760714136486187d22392281c4990a051abe3578732835f02a40d741a18b2606823aac8e706de0f861f088e684c3025c130473b896e0e44213852b11bd18266798ce919fa0fe468b8754821303bc084842a8393182439d81c887671b046378c8509a21d0412b8c5718d632041d945fd892e237c57d8b030bf91dc659e83eb16b21dc208fc393023d1abe10a84971606205c59f83390ba108261e582088bbb2d2c35741338bba3422097cbfd10c1049e5868b0f0266237420e88df025e049a31ec6c5108e18f226bc8dd04ea144426b463d8d521eec389437791be1eec0ca863d0e25068e1bb81a2912b1b1441d836f0ee9210e45a84870c651cf639288430e31068614881a08c13164c39e81c88a6719cc299439788760e5a01ec03d0625090e121860891270ccc2684203908a22ec101488f813a05322bdc5f70baa05720c9c1930af5221e2c9845c910b0f4416e487f81ae0fc41b14127824e0532007c0910132003a43dc3b507f106860d088f48bfb17f443cc64d102d21ce1e288f28bfb102440b85fd0d0521c611f86b68f3f1e7c68446ff887620e436586fe8b4b1c9c2d2486b96d2085a33fc6ad0cfd21a621b84f50981219e249845890cb30cc266460b8c1620b6205846e88d711ac205846e8df71bec41645a791d21f1c2d3485f85b6217c22e460983f61822431c5af0b9e2172430cc1105ce11c22d3c8e111d222d446f852f05c61a1c2d3885f815e036a36ccb3d0db1036e1fe84e701b60572118c2310421213622882d888db12bc335862081cf1eec073420988da2134104485d8476187a415c07711c90f3e02f83ce8fbb08ec29c844504b91f163ed84108edf1d1c60e475f8a5e139a382c8e911661c12111c22304990016002875e8eb31b6439946c781020ffa33fcc1d0cb730cc360447f857a11fa2f1c0bf0cfd17662ec865a825b113c33b812c89fb2ff419444ab98e23212194c3fb05ce203a008cd11065100165a588e1105600143b7400f8022003c3ac432d8cc20cb209bc13711c911ce3e585e308e5129e36384ab09f9091e253824683b7076c12344b1894e12c23e1c1db096108c617a823084470bd411144cd8f8613323c6c7c318b91b063e18c5a83d707ac3ee407180e21f7210bcb83042d1a0e58c87c487af23a446083d711c1157e33e868284430c6c110452186a614821c1c7650705145e42385168893157c22444cb86da132a16fc04f05bd1ac602d86c08aff016c02e86b082830bcc0a0446588ea119223fc57f11c9073e3c688e8836f06dc0e744338d8e10ca1fbc47f07ed216e1a7850c8bbb1774685485991d214b420646af8d5e0fda3cfc7f31a151a465b4846c8ba317443cf43cf80c21a42104c3cf04111f9635487e48ed701bc0a140ad872a1dac056435786ae119a23fcb350d5d0a9e240847f054d17e61c985f88eab120419444d991d222fc35387c909b1123e247831c8bf31aa404d42538bf2094a334c66b01e519563aa87c48ba321345b4420b918e20d4334820a8b2b0e541d384c4882b1c4468a8ce7090233f40cf8d1105ea1742002c357000a19540994329833e11fc17a841504620ca4108431b91ce0c6c4918314817b02f42ca4683914a19bc4b182ad0d060c9242bc1290a8a0572427c96d031921362058b4a87b33424685833b06a20d3c1ec484b91d21a7c07e842c907b298457388dd14ea1a141f34141817a0502415cb4b16d21dbc415851c82db0d3c18d416b96be2d8428e816d02d6101a1d9c71104a20ecc66f8ce6906f09446804739812604d212fc5930f6e097a26dcc25184e1ce426d48338d4a1a22415c5cf06ad13a622284e88fe31fc43174827872a0c723c4c2a90f111f7e3fe86b888bf117c3ef48219832)) (q (ReplayFast.packedGroup 6 0x323462783b3101e30646028b35041101160e282cc806313d421b889c80430b4446f8233014609d41e183d10dea01140e88135029a00c439482b903461a2c15b811b0042086c17040ab91ca01f4007807b11d21f54466841b108e105a051c2d10fe9010e46e83790085024636a84070a39010e46e85150a2209d401380f2801f233400740358c42186c30384f90521008e11f81430d4a10f4370858c801f23a428b88e511d20c44007807300f6024436484b911ba008c04b8093040e036c32f85e704161dd405188310c42181c44c862e8047061447488dd112a211c0be81830122239403d8023001e01cc15886c9097205dc078801d01ee010c21f88dd0d920c5c0548035015619cc22780ff070a114c208868b0c9e171c241862109e62172055c317015205d446f8531035e03a408f40438e6a081c06d80430d9a1dd405580a30f8e20d441883130c9e238c31083550ec5008e364821c801f2394048807b11d21b240c2818302fa087447288e9062201cc32f8091056a179c15882b30d9206140c184b902ee0b0c31084f509ee13e400781110b0a008c25384490866194446f88dd017a14c442387908047197c31085e711c603e429f8175043e0a5c012801f004606e40a182f908ca07041458165099e0aa434488de843f145c14d41118eea1f1c105883109d9003e47280730972197c161862101220ac415a85e711d2238c07c853f06221b240c2818302ee0444134826302ea0a5c0dc829b0876003c21988df028611940e088e10682133c287826104b908760ff8201043a087c36681750f8e145c2b088dd11be042c0d78531015217b2161c09111ca0ac415a85e711d2238c07c853f030a060c0bb848308ea18b40888263052e05d40dc814308660a6e46e889501260dec18b41b98f9a1a942bf411191ca024415887350086098a06dc07b0d921cd410380010cb902b623d86208123179c06d811105b21b1447288e3030a060c25c8233015a02442b0864f0ab2237c46e81af0e6a144c15488e9108e0c442c687210e4a1f1c10584750c4218bc1ca83550fee06e2048c0910f8e23a2048c0db02220b6405688e511c608cc36288cd030a060c25c845d0d8a233404888dd053620e4161445d8e6a144c15488e9108e20bc2c686e90dca197c23a84be812306bc18b88df015219cc04842d98ad2129a056c0db022202b4472807b00fa1b1446688e3030a060c25c8491015a2394466818503060b6432885590ace06b446e80010e6a02f418b853111c202a42f688e905b6117440a847285b3036c08888e5119a238c0c2818309720b6439a829b017a238432f85ee8923237c3398561001e14ec22782d911ba1dac38544738d4a124216cc0ad11ca08cc36288cd0002144c0a182a911d2211c2c6882f0cbe11cc25241af862e02f429881ae822301cc472410582460442020c3b7046e010206dc8e50bb20b6446f818503060a6c29882d911be060c0c2829b11d21f1c32f84b901b601cc3108475017a2384256832d0ce20c5c05481750d9611ec32485e7030e1a3c2a284c110d20de40ae81050d3610aa14dc8dd05360cb404b87068c93197c06d883b1072130447245d98bb2238a260c07311ba238c0c38185097205dc121868f0e6a1304049864880830f341d6403b808200ec39445d984861cd2298c0bd0a61036e46688e30306198447280db04861cd416c88df017a176447040db8ac2237c329865111ca198427984f909ea238c0c2818304861cd405e831711c202a447488b50f8e036c22e8845107e082c2c947e5838a0a52121c1bf04851a3e16881368a7f238c119853e8cc3237419688e10cc223344718185030612e414d80970bce1a3c46f850f11ca1cd40df82428e0f143c4704091889e1c1a026c09100990bf65878b0d16be2d842b2864b05f9025647383b70b5a05b415080950299070e154877882db239c0e1816c8ebf1d7c474455791c60ef42ab82628f3315943cc47cb91be144439440af88ba02bc16d47b1847a14223ccc40b0a3a238400186d502991e460948545039a187a394c8df0226242c08a470f8bee1ca409345ef8bde1c3a0e9c1d307591b6609e8b350db10cd61bc883b066a23723c7c145062d1dee045823a8cb32cd432c476b81521c1a3a4c3e1026919664708b49081619621c7c37f071e23ca3a2c72704b91c2e09a841b062d0e2e47381bf07151c1e46f885107090e861de83a1112116fe39385be8def23a442387048d9b1f1c42388228cbb1f1c423865c8d7b22cc3a2898711111abe388833d190102b63e881bb089602b2188c8530f7e0c420e5c1cb0e0d14ce15486a90de9069616981a4877f0efc43943e785760e6212dc25b07ce23720f5c1eb161a01c40de8ae715ca24c458741118222237a256c5ef0e91047e0d6811e847308e43574439887223721bbc05b10e10b662f3837680df017416c404f809e01ba056c04f0159110622088dc801f12b4299400d801a003a2ecc6710bb11ad637b88e08417226c10545fd8f9617f234ec0150026049a34bc019002e049a2a0c83f0a81165613a86f489db0a443c844e59072154417d44b3877a0992207c8510d69066e3c787b503350dde466869680db239403b837700a601b43a987510f76103c3bd869d07060e54257831c881f01b44cd834306ef01b43a8875301ba050a162c2eb0a99) (q (ReplayFast.packedGroup 6 0x634148823b08f60d4a037c8e5034a237415288e7108e030435280010c2e02a40378734854b239c47183b705d600040dc8755083d0a36237809107ed0a262e0810884c709d431a41d3916a0ba20d2c8df10aa1a9402a837511ce12e44714197876e074a0b8c6850861055e53a846309590556432801d08e5040610a826315cd014657c84008057196c24b801d88063062009c8e5043e0fc408088dd019606940c8807311d21f1c0cb802b05a207fc03e807f00f6058420d88df10920d9447183d5046607f40638175009a024c0548013015205c40aa8157003a0a2413a82a48027037c335818f00d2004c1e1828711e5004e02880130d1e03742a3828d11660be421385cb02850a3614682a906461f7c1504051851222cc0e7842705520a3c02885ad05410a964598801051d069609c813b00fa07f447141018202238a0cbc3f107a2065c1c681a482030f5408082ef0e69040641c83f10eae23a4015810511be0c9c039866707e207fc347843b00fe0a8c25f84750aa21b2c0808063072904160ff839110fd00ae1f881ff11d20db41b7895310760dac46e807d00fe01cc03d868f11c60f5411981fd00561724313854f090611ec08288dd0cce10ec42482a5012e146c210815d01520c8418f8308820b237c1c881950a6e2214082830d061e099a25cc13d068112b6404863f0811085610a88170d061d840e044a58dd61632085c10b11bd113659a878b089a102c5a587fe85cb0fc41724105820a237a0e8ca750d0a101207fc2bb0d790056168801503a203fa149c6c90f25041614b829302090b0616087b30c4d0c9614883251121041e3ff864d0861040e08181070e050fae22383ea80931eac01e8048893f2d4c43540818102205c34187610d8d10062008b030d06098c57386c6868b10244048ae7083a0d145724261893e09820edc433088e12841f581da826b17a409a40cd8802033224bcc350d81124661a878c88e730d4266446998661e32104c7470411119e3a38c1e88bb1ab410444538d5a307a10bcb6b042d11365b5873288932d5c5b741eb83d62d02005c1eb001501c60388b40888f01c45a1443380e2002a12dc25b08cd10c612d84688813096c59f4215842a1022215c215092d02060408408881b1134474406380c61032182c30511bd107e39a88e487b71f3c1ed43b38f920eca140c54b05010cd629388e880df0bcc3c7405d86da0cd2029c05500b9013e029804e80af015c037400d81a20032086c05f02191036309851b0b15101e1fa88e484c3128413041db9032076a130c26103b50b7e36882de8803020424b42df88960b7a0a6c8e11692102c0a640918aca1a742ea809087ff124c45f876c87e7106c47343cb909e1e421c5c3cb07150f9620088dc835708ec0d543db8a561782110c31b07b608821d9c6cf0d6d0e5e2d686f6871720b42ee438581520c5a0ebc3e503ae344a063c0c70e150dde28187ea836706cc46f405d80ba0aec1bb4085810a1c4a1bdc43b01610d162f288de8683218436943398d9615da188c0a901421034470430591d221242d3430383860a0a109c8e10cee14a410942e1917e1e5a16cc23b04ba21542238538859b1b6c373871685871f043c9411391be04544268112857314bc47442b18fae1f12151c6310989020e04184430b610a7e11183f304610a6e41f8831105d005e00b801311c60af434542818a520a02086c0670c8d042e086810a84d71f440dd87d30b6506d622781b484d322dc433426391be2be420e818684c31dc440c409d91be02fc04e421f801e239a10ec09d11bd011e0ea80470de9086e5a58b52841312ec25e8403183906b61048a75010219540c181ac841301dc47241f58d521e820d9c8550365070610a83fe836b1eec27841af8d8a1622002c0050e6506b65ba86d90e65061e5818816830b07d40da413582ea0a0420f813511ba025c1c5417d827a178a05cc0b901aa0d120bbc8e908562674218416588761d0a0a6cb5716d9047e41c83968233304417388208223175438740ff8466165207cc33d11c503de0ff868e81e321243c2409d813a046439440db801e239a055c6c50fb9028e2228744810b021438e404582ba147c2458632806b237421d8412805b11d436540298d962092010c0a90e51003e007807b11c9003e010800f0faa239403e841b11d2233401487530ea206b44238416805323a4466872d0faa1af2010c5e7030a05dc47488cd015615642b088dd11be008444a8514804302ac2b088df0ab2237432788e500fa003c03d88cd11d201cc20d87d5030a12e40bb8311112a008408e801d01e6025c016873500021b142a1843f035a11d401a402191ca01f4007807b0e5a233447480ab0ab2237403b831100e6298410a849700e2002c53a8685019a17f45a184a1107a2cfc092856111be17945738afb0672174410b82470c9e352420d8c630faa061c0c2817d097205dc1518029119a0a8c5308215092e01c40058a750d0a03342fe8b4309422cfc09288df0bca2bec19c85d1042e091c3968d4919e623a420d8d1d18c61f544718c4f0466008447088b50ec632343ab8bfd0d5a337c32c829f1a120f64181803080533044471823304ea028c0e282bd008a09ac182876309062294310802909ee1b142a186b2808b011447140a3989e34745fe82e70d5a132460e83331866) (ReplayFast.packedGroup 6 0xaec0dd88e105f2015c36588dd0876199c24988b70bbe238c11e88e7076e12bc474818d00a615240e380d282ef0d2c05481768623238c473807b00fa1cb41e1873506220c5a014c8dd00ae20e4014447988f21aba255c33d0955134e19e84d286e3237c470867706090c060ff828706e20832028c68514ea298459e808100a10bfe17f83010e690f9641c83e48acf0e543fb856688a7298453a81d1020d00ae229802a8aef13442404569817621641c980848a071ebc281448199be1c3426d848085c323a442387c70f761aa442c807505c1159e3f883948acb09b439a444b91c61304139854684d309a447042f599be0bd2086cbfd180a119c02f810d067611bc19484f0822f23a445a87c70d8a211c3dd86a90e0a02ec249885904761c7c22584450576057408b8782836f13d40db45618ed211ca274c4f509d115661ea8734836f11140db454b867a134c07c432d95ca2984342825b11ba1e2c3488b7508620cb45a54547857a1f9a24ac33b0929151600687348a7f01c4108439991d210642ae85630576136447483990be614a2133c1c70906099a29dc849068e0ffe36584e4842717c4109411f8aa219942da811e859f23a426c82cf07fd07be5308a7503dd14de3bf842683a329840e844818cb61252116c86502aa08b432240f999be33cc3a087af04ae138c0f58223036212043088ce701f21c6a244c7ff0c7e122222fc45f18ad10be257842e895323a446f88e1068e0f6c02a81d287b7237c29b88e0847f23a43e383db116602ec11f84a90bf114de0d98347035112265308170836b122427981b483df1a140f7446191621182298cce906c110b6608842c8a2f13cc310448f837a344428b423f889e23a43e3885107b622cc35487bb0bf21c5424786bb0729074e47486a511d208fc474885503a50abe46f852f10aa113c33b82ae85eb134c38d872b05e90cbe19e832e820310ac080452983521062293c2f901ba06ea28dc8b7057608d228bc3b503620a7a28ac8dd0cce047a282c3f107ea1d6a03ac2bb0efa01d2281cd1519ce06f467e822309ff34441da81b089f31d4c3a886cb0b0d13c66028491095a11ca276c1c511cd133667383610c221204266426b85f209aa22ac17b0ee6195c28680208797028c16e87dc80231ebc68a848109a61c6c3958ce704a233f4008439b8cda11520ebc1d700150b761e588e0833b0e6c0ce412384b61e2a01bc123006e09d20cec19d05b9061e0c3821489c3347424044d59a2a0ed2209c66d0cf223d218ac37f10fd02260448412854b0c6c1528314865f134c2558472830f19340c340818102193406642f599ce094417a861103d60cba266c1b10446067c251c4e319e5128667382f48933304417384c8892b1644239c72b0e82137c3d781eb1a2a0cbe11184810361093e1278c83065d10ce24c8d1284a30944270436184a2340a17ac6bf1a05093621984a2842310cc25041eb9a9213fa0decd49092906c66a48360801706c40f581bd160607043418b3d024a20643ce865b18de32143a086bf1a022d4c3c58c051832203c62b8c6b19021c446738cfd1a2e0ed43f5800b094212c422e833309a21cac271819f04220bd46b94211842209341fa88e484bb04a423940678b860972031c06700c513063f288e2881f01dc47243dd81020f7200cc551081d005600c801483a7074c474425b8812096a1edc3db11d1102610a8408823f047c46e43e5908e1902042c08510960572189c3e5062503360668816897f0ccc269411997fa0462114c8e1117e08a43bd44bd8d461c7a209c09f08250bce17988e6893f23845a4840b093d003e00788e684db238c0df851304de09b225dc72703c112e600584a1166a07aa238c51f1085107e5fe8c1105ce19fa20ac5fb08290466602811886d70dac47241ed8e421a6438c402788562c0c20f840503da009a1e8c3d108e1049e2fb85d5024d12b66318505003a31ba248cc6309aa1344637833d189a0e72234c8490ebd0076234801d0921125e5af8b61021a192c42e447f84761e8c0ae447391c2342c3cf833b0e4e16fc2c687b70fb21f6c443446398221dbc210425d84ba1c643e0878888bf301c60c845e885b0b9c30c410d96c204345af442185ce196a20fc8790429049e3b3812687f72ff427e83fb0921100e4718c4f067a1e92200c11108d50dae0fb836a86f313e427b832485d31ecc13642c586ae113207bc0f711c908a647088bf0a89086622880a90b461a3210bcb4b05d102ee47486a9108e10b405d81e683db1024326880880930124205886a8093202410b403d83fe0fa4162402796a60242012c8e711c60edc1bc81c5057a0c8401281ed007a08a40248027043108360ff820c87cb071c0e281ca87c3203c24843238f521c8c380421796962d4c1918216804b07141db802481231e2c048844c873b30141ce43dd8d0a1022174c80905d10f461ee846a87870bc4121416183fe05821cec46700550dae472823308fd0c8e59a87fe85e70bcc1f0432191c607141db826c863f1b7437d426591c607141db8264861320ec1b7839c80a301440abcaf911be29d45308685080a055a174cb5308990a9604b83e4850b237441c85b6834b0a144a4828a818323a4037c6a50d8601bc423858c80df01bc47388e309721c9439187210e4e238445a85df07a6215c33c896d0cda))))) (q (q (q (ReplayFast.packedGroup 6 0x212c0d5400d91c6003406081a4805723a40cf801107de00ac46e887d1102238447488e5119221d444181930cee19b446f8103033a03641f2410391d2237447188e108ca239c02b86cb0876199c0df8102832700ac46e805711d214ec008802b11ba238c333888111c2119447388e50876237c0df81928207119441c843b0416057401a81030a921ea40f8835d03ba06820dfc00309ea09743d981be84bb237402b843b0e4e0ce20dfc4af037d064e008888310ea15c401580571102238423286cb10fa05744748549034900ae015807711c900ae0088883005602fc061837080571b1400883ef10da220c43a825511c2045c008888107de21b4441887504aa239c474819f095e238c26d8cf319be29d464688e51192082c68e88e110fa2dd4631833d05121ecc4af87a90526000c27a802b0a5e110c42483fd026219dc343402b989e0cf43428a7516ea2ff4470840b14c210ac5a4824d0f86237c57d81930bca02043ac8b53088e3014224886b08ce00ac22e886509a6164439587410f5e138c0df86670cc62b9c099860b04b90a4e627833d09b633cc47488e108ca1a145fe840b14c210ac5a4824d0f861c340ae854904ce237c57d81930bca02043ac8b53088e3014224886b08ce00ac22e886509a61644395874109be1ebc68a82a71a2233f4673878702320ca41e1846b00fa1cd43de8ae68513318c26d8cf30d0a29d45fe88e1081629842158b49049a1f0c2a7870d02ba00d457382150812111c3ac8b53029a3014435846708ba2194248872b09be099c46f8afb0bca182c1fd84fd0b221d043d78d15054e344467e8ce70f0d04c60e485930262108a0dfc245076e188444e8483037e1514345426788d223a212ec4fd08290956470857103320a22129c47b0a2d00d621d866702ca00d211bc46f05fa0fda0d1c73f04ce189a0c7c2bf031e068a091c2c5083a0bf45738122802323940078011079a09141f688e711c6142428582f10e69026e17c86c501ba026c3518382843f1eec22782d70ae60194217402991c2122c31c86b4802323842ef80110052087c33b80c111d21a1c1a3885508c2082c36287c703520a6c12f421f90a20374474837508320d1c3dc40118022239c10f423191d21f1c05d421f87da01f403d872d0082238a056c72104760e5405641ef886e06da0cfc8e10bbe22d44278614802300a400881c711d1004646f83ed0022035c47085df033e23a40ce8116838f017c36288e10bbe22d442382dc833b13cc0ce41a591ba015c397419f802200a45ba88df14c210ac57d818707da01dc53a868503a20d143ac811917fa301406b86c504160b9c608844704221f0c264814d10321e7443288e10bbe102c5a48c63092212b44748cf30f8e22d4423884b11c6313c1ca833d18ae00dc12b8cdf0f5e138c0ce87dd191a1e1c6738611004611dc097846f166a114a0cec47b025206642368188804733cc47488e10f7e1edc646847d07f20ed40cf823106ee3424685879f04ba1fe420940118022067400880290d8a238417c81bb11d2216405788470576008a0cec029009e23a2008c02905ce30445ba8bfd14c210ac46f8afb030e111c10887c30992053440c879d10ca313c20f8d1d11c22d2463188e90f8e02bc45a88471072237457380770326179453a8759180a3234008419391be29842158afb030e2cd459e418d966a0d5a01bcc63067a094a006c8e5006e00320bbc52f0cee11c206fcb53000900a647280df0052238c1a088e681bf00a4471803711c60034014403791c219dc1f480f7095e153c47082b90bbe08f41f488e7070e0f5c47487c71092217a006c2d107d203dc46f80d7072207fc11e828705fe1e4c15f80df11ba015c313847511ce1bfc1c383b70ab20d941d78267078a00340c9803681bf08f416881ff0f260afc17f810507d20a1c10f80d70a7a0da41df819d075a0ec418040d38cce153c265837b02b900a601488dd107223a4057c6c50ee900a647288e3046e0fb447383c300520f3428587348053034c47188e7076e00a411b88e90f8e212416888e10cee14bc45a875f084e0ff422b82a900b2126c0d282970bbe1d3c1d280af0c2a000c35c809506360c2412a829281a7034c472401199be238c19e84d10e5633cc2c887410f5e138c6278a611832203c62b878718d61824008847d1a1211dc1e4833507a1034e47388df11c60f0c06f86c51a3a087c0148c6315f6237c2f2807711d233cc6278b7517fa29842158187088e08443e181d11012049440c845d06661d64602839d191a034c57387c70eb612da06fc1410e69034e471833d09a2337c2c8822f0e821ebc27188e108162d245ba8c4f17fa182c27e87870c1211f423b8b3503dd00a647288e311ce0edc01488df11d21f1c20c85510aba237417c81a90d9600040298309038e0bcc39a403582ba11ec1554029806a00a447487c7017e0c42014c2f900521f1c4744035843e238c11e88e7076e036417c80d3032a23a4257807b00fa037c45987c70e5a19ac01a83ed00f608f4473807d0bb60f041e3872d01b2065406f83b7017a14f40c78735040200040df828703520c6c0ec811b11e605dc394403591ba015c21d8551107207c427c86cb0002014c2a48735038e143c050889d012e1ca41ca85cd0069034e17c80d311d21f1c06c831081a7237402b855b03e2) (ReplayFast.packedGroup 6 0x49440c8bfd189e1a145a58027073a301410887c308ba0ccc333800d0e52058c01f8b350006041c62b828d09f900ee46e8839087602dc06280c900aa0cfa015c8df0042065400f8b7517fa29842158afb030e111c10887c319be2394473800d017e179403b85e3013a29d40e88b350cd612bc03e807b0d0a03343b88161180a206468e846708ba08b44748cf31166313c1ce800318ae13f41c58ae701d61ca405481e680073234471825311ca0cbc386800309ea153c31087b309061a2a010c01f11be239400688e1009a003400f88e1116e177c10588df0076237402b8667087620e417c84930d9600ac68e806d01ae00f431d861d046a226433d8515018223242ff87a90e96116c1c08020809b013402fc05711ba1b1447188b705f2124c3dd82df034a0aec351863b04661e0c35883bd05320ba40d1404d817e1eec47486c511c2177c0cf819d108e1f72024c0d10e6900ae01d8057003e0be436588dd107210ec33388e315f6237c66f88e511ce08cc4748cf3033e01246848d0b095e1fec129839500561da431087b3052e18b2024ca6115ca07045ba8bfd0856061c22382110f86053440c845d189e0ccc47188e108162d24646800d053629d434283450eb230141ce832f18ae097427e403b91c2177c00f88df017e23a40ce8116803f239448e800d0416318c5ba8bfd14c210ac46f8afb030e111c10887c319be323447288e7003e012446e8ae50cce10ec01d8077095e01f403d8a7504a6238c627868507ba0cf4092881908ba0ccc268872b0036107c36285910e8223a4423805f047204643c38ce706c218446798cfd09c606f411181b1076a34446848d0b0f3e1c343fc84bb014500ee01d801f009223745728c8d11ca2dd4026807714e90136471833d18c62ff4530842b11be2bec0c3844704221f0c1738c110992313c19984d10d0a1b1468e81c1001a0d140928819083e16444748847095e017c11c811918ae026200dc8e30466106c46f80d7032a0e4407b81fd020a189c050808f009a120c00d830d061e033a02fc66704a617dc2ea80ad0c3d00ee68e801f0092237441c88df11d20a6c53a803b01b20f9201dc8e711ba33cc6278b7517fa298421588df15f6061c22382110f861a1457281c1068a049440c845d0666065400684af0076024459a825a80772374471833d18c61344627843b0cce337c6468bfd180a0e74233859108e63424685803b0192021a024c8df18c62dd45fe8a6108562bec0c3844704221f0c66f8c8d11ca239c00685e500ee178c53a81d1166a19ac257807d00f61a141a2818d019a1dc41298049180a1174233815509221cac02f8d1d0836058405e811911d233cc0f286c5095a211c3a087af09c6238c3c3849d19ce0aa43088cfd0b1a06f43938223067613fa02fcc8d17fa2dd4530842b11be2bec0c3844704221f0c22e8c0508ce055424884af18c608345fe8b7514c210ac46f8afb030e111c10887c308ba301423381550922094c0ca8c6319be323404e88e919e6313c1ce808711c6017c19e8494841b046425680f90b75021e1298c63191a2394471833d04661204001843709ea153c13a84c70f6618b200fc8df11c2177c10686c5003e2374333843b10720ae406b82df11d2067c423819d0476163430f86a509ea021c25782b485732bec530801f15ca07041068b750856237c0c38c8d11ca003468e807704090ad623a84c6840b0b9c5fe8a610856111c10887c3029a206422e8c110f3a21946318a750d0a0d144718c4f0eb20cf41ce81190922164462b809998d603e200fc20d0d8a23842ef88df191a239447380bf00ee0ae468e836f095e01f403d841b11d2067c45a819d108e08ec314858d0c3e0aa4001854f0f6604dc47182b5040a161406380930152026415083fd04ea1a2c3ef801f05150ae65ba8cdf001a2cd4144420d91be2394473800d0572237c47288e7057e34741b7820d05de0bb439a42bf96ea239403b800d19be323459a82888573237402b829b0526347447180f70ab212bc31382ef08ea041436580d3033e23a214dc07711c90a4e57288dd16ea2ff4530842b11be2bec0c3844704221f0c0a6881908ba23845a48c6319be323453a86850812238c6278759067a0ccc1ce8c0509a216444748cf301f211cc6358d091a16315c1a784fd0ff61002144ca610856237c57d8187088e053440c85e503a220243ac8bfd04221f0c22e8c0508ce0554248872b0d0a23842058b4908a611bc19484ad0e821334131cc630f0d09762378b35020d095647085df11d222d4133885683bb12341a441bf89be1e1c28141ab923a2392066c0cd10122dd4226823915ca06362f2818c8343313c23c41938466098a0bbc5df02ed004623d84f30af9003600688cd0021040e57383f681df0be435383828183237441c8667087200d2046c8e900021a9c39a8385084d003600888e5001a0fbc473808c81631b5c37982fa811b09141e688e300fa01ec2ed400d801a067c474403d91ba238431b849308b620e405b402b816202340ae400d8022220447084650056003400888e5048a00ac408881d103e201c44088e108ca21d4441886d07de032c12a803d0f66257c07b823b094e072c2c680ef01c205740a185bf02ea1614161403d80220fbc436888310ea00ac065825511ca204440e881f100e21f44738371007a)) (q (ReplayFast.packedGroup 6 0x46409981be803f313c19e88e500ee29d463188510d8a337c6468b7517fa2b9c00f8c05023212b43a087af09c61e1c673861119fa06f411181b1076a34442198d091a1611f41a780fd08ee0e7c0978b3507150086002801b005a23a200ec00505ce30445ba8bfd14c210ac00d800d06622b9c10a844704221f0c26488dd1a3a318c64688e50d0a23a403b8a750482102409288190f3a2194471801d191a2dd400685e5031a1134010401d95f2007c6028119095a00742a58c6b18ae313a010c119004100b647086770025007e573840911ba214436282390b9e0bf4431878b00ca05dc10d401391c2177c22788510d8a082c0e382e30d0e04a416c847f07a61efc26784370846171412f4005800a237433380130036015c2a881e3003e0be436580f70181007e002801b06622372002c01311ca0be400d88e701ba238c00288e9116607fc065884906de01f403d841b06c602340a181a902ea14ac09a873b0e6a08ac49e81d8800b003400d801311ca01dc47180dd05f21a1453a8b7517fa298421588e91166212401f802d15ce08541208409088e007c09285e90bbe1d9403c88190d962d2c02986a7072a313c5a98427000a30141ce80450b42168c2578552808b2be42578c4f17fa298421582f911d200b45738215088e08443e1868514ea1024092881908ba0ccc4248d1d009a165c41480b10dde0a8a00fc01b00260be4474802d15ce007a016c849005900fe4748849116614940778426803f004c474800d189e2dd4530842b11ca006c03b803f042a076c5fe83eb10321174199824116961a1453a840916a600141ce8c05109222cc6798d1d11c6082c66f8c8d00c2003400d801311ca007c03b88e311d2313c5ba8a61085600fc10a81db17fa0fac40c845d066609045a5868514ea10245a98005073a301442488b31a3a082c64685e3166a19ac257848904a601142d0867d039e139c21385670f021dfc18e406195f212bc026866f0cfa01844b18b0f0b9e16bc05a858f0a6e10ba030c3f709fa315c19781330d8a1c8c0fa404d989e33cc4748cdf191a0f3c030868514ea2ff4530832907ee16bc36281b50099018662b832f036a0cea026c23b03e9011647488b319e6082c66f8bfd079e1c341978c57065211bc5af8b610a3a190c07d86bb0f36066c350842900120d7201fc8e9109222cc06e820b05f219dc249822709b2099c1cc82cf0a5e03bc0d480451192073c1ca84370886020c3da8130805b0c9c1ff401f91c2006c0098677001a082c47085df05f2037410982690d96050c28d88c90392214422787bb0979004e00d88e7003e00b446e8013007b214436284e4805b006c00f88e311ca08cc46e88e10502199c168855103c600f40ff80f7056e00b4160403d86622372016c02d0181007e47288e30466239c0c7801b007e23a41688849003e34740ff80cb06de15641ea8287032201f403d809305de031c1b182a106ca02a41c6806911e60d3437a401f80360034473803f16ea2ff4530842b003e040422382110f86239403b8157024a206422e8af903a200f45a58b53000a3014233815511c6005419e8a75095e313c024cc6309a22ff4602846719e623a43428cdf191a29841ce859108e603e46848d0b18d60d443fe87fb18ae021c1cf84fd0cce040a01ec8e511c608cc473801b007e23a400f82d10cee14bc45a81c310921bd41fe8297009a12bc03e807b0092030c0c4803d0cd63474129836f0ab2106c3ef87a6807b2394168803f11c608cc00d800d11ce23a40e1804d095e318c19e8b7517fa2984215801f0202111c10887c300ee055c092881908ba313c19984d10d0a2be40e88a7519be06243358b35024600f2024c8e9109222d4133852f0b520122026c15902b60a0a024c177081900fe00f801b001a238433b88e9068e238445a852f0bbe1de4182884904aa15740d483fd086e110c36580e901c20ac411a809f100a1c0a00fc01b11ca239c5ba800d00ee29d400f85e311d212bc03e807b0cd621240b08d1d007e2b9c36284e4807f33cc5fe8a6108561a14040844704221f0c59a87711032117459e825311d2337c64682250246301423381550922008427e803d169605c4086846f0daa021c627401f96ea2ff4530842b11ca02fc03b868514ea020422382110f86239c168801b001a23845a4814d0816177c33b81c310321174474825500d614bc0ce8061088601643558ae7044a10243ac8c0508ce055400f8a7516ea13f42378b350911007e00f8d1d01ee12bc2a7403d99e6094c47282d118c632345fe81c311c6313c19e8233073a1bd42c882970ac100865fe8491180a119c63184ad01f231ac62b8c4e803f1244602846719e623a46318cdf191a239425684f101f21da46358c57189a08cc14b828a8037006c48e88e48037008400d801f11d200ae02b88dd05be0aec17c81a50d461b1421e87bb107210ec33388b3108e028c2c186df006a02dc06487ec8043237c00d8021003e178c33584af04a623a43dd88b3108e02ac118401b80422394473802b11ba00f468e807d00f6006a01ec01f005623a446e866700ae237c47282f90d9600ec01e80d9009203040fd868e807b00ac01088df095e239403b8a75032a007c4748cdf11ce2dd446e8ae50cce094c67988b3022e00f405481e6807b298421588df15f6061c22381c107ba) (q (ReplayFast.packedGroup 6 0xb6207802f15ca298457d88e3067a318c0018c4f16ea10ac10a8447029a206420f859105ce30445fe8b4911c2102c12687c309920ccc2688a750d0a0f7464687590e82046412b878711ce337c0168ce71a3a0d8430888e90f8e22d44238b3500c211bc097804d0a0200546848d0b069e0f24679811103ad00f6001843b10721b143808727038e00d2019c487002100be001802f002623a2017cb7511be2bec0178d1d191a01dc0018a610856061c0e88204805f01dc471833d18c6000c6278b7514c210ac46f8afb030e111c0a68819083e1644646874105ce30445fe8b4911c2102c12687c309920ccc268825708761b1441c832304161794002813f03a220243ac81190f0e2cd4030846f025e013467483610c22337c4748501038e22d442380151a12342c3cf87f908261e440e681e10b7d0056128848e800f1f1c00340038356000c0c180048007001400188e5028a238c39a83c311cd000e001807711c9000e002802f02720054001852705f20374474803f116623a442488e5095e1cd400081430a560d0c273877f0f02209a00ac003008a23946278b7517fa29842158005005e2cd429f87c300e20144092881908ba0ccc471833d0d0a29d409d81390006239c0198d1d002a080411982d10d1e23a467987c700f22d2c64684af02fe05cc39a8243008e00f45738057003a144457c804880af153c5a58cdf17fa2984215853f0f8601c40288125103211741998c630d0a2b9c079801d00ca10fc60282a308ce13cc0868576808b237401ec033007900be4728077005e000c09688e0805f239403b8c8d0006238433b868514ea0b444718233067a318c5ba8bfd16922984215840b049a1f0c47380331a3a313c002813f06622b9c10a82410812111c0a68759093e30141ce845d01060ccc3a088e90f8e01ac0cf81290386016414582970eba0bd46358c57065211bc59a84888007239402f8005005e04ec09c800311ba199c10088e911660be401d868f00ae1b2c46e88390cce10ec002813f0c4e011419c405f91ca313c5ba8bfd14c210ac46f8afb030e111c10887c3000a00bc59a877110321174199813b0272000c0198d1d11c60804347807718c6298457281c111ba015c5fe8a750d0a189c12d847b08ea02443658c05073a0594041857b071613f462b8c6b191a152a017c003005e238402f88e4808b00d4043808901c6180c2d5402f91ca00cc473800300ee34741494003800a00bc09c813b11ca08043478b7514c210ac46f8afb030e111c002802f166a1dc440c8bfd189e00cc47288e3027201dc0e886850bca29d4066839d180a239c67988e9191a08443e1845d066602fc49a821d19be347411982d1095e1cd42a781d5011a000c0a7815102a61f2c14740039696018423784fd18ae0cbc001870d0cce13cc022402f805e01dc472402f99e6023c3d4895f0f6602644738c8d19be313c5ba8bfd14c210ac46f8afb030e111c10887c3029a206422e833311c61a140e88a75068a1d641ce8c0511ca23842058b49017e00cc1058d1d000a08cc3478b3503f612bc0bc873500c200bc23787cb09fa18b462b861b065e342468588e90ff21fcc09984131192080a047c8e30132239c6468cdf189e2dd45fe8a610856237c57d8187088e08443e1814d10321174199868503a229d41a28759073a00cc68e8c0511c2102c5a48b3500c211bc27e8c5711d222dc05f8005027e12bc0bc854f011e0cbc679408f9a12342c047870c8133239403b8b7519be00cc68e8b35191a0a22047c34f08a9023646f8b5f02d6052c08e8728810f20e4333843b055611d4087403380662392041cc63067a1642019c2d111c6239c0ff800507e2156409b84af0272238401986770a9e23a43e382548067238c00288e707e2156409c81ff05a204dc257803302ea237c082854d11ba189c23a86cb01a6067c474407982a60544181406594c229d4342843080c32bec46f868508a501366318402800b003c002402194c20082022c2a3087e1c341ec847b023a19a4261402d94c20904102401f91c2177c36288511342082c06e84610cee06ec00f8465091a148c43b8459039a163438487b70b2620c40e580ed0a3e10dc2e281b680431a14091401f91c2177c06e81bb08ca123443b82da800b00143e388e8800b239448e8004803b2d2c530821514ea090420480de8037113c362854310a2082c2ef88b50cee14bc230889104be0de444c88430eda123429488330d4a07b43db85750b1a03c40ae83250b3203541cd401391c219dc009401988122d4a003c4190aba158c07f4005800e0014362801b11ca01dc04d821e800f006c00388dd0aa20014362866703c60a14428844f11d211fc2578252801b237400c88c908761b1441c8323023e154428a85b90522082c47085df05aa164c44686b5014a238446e866703c62144362844f034a19dc0e680e50e31001e00e8c630036001442886c5001a082c1738c1119be323447288e716ea2ff4530842b0d0a113c010807711d233cc00f88e9089e2144362820b095e1a0403e807b0cd6106c12980bd0e6a0794471849d055216042ba858d0e7a1edc23f8525061619bc27b85bd000d007e57c810102ae07442238125042212c440c84c90f3a2194471833d09a21cac627801f083e10ec20e82af0aa220e400c8591042e0df419188c90e82) (ReplayFast.packedGroup 6 0x1eec2c188e88023239c00a8003000a002409e800b11c2122c31c813f116e022c22d820b09161b143dd82f9002219b433c879505ee0ab441888410b861c7417d80b309690056002800911c6002c36280cb06de0bac09e88e1091618e40bd813f116e022c014845b0332237c05487bb0d2623a437b86a9012a0474089400b90563234474800900060b9c6088b7517fa29842158005166a14fc3e184c9027a01c40a688190f3a2194470840b16920144009875900c2301408c849108de12b4131812f0e82095c00280090016323468e8937009a33a41b0861107f2128c153400b91d2002c0028009028a051c47282070029002e004800311d201bc0058005110221f443a83a9074604f4470813f0d8a201c40f819f08ca129c0a181490a5a025c32b88e704760dbc18988e280170014004813d16ea000c474800b015e20e40d6811918c6238c5fe8c1114c210ac59a8071029a20643ce8c05095a313c62b803719be3474173853f0f8613244328491045e239446e8ae7067a31ac03b8005001204f44708c4f19be102c5a48b3516ea000c1738c1117fa298453a86850026237c57d85e5049e092c673836109461822005c0050012002c4748145028e23941038015800a002409e88e511ba0ea41d583a3028a24dc01e88e70f66159409b400b991a318c0018005001204f45ba8b35105601443ac81190f0e23a40cf868511c629842158071029a2064627841f01060b9c6088bfd0a7e1f0c264879d10ca0cf4268874104ae211c53a806f11c2102c5a4813f04161b1400983db15f601842f2846f025e11dc0268ce906c2184467983f909c6337c005802315ce1f743338277074e094a004c0050302239403b8008801b146415d4009801a000c010800d000608fc0018c4f16ea29842158005001a002468e8015166a01c402881251032107c1738c1117fa14fc3e184c9066624d466f88e7191a1b143dd868514ea238c46f8afb0bca02fc0e880cd0232315c474863d0f8e22cc354884708a233cc37b80bb03ce021419780a902f6342442d811480432374135802b11d1005600186c504161eec002813f11c222dc24988e9108e160c1e582290e4a0f4c23d84f3084a19b433c82f6801300340108c4f00060b9c6088b7517fa29842158005002a2cd429f87c309920ccc038800d00a2049440c841f0011008600188dd04d600ac4744009926a1eec62788e316ea04fc3628c8d11ce337c1b7802111ce1b1417c87bb027e053c45b812d0926237c34988e9022e079c42c863d0d52211c027858302f600443ca862307ce01d4228821906b6002440f863b0216047409081b90b320ef41ac8397054900865a58b5311d233cc11f863d0f8e22cc35488470146125c46f845101761bdc0f380850f1602a410c817b0232042c08e850d18ae0d641ec816d065e0ef403685aa802b003400186c511c222dc3dd8005027e23a411882e1022e18f442380a30f22160c3ca84dd0cf21664056400d80ee238c19e8c63189e000c1738c1116ea2ff4530842b001a2b9c10a844704221f0c264833309a21a1453a8241068a049440c841f0b22337c117802d11ba2cd4010811918ae00dc646878719ce0d8430884a3037a088c0d884e100062dd400688dd189e0b9c6088bfd14c210ac5738215088e08443e184c906661a1453a8241068a049440c841f005a00d40028b35004204646318c8d0f0e238c19e859118ae00dc66f8ce706c2239c30884d1045e128c0de822303620ed43628851089e23a400a8cfd19e5005600a8d091a160d3c3fd87fd07f21e64026812f08de01945a5815102a600bc11d8066806b004c474402f8cee12bc3f0402d91c60cf46318003189e2dd4530842b001a2b9c10a84470d0a29d41208345024a206420f859105ce30445fe82110f86132419984d111ba237c57d85e50472046462b803704ae32343c3801f025e013467483610c22128c0de822310f606c200fc8dd11be179457d868514ea2b9c5ba8a61166a0e2a006c077000a003409d8139003e0cc41038667087620e42a886c500c600b409b8625095e02b2016c6c5107210ec38087270069007e471833d18c6000c6278b7514c210ac002800d166a01c453a868511be02043b88819083e16441738c1117fa14fc3e184c90666134457d8405003e2b9412d80910232315c01b8c6b027604e4333843b107232343c3802f005a1ecc47382330006081c47482c30f8e211c257849d04a60aa419580aa805f337c67383610c22000c362883911c60cf46318591189e0b9c6088b7517fa2984215853f0f86132419984d104ae1a1453a843b0c4e0594380847b0af61c9c1c5870d025e0bd40268d1d0a02005200fc8e3067a318c0018c4f16ea29842158005001a2cd40388a750d0a237c04087711032107c2c882e718222ff429f87c309920ccc2688afb080a2cf42f282c50232315c01b825718d604ec09c86670d8a007c6468787005a337c67383610c22081c474813719e616942578cfd04a60cec00a401f800629d4530868515f6101459a88df01022cf45ba85e5058a046466f86c51072238c19e8c63189e10ac03887711032107c2c882e718222ff429f87c309920ccc2688c57006e095c635843b0c4e1c0423d87270e1a32343c382f519ce34741b0801e805b347407c401f8c22181400a400d805e00b4001801f0019)))) (q (q (ReplayFast.packedGroup 6 0x318c530842b14ea1a14005844704220064471800711ca000c002801311d2211c362883905f61f1c11982bd116a13b4333856d0ade07bc2ef884b0a3e1834018860e80332b9401e8b751032008c449872b06622bec2ef84ed05ca082c33382bd08162cd4196846301061d04023871b18d601d41c58b0d161e1a7434b85d70ad6064c12f860e802b000c47288e3000a004c16f86c511d2211c11982bd000e239c13284830c4e1b9c2c686a50e62119444080268027000c47288e3000a1b144748847000e237400987c70bbe22d447381c5002a0fd401482c7063e105c00d82950d2a1be406188df1006010a00ac01314c210ac53a86850016111c1088ae7007a000c47288e3000a2dd440c802311ba0b9c608833d18c6323466f80190006238c47288e9000e22d410587c7000a1b1442380dd089e14bc33b801b119200942578085109601541fe80150ace05d42fa84ee8033237c57d801f0bca08e402887e9007e012439580830e82011c38d8c6b00ea313a009c8e3067a318c00188e5000a0b9c530842b14ea1a14005844704222b9c01e8b751032008c6088007081623741f6805711ce00745a480190f161dbc01f88e9191a004c2548afb003e17943f4804901061d0412b8b35006a00dc635871b19be01140264031890612ca012c8e9116a1f1c42388df0366113c29784af0cee158c20880550ebe02e40ee8278803b23941f680110081001e4728077003a001c17c88e30006002447487c70006013c42386a90d8a0f942c6855503e21b8c15d83b2800f238c001800916ea29842158a750d0a002c0ed83eb10322b9c120800711ba179410b8209166a0094646801d1696238c47480031822039c31e88470d520b9c362876f15f6007c2228cdf092e16343f48c4f085a1bac1f0805b0fc60684163872b095601e2012c8e3003a239c01d88e507da23a4471823d11c2239c1db87c7003a22cc00181c5057a001c0be81410cd612bc00a80310f26094c3e08025108e02ec0d7403b91ba199c47283b70006071415e823d00ae23a419082650906189c36d86f10dce0044257872d05f2014c0188253007607c40ae835f0c560882013c8e9108e1f1c3ad400d8006239415e87930cce23a445988e1032a00bc13f827304fa0ef43168027027e16ac0068606804f07a40af401d91c60cf46318007169623845ba8a610856000c4728c8d000a304400e8afb00da12e41f588190046021c207805714ea1a140138c4f0ede224c21080830e82095c04088e5010e000c47180050d8a23a447087c7108e141400383e500ae32345ba8a610856007457d806d07d620646088b4b0d0a103c53a80270ede313c21080830e8212e4011833d18c6224c12b80890ada2cd40f78061092e11bc03a805c81032b94040871b18d601d41468b3500c1020647487c70d8a211c282808101132384471807b0082239a043c8e5123a021c00e8afb09722984215806d07d6000c47288e3000a2dd440c802305ce318c19e8c1115ce070400388dd0bca085c3b7803f191a103c00f87e90092020c3a0825701021c6c63587e3189d021e47288e311c20fb402b807b0082239a02ecc6b0e36020200ec8e9000623944718005108e08cc47087c7000e1b143d688dd017e00741fa8417015e1bf447385630b3e1bac38c86250d4a14cc016881b0a2207e40f9820f02ce1ce407a401d800e23a400188e511c6001442388e10f8e1b143d688dd017e08cc15e84af089e007447188e111ca015c03d804111cd0076105801d1192239c02e80850c02083c00a85e3012619ac159850701ea094c26b81210c5a14cc0f786210e7a0cdc23f401d8416037436288e9108e000c057831f0a82007437586f908ea17ac38484c50f7e0de2042c20b000623944718005089e1b14474884704660af401682c30c4a0b3439086eb0dda1c9441482a30b36159c1aa83fc800f237c003855111d21f1c1f24041827a1cb4020401d91d2212400186c5103602bc35284a4800f239447488df003a02141f683f5000d021600e88e300061d5c033402591c6000c4728011027a08f439b83a50049019e46f80e711d10076472891d15f212e4530842b02020fac5ba881900062394471800500460cf46318c4f1126323457388dd11be23842078685003a118c041874104ae239c033808500ea31ac38d8080810b1a1453a8ae711ba2be446f8b4b14c208dc59a806480cf2394119813d079a1ec428582f10e69015e03e88e4808b14c4251805700ce011467984328103337c02340798e82011a03acc1108bd011e25084a3008e088c0d8806719e6174a037c143072620ca024c2e707c100de1738036808b0114024822280b70cf425f405580aa016c0e9406d8856061c080406b9a2e06f2033cd1709c1018e68b83b480bf34540de405999d233f202bcce70a0101466038466809334743f740479a3a07aa022cd1d090900fe43284d0807b10240924037901e316201ac1df085900be22588e4805b151c472402b87be063a014c4070741008e12384988043098424c401583e61cd2008c07b11c9002e040810080132394002c91d0ead000e00181830009000e00280090016000c09e88e1116e08c2001c021000a04fc004813d0016238400888dd0cce0424001886f005623a2008c0030016004400a4021800a002409e800b11c2045a00ac23b0d8a) (ReplayFast.packedGroup 5 0x36c0fb83f100ee2dd4016801100ae29d412080651032008404887c105a60b2c25786850ede001c627846301061d0412b802311be2bec146807518d61c6c473841b003233cc41b801d09c60134009848308f61a5400b83bb024e0092009c01b11d212bc33380130c4213cc19d805f044606c426a8d1119be174a012c16f0069008e47488dd064e2154333855105be01bc23a843b0c42110427980aa8017000c005800911c5002e012840711c60014001836b11ca001400188e70052237c471802b038a002c0fb8233057a0b0c03f84e906e623a406587c7108e177c45a802d0022015c16982cb0836008c362874d004e238c002800306e611ec01985210532046c1dc84c0804f14e418c82a9004d00a6473800b0006001447281f711c608cc15e82c300fe23a43e38847116a113c33b829d05521a7c2758027800608cc00283730022015c24e841b01260cd415040258036002c2ef88e9116a238c002800311ca07dc11982bd0f8e22441de855711ce130412c801b11d222d4002800306e61f1c47385df1122238c016801100ae0fcc011400b800a002c1f888e4803b138c00e400b91c6000c47381c514c210ac59a8071000a0dac53a868500161dc447281f704660af415b82cb05a612bc3ab8c11191a2d2c470833d189e0dcc00d8c630196036c015807d00f62dd401c841b19e6008440c88930046009400188e3000a0dcc47281f704660af415b88e7038a01f403d841b00461d5c06d88e1019600e4474802b05960b4c3e08027103a1a241548513093a172404981910095009e47180030eae00141b588e503ee23a43e3884704660af415b844f0f82006c474800304161b1406e859d10661d9437587250eee222c448855f014d009646f8afb00c217940ca837f03a203340b7846308de020c03a874118d60f8c38d883709c60074026803515ce199c012802b01960b4c119806904de14f409c849c804b130431683b90c420e3c08d84fb0a7a062c0d3813f02d20d4a011c3bd04da1d2200fc07d00f61724063401d80b201ac11181b100c6337c2194013886a004a00dc00511ca0fa400181f711c6004403e8389005a0af412288e7076e13041368271032d0066001800503ee0d9c18a401389ea131a003cc63067a001a002c00f0009001e173803e800b238c0018009000a001c47188e70026239400ac8e9009e1f1c001885905c20aec14c8675077a1302009c8e30006002447188e711ca00140038003057a08f447486a90f76004c42388bf0f8e0be42b44013800600cc14c8320800b239403b8c8d11c6001c4728003000a004c00a88e9108e1b1441c82fb0eea232466f8c4f067a)) (q (ReplayFast.packedGroup 3 0x23940fb88e304660032007c067000d002e00288e711c6000c1db800711ca07dc0174007800e000c00488e2800f238c0038c4f14c210ac59a807100162b9410a877111d22374157800f16ea2064205868500060014472807714ea096c3c584630106318c19e8021112632343a08257095e07dc11982bd058613a401682cb05a6015c00d80110cce008c4738afb06da106c679801919be1ebc251801300be0a7c0d884d51a22174c38d8c6b00ea0e2c5868b0f0d3a1a5c09582750a6a0b24183401391d2094c19d4007966a29840058ae5042a2d2c2bc88e111c60cf4608842b00e21dc446e801b18c6001400188e5191a) (q (ReplayFast.packedGroup 2 0x647088e711d2001c005800f009e0034003800511ca000c47381f700020ef40174001800a002c473800711ca23a402788b30f8e079c05480110eca000400f40118022004c02b841a802723a400388b30f8e079c05488e30006239415e800503ee071444682490f26007c13d8184801b23740018005000e) (ReplayFast.packedGroup 0 0x403988e480030004471800900050006003800111ce002c47188e50029))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808100410a00000200000a000000000000040008000000810000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808100410a00000200000a000000000000040008000000810000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808100410a00000200000a000000000000040008000000810000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 52, 59, 87, 102, 157, 159, 181, 205, 207, 212, 218, 228, 235, 243] 0x808100410a00000200000a000000000000040008000000810000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
