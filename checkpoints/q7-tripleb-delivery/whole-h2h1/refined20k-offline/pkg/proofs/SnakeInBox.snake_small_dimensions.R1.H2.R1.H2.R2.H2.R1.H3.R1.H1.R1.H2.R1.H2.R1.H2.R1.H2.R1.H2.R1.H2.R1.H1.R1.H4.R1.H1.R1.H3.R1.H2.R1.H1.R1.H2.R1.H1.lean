import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b232463889)) (.fork (leaf 0x1c61cc33863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61dc39863) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ba354668c5)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61bc3582b) (leaf 0x130830))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762bc568ab) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2022043f879) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xcb58f240)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba3346288d)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x5)) (.fork (leaf 0x1c629c51883) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3bc73867)) (.fork (leaf 0xea1942a835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbc5712e0)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b235c64859)) (.fork (leaf 0xde1ac3382f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2fc588af) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023c4768d1)) (.fork (leaf 0x15e27c4780f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12581a)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d63346588b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12a824))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb355f2bc)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1b43584d) (leaf 0x106605262))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x11e23445883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xd2d9e33a)) (leaf 0x10e1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a432829) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1101e9)) (.fork (leaf 0x1021e42c839) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c436869) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa25449815) (leaf 0x143856))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe05b924c)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e334658c3)) (.fork (leaf 0xda1a432845) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17627c4d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xe618c29833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1de3ac678cb)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62b45588b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x10e1ed)) (.fork (leaf 0x18624c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xcf597242)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d21a433865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x5d03a)) (.fork (leaf 0x1161a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xee1cc33837) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc05792f0)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b23544c859)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e440879)) (.fork (leaf 0x17e2bc4782f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16224446889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xdcdb2362)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ce1a433847) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c718c7)) (.fork (leaf 0xfa1d439835) (leaf 0x139842))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x11b806)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1da1b43284d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xca15426845) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1de39c678af)) (.fork (leaf 0x19a2b44688b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd65a5348)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233c64851)) (.fork (leaf 0xf61b43584b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12222408809)) (.fork (leaf 0x1622a452889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021f43d83d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc758730c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622bc54831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16e27c4b893) (leaf 0x146685286))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe35bf24e)) (leaf 0x19e31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b234464889)) (.fork (leaf 0xda19431825) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22644a889) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11762744c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1a233c668cb)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3646a855)) (.fork (leaf 0x1d61ec35863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x12622c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21a433865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x4e01c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11d80a)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646a859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x10c147) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14224447889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdbdb035e)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b633c6588b)) (.fork (leaf 0xee1bc34867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21d439855) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb5563234)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe21b43284d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1da2f4588ad) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x19626c45883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd4da2246)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c66891)) (.fork (leaf 0xf61bc3686b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3ac718cb)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11f88e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622bc56891) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x115195) (leaf 0x145683286))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12789e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b6334658c3)) (.fork (leaf 0xd219422825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023846f8d9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb155b2b4)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xea1941a825)) (.fork (leaf 0x1d62ec578ab) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23bc758af)) (.fork (leaf 0x19224444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd159b244)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a433829) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x73066)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a473869)) (.fork (leaf 0x1021e43b869) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021c43786d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16625c49883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xdedb624c)) (leaf 0x3883906a0cc19031442044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 13 3 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da374688cd)) (.fork (leaf 0x1ce19c23827) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023fc7e881)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239c638a7)) (.fork (leaf 0xea1cc2a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xb956b236)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc3384f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xce12423843) (leaf 0xa213c2684b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x114a27)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd85a9248)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a233464851)) (.fork (leaf 0x1d61b43582b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d22c454889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x120890)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61d439833) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1722dc5a8b3)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x148689288))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe45c124e)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac31823) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1722644b889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61dc39833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1de39c678c7)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x10413f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d62bc568ab) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2022043c871) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x121812)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da3346284d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1de39c63867)) (.fork (leaf 0x1ea1d432835) (leaf 0x125643274))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbd5732e4)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xd219c32863)) (.fork (leaf 0x1622bc4782f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023c4748d1)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdb5af24a)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d633c658c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x10ea1b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d639c71863)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb4561234)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xda1ac2682d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19623445883) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x123896)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21a432849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc4d82302)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021c434851) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622bc568a9) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe0dba24c)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d633c668cb)) (.fork (leaf 0xea1a432845) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x116a2b)) (.fork (leaf 0x1e61cc31833) (leaf 0x13783e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3cc738e3)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3544a855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xa611421803) (leaf 0xda19416825)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13224444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x122894)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a433829) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x6a054)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ee1dc33837) (leaf 0x128649276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1141d9)) (.fork (leaf 0x10716f) (leaf 0x134838))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1a22c448889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x10415f) (leaf 0xdd5b3364)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023fc778bf)) (.fork (leaf 0x14227c4c821) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3a4738c7)) (.fork (leaf 0xea1cc32835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xb8569236)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc35867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1de39c5786f)) (.fork (leaf 0x15e2444788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x124898)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e234467851)) (.fork (leaf 0x1d61ec3686b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x15222414809)) (.fork (leaf 0x1d22a452889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3d877) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc8589310)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1822c457831) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144858))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe3dc024e)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d236464889)) (.fork (leaf 0xca18c22825) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61ec39853) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1da3ac668cb)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba35462895)) (.fork (leaf 0xf61ac2582b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x18622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19e32c6388f)) (.fork (leaf 0xd219c32849) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x5602c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbf57723a)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646a899)) (.fork (leaf 0xde19c2782f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1a224447889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xdc5b1360)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x2023f4768bd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb6565234)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1b43284d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2f4568a5) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd5da4246)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x14620c11803)) (.fork (leaf 0x1722a453889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x104a07) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc6d8623e)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1d439863) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1622bc56831) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe2dbe24e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d636c668cb)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeadce252))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb255d2b8)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xda1ac3284d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde19c17827)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23bc738af)) (.fork (leaf 0x19226444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd1d9c336)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21c434865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239c54869)) (.fork (leaf 0x1021e434859) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc357f23c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c437851) (leaf 0x110619430))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xdf5b736c)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 13 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3446684d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc78881)) (.fork (leaf 0x14e29451883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21d42a835) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xba56d236)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc35867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd95ab248)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d61bc35863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xda1341680d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021fc3785f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb215429845) (leaf 0xca58d240)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61dc39833) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x128820)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d232463889)) (.fork (leaf 0xe61ac31843) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1422644b889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1e61dc39853) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1be35c678c7)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba3646a855)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xde13c1780f)) (.fork (leaf 0x15e2b45588b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2022043e879) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xba15429845) (leaf 0xcbd9031e)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba3346284d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x85)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ea1d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbcd722e2)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1f23646b859)) (.fork (leaf 0x1de1bc35867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x20238440861)) (.fork (leaf 0x17e2c45782f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c4768b1)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12589a)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b633c658c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4d897) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d639c718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x138840))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11a804)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1b43582d) (leaf 0x106605408))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3ac738af)) (.fork (leaf 0x13623445883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x123816)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d21e434865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de3b47586b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc4581300)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c436851) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44c895) (leaf 0x144681286))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe05b9370)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b633c668cb)) (.fork (leaf 0xda1a432825) (leaf 0x129822))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b627c4d893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e61cc31853) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1de3ac738e3)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d61ac2582b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7a0d416825)) (.fork (leaf 0x1762bc558a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x10f1ed)) (.fork (leaf 0x18628c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x122814)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21a433849) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x6704e)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16228448889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xdd5b324a)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3346584d)) (.fork (leaf 0xee1bc33863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d239c718a7)) (.fork (leaf 0xea1cc32855) (leaf 0x1398c2))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb7d68236)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b42682d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de39c6786f)) (.fork (leaf 0x19a2b44888d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x124818)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c234467851)) (.fork (leaf 0xf61b43582b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1322240c809)) (.fork (leaf 0x1722a452889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d632c5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc7d8830e)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf61d439853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1822c457891) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x146685508))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe35bf37c)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d234464889)) (.fork (leaf 0xea19431845) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b22844c889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf61cc29833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ba36c668cb)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762b45588b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14622c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xea15429815) (leaf 0xcdd94242)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de33c658c7)) (.fork (leaf 0xf21a433865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x4f01e)) (.fork (leaf 0x15a29451825) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21dc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11d88a)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2fc578a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3d479873)) (.fork (leaf 0x16224447889) (leaf 0x142854))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xdc5b124a)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d633c6588b)) (.fork (leaf 0xde1a433827) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21d439835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb5d64234)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe21b42682d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2c45688d) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de3ac678af)) (.fork (leaf 0x1962ac45883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd55a3246)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c66851)) (.fork (leaf 0xde1b43582b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12620c09803)) (.fork (leaf 0x1622a453889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x10317b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc658523e)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61dc3a873) (leaf 0x13583a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e2644b893) (leaf 0x145683504))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe25bd24e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d6334658c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023846e8d9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb1d5c2b6)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b435865) (leaf 0x105603262))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762bc5582b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15226444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd1d9c244)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21a432829) (leaf 0x12e82c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x79072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c64869)) (.fork (leaf 0x1021e43b839) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021c437869) (leaf 0x110619268))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xdf5b724c)) (leaf 0x388390660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 13 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba3446688d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023fc7c881)) (.fork (leaf 0x1101a1) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de39c71867)) (.fork (leaf 0xf21d432835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb9d6c236)) (leaf 0x1ea2f45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2023c4778e9)) (.fork (leaf 0x15e27c4788b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd8daa248)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a233448851)) (.fork (leaf 0xde1ac3182b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22e454889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x108153) (leaf 0xc9d8c240)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61dc39853) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x17a2ec5a8b3)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x148689510))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe45c1380)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d232462889)) (.fork (leaf 0xd219431845) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b22644b889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be36c6789f)) (.fork (leaf 0xf61cc31853) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ee39c6b8c7)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x10813f) (leaf 0xba1540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x2022043c861) (leaf 0x13466127c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x121892)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3746684d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x87)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de39c53867)) (.fork (leaf 0xf21dc39867) (leaf 0x125643484))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbdd742e6)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c23646a899)) (.fork (leaf 0xde1ac2782f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x107147) (leaf 0xda1ac32863)) (.fork (leaf 0x1de2c45782f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023c4748b1)) (.fork (leaf 0x10d18f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdbdb024a)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21d439865) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb4d62234)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be35c63897)) (.fork (leaf 0x1da1b43584d) (leaf 0x107607262))) (.fork (.fork (leaf 0xca13422843) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2c4568a5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19623c45883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd45a1246)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a432829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc53827) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11f80e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c434831) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822c4578ad) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12781e)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19e3346588b)) (.fork (leaf 0xea1a432825) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023846f8dd)) (.fork (leaf 0x1e61cc29833) (leaf 0x1378be))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb0d5a2b2)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21b435865) (leaf 0x131832))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x15a29416825)) (.fork (leaf 0x1762bc5588b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15224444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21a433849) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x6d05a)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a473869)) (.fork (leaf 0x1021e43b875) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11e80c)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3746d89b)) (.fork (leaf 0x108a0f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da3345688d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e638c59873)) (.fork (leaf 0x340580a012223846010) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x10815f) (leaf 0x12689c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba344668c5)) (.fork (leaf 0x1ce1dc33847) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c48821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ea1d439865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xb8d6a236)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xde19c27847)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1de33c5786f)) (.fork (leaf 0x15e27c4888f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd7da8248)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61b43584b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x19222424809)) (.fork (leaf 0x1722c454889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3d86f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x120810)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61d439853) (leaf 0x114621440))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1e22c457891) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe3dc037e)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xea1b434865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be35c6785f)) (.fork (leaf 0x1e61ec39833) (leaf 0x118629450))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1be36c678cb)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba35462855)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45582b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x14624c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xced96242)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e32c6384f)) (.fork (leaf 0xd219c32829) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x5b036)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f23646a859)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c440871)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14224446889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdcdb224a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d636c6588b)) (.fork (leaf 0xee1a433847) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1d439855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xb6d66234)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xda1942682d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xca15424845) (leaf 0x20230440841)) (.fork (leaf 0x1da2b45282d) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19a2444688b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61b435863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x18620c21803)) (.fork (leaf 0x1d22a453889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021f43d86d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc758723e)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1d439853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822c4578a9) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe2dbe37a)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b63346588b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb2d5e2ba)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac3282d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62bc5582b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1922a444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd259d338)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21a432849) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1021e434839) (leaf 0x13c848))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc357f2fc)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c437831) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xdfdb824c)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 13 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3446684d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12c828))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023fc60881)) (.fork (leaf 0x16629c51883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfa1d42a835) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xbbd702de)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c23646b859)) (.fork (leaf 0xde1ac3384f) (leaf 0x133836))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2c45788f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023c4768e9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd9dac248)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf61bc3584b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb215429815) (leaf 0xcad8e240)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x115623444))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x17e2ec5b8b3)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x110197) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1288a0)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x116620e84250166113414b43d585d20f5222bc8a9049a22b222aca0d0e99114e15087170c92190a215c6610dad105e15086490d12190a208c7f3115110264578b0711590fe64f689f107490f86493892905290f7e2a8851887bb23e447f8a6687af22dc1eb43db91e223ac53343d98772226c1ebc8bb05310f56173829287a71984494864287971b8457586da8777041c08482968773295444b825311350ece1bb837505250eb61e888e314ad0eae1a78355052d0e867738ef685bb0b7469e439f85ba34ea1cec2dd1a710e6e16e8d36872f0b7469a40e981d2312a1cac0e918910e4e0748c46871f03a4622438d81d2310a167c2cf18790e161678c3a86ff0b3c61c436f859e30da1b5c2cf18690b461688c1e86cf0b4460e436585a2306a1b1c2d118310d761688c16867f0c0c5de433d86062eea19dc30317710ce61818bb6866b06fc5cd42eb85d62e2a198c2eb17110bce1798b7c86470bcc5bd42d796da0c8c16b8b5e865f0c8c5ad432d94861f6a194ca470b890b0e52282c2813b291404e405b948a016a193c8f314ad0c9632d86de863f1b9432686b885ef03f452542df9aa21fec6a942dd9a62000469942d9810a01f216ac92b125a0a520cac1950d750b4e189806306350b4660982a118290b3e6188c330ccd070e6108a97184503a661f82b7188103865f380e117d1002e0058bf917ce2fa40e1800b05b60c0c5fc80e9175a2ef45e7800b17f62f5c5f041c397822a3c5e140e997d22f9c5d18a8b1749002e19280e906062efc16d8bb105ee2e841758b9103860b4416982d505b20b3c0058ef51de62c82005c00b165d0b3e1678b3c85b30b745a342d585b22d52169c2d516c90b461688b7483870b7c5c140e986060b6c0df82eb05e62f4c5ea8bc117862ef45d68baf17462e945ce8b8b16fa03a416b82d316ba2d7c5ac8b4d03862d2a074cb6d16ce2da4074831e864b2f5c5f2432386462d2414d8b4a86470b4c5a6431f8c4a292a181cbb3056a2ed216dc1bf05ee2e7a0dfc303063e0b6c16b82d316de2dc45b48b5d16be2d645a681bf16950c7e1798b7e86070bac5c642f785ee0bcc16f8b8085ef0bac5c742f396ee000c5bc42eb970a0a7c5c342df85a20b6c5b942d185aa0b445b142d585b20b545a942d985ba0b645a242dd85ba0b7c7798ef1163d0b7e0058b2c85bb0b3c59d42db85a20b5c5b042d185aa0b445a842d585b20b545a142d985b20b6c7788eef16390b6e0058b2a85b30b3c59c42d785a20b4c5a742d185aa0b445a042d585aa0b5c7778eed16350b5e0058b2885ab0b3c59b42d385a22cfc16982d51dd63ba458b42d580162c92169c2cf16650b4616882d31dda3bac58c42d380162c9a168cb35059f2914598400b94822c8a004c00915aa002a166c00915a6002a165c00915a2002a162c009159e002a15cc0091586002a003c009155e002a002c00514ee001a15bc00514ea001a15ac00514e6001a001c00514e2001a000c00114de000a150c00114da000a14fc00114d6000a14dc00114d2000a14cca471486298a14bca451482298214aca43148e297a149ca41148a2972147ca2d00150a36515800a851728a4005427d9442002a13aca1f001509ce4e1800a84c726fc0054253900a001a127c803000d0936400800684931ff4003423d8f9a000a11dc7c9000508e63e38002846f1f1400142358f86002a119c7c1001508c63df800a845319ec00342238cf2001a10dc677000d086633a8006842f19cc00342078ce2001a102c66f000d080e3368006840318fc00141ff8c1a001a0fec60b000d07ee304800683ef181c00341f38c0a001a0f2c601000d07562ec800283a7172c00341d18b92001a0e6c5a9000507262d380028387168c00141bf8b42000a0dec0070b3600120ddc0070b2a00120dcc0030b2600020dbc0030b2200020dac0030b1e00020d9c0030b1a00020d7c0030b1600020d6c0030b1200020d2c0090b0e002a0d0c57d0011064e2bd8008831f15e400441898aea00220c3c571001106162b780088307157c00441818aba00220b9c55b001105be2ac800882db155c004416b89ce00220b4c4e10011059e26d800882cb1364004416387c200220b0c3dd0011057e1ed800882bb0f64004414f85ba0012097c2db000904b616c800482570b5c002412985aa0012093c2d3000904961688004822b0b3c0024113859a0012082c2cb000903d614d800081e70a6400040f1852e0002077c295000103b6149800081cf05bc00240c782da0012061c16b000902ce0b480048163059c00240af82ca0012056c163000902ae0b080048153057c00240a782560002052c1270001028e0928000814302cc002409b8162001204ac0af00090236056800480f702ac00240798152001203bc0a5000901d6051800480e70284002406f80f20002036c077000101ae03a800080d301cc000406780de0012032c06d0009018e034800480c3019c002405f80ca001202ac063000900ee0308004806300c4000402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x292206dc0db1491034e0698a4881ab035452440d981b22922321c29b006510f621e8a58888b111452c444388862962220c44114b105c615b817089d30b14274419b83362932038c00300e1065e0cb8a4c833b0674526419f833e2932148c2a10c85001e00382908d47237452b43438686294a34fc6b714991a7635c8a4c8d231acc526468f859a28ba1a5c34b14a50d061a08a528d13277c52d4009801228da341c9d914b519ee3c48a508cf3278452d467793ba296a33ac9db14b503ee07d8a4a81f303e4525451b8a36296a318c631149519ce14f85da8c5718ac525463b8f0a29422bfc78114a10d96004857e86772934342898b0d6d0bce1b2833b180e30245ff8bfd17ae29240878a4b17ce2fb45ed82f317822f0c30dc61b14ad0cee19d8be70c7629245eb8bdb05e62f0405d8bc28ce3340c2d08d008cdf37d42b78df68cdb29443c18af50f0d06660cc8a4c85db0bb417782928cd7296c505871f0b8519a652b88dd1616163232acc810dda320a328c3f1052503fe07f8a4a864b1b94192464f80ca0a5a320c9a30c7f25f458689748bd717ac5b5433b86762fc2271c4e31d7518f62718eb88c770cec5f945d78bae2e5a2e6c5cd174d18e64ca897c8c673a5474b8633099e296231bc20f1532084a31ac4cb09722992319ce95134a3a5a317c14301ce0842316cda506ae369a314ccd50ec6335a313cdf5117a37da312c33d1206188e31480fa8c2702644808a4a8c1f0c4c09383148c1b1be40ee8299000a0a5a305cd17067a3452304cce319aa335c55646079492034c54680d08c0b23cc47782e30625180e3d887808c0318643c044c98992294a2ffc31b14f60c5a2fec9ed13e22954158841c8bf30ac42a0841c8be322e445a8a6687bf0f7c52d45ad855a1134210443f9492036c53d80d6876f0ac4299841c868f131c0bb8494867b1ed452843358bee18aa181c6650dad0b6e0a3858285a30edc45e8a54859f0d1c52941c38d421a8c14a41bf87da127420e40e9887e2962070c29b0b59037e34e8695052902f646e8a568017070c2f880e9059e0bac61782d1067a0cd400581bf05b60c0c6078bfd18222f045eb80df17822ff45c980bd1491037e5cd8baf01c22f0c5e08bff17fa2e8c5d280df0c46292a070cbbd17562eec5e88be101c22fd219ac33517962f5c5ef433d97ae0cf45f08bf7001630422f8c5d518b1070e6368c6b0be2316c0e18c5c8be30bac6158385072a0d9e2ea8c5685d70d9c2f8833b17ee0bac19e8be28be3303419d8bf117ce2fa46058bff15222ff219dc2eb17ae2f7a179c2d7178d0bae16b833517990b5e19d85f10bf20bac17985eb05ad17e62eb8b988be317345d445eb8bd6292c5b485c116cd17ae5b3805916d117a669180071a49179e6af80051ac1179652b8d6d106235ba2eeca571c4e240c71245379d1612c474644e389c63adc29b8eb489c7138c52d45d99dae0b3476c433f9dbe0024770433d866a2f4419f85cd05b62eb219ac33d0bb2175c19a45d98b9a2eaa2ebcb93149202445ca45d5989a29443528c4e85bf294c6a98d5105be0b0452c45d38486083c2e8c0891491173e33287ab0ea917365d185fb1749122e33287ab0915172e15a82968b93196c36e4373931225da126c24d0492227452a436986e60da414b45c583ba065a2e1c9d914b516fe0398077041916f6050808d041916e64bb8af712fd147e28f8a5a8b63292c30c87b10c5516ae52983ab052e013424445a994b6282448f89d88b4f1ad452645a58d1e29422d1c1df03c20a4a169c31b05a6109420e812f01660a5a2d0c79b04d629322cfc499094229922cec3bb052e00fc06e459b84de035a2ccc49f07de10722cbc3e9083e1656226844f052d100e20284030525164e529834706962a044898a4a8b230eac18a458f912e29522c6c8e314ad162e12182968b13023c069458784de1e0a2c2c8e714ad160e1068a85042105060a084c28773113c0a08422865b29541dc889705660cb22c0c445153a10fa02cc05914a515f66e588831b9915ee381870114cd15e638e871b0aef206414a457594ae206446f44e39d6a3adc27189ef14a915c652887ad0e3e1e1a2b7c8c511820a622b1c92312420a521a2c34514a515866438c9c848f33541238cd68abf22c456f88aa82030404525455d913e29522adc8b115c222ba2acc6611291155e74f82c51d41154e7358e6d12b6257414c4103949609ec081454b8206292a2a1c2990fae227a29fc901081103f65258a8901f914f6342897a8a77371c6ee45299c620ae471945199d821462163c4d7058d147652984c706890b2e1658eca8a330b2c76444538cfe1984229450187ce12da277c94f14b113b6346897c89d7294c2638346896f296c2a884b689b7285426d44e5858a1392273ce6b08a239b2272c497089212d427444e39d6a150c75b42cb9d8a0b2c76344e1897e296226fc7290e4e0a5226eca0b09b719943a641ff83fe0a6226cc7250e460a52115c667045611aa26ac68513010b0e16184d38ff629620fec1fd053113464fd8a0514cd130e2108ab5084512de52d81e3096d12ee528868d0f110f661ec8a54896f14d429044938f621e12245c71f14161d32244ca5306922adc1a243498692294a23fc71f14b511ee165856288d71c7c22a44698a3a296a04ec5fb0139117617282e10525) (ReplayFast.packedGroup 6 0x204e4c2898914cd204619d880f95ce169a406c9a30605202e16882969013112453248078ebe0a622f1c98b0d0a268c4bc4457996633220feca4b0bee22b422b81fd0c6116be4c589788a8716bc07042298cb21d743aa4205845208143aa43d994aa0f641eb85e30a851f5e1eb82990fae1afa402c5390a350d1e24f834690070a9c1494801894a010c18947ff852a1a5c07047fd8cba1d523fcc57f15e21b123fbca4d094a05143fb817b03311fde52684a5028a0a9c34581988d2f1a5c34982948d1705e414943eb8d161a1c14a43e987d60fa41494401925e296c200892514b11fc60ab83e28ca30c54559831887df0fbc3284589949209a42c4408794aa14e404383a48fdf07b40f582928fdb0aa435b43ff87fe0ff414947e9949a12bc0a287e3832e2a840cc47e18382071414b47df811e0e923eec2b1095e0c4a2c0c58114b11f6e5268269027206623ecc03902fe190a3e7ca570f9b20bc35143c591e60f1452a47cb91e623bc52484a500860c523e4c23b047a1b223e3ca5511de163a3e2ca510d021e4c33d47c394a21a5c30f857e8f83292406d8a8701a91efe04580d68baf39bc2eb47bd9c9639823dbce4b1cb90e767208e1d07391ed66fc8e0a8f5337446f547a79ba237923d0cdab1b7d1cd616f8d948e5b35fc6ca45e99afe366a2f2c5e90bc91ca666d8cf08e47336c67b47198baa331238bccaf19891c566578cca8adb15b464e435d86ba31e2381cc6118f10e5e1ae8c7286ff3184639433986721cd46d6433985be1cb46cb42df85be0ce41bf83971a8d0b7e16f8d8086731c0c19c87291a111c0e306872319e518362ec871919b917662ea8717198d17562ea8715196117562b68703193d15b61c685d519110e361ae838d18e90b6614f801307660b621aec36b06ba318a019c00f001a0a6c029845d0065155e37881d70c1908ae2fd833d045514de513896089af28943ee432f944a1e82144ca251321027e144809e80bb135c02e42858ada0a1216bc2d717da0cbc2ec8c0486d70b5c1b5855717dd138e29b84e28e831d0427147458a6e1d123cec7410e891e5e7348e7a8f1b399c73d478b9cd239e23c4ce671cf11e1e7238e568f0b391c72a47839c2a17323bfcdf31c0d1df66f88e068ef737cc70247759be238123b9cdc71bbd1dc66e48dde8edf36846db476d9b4636e23b5c39b1b15179e2f38d8c85bb33f416e476599fe0b72395ccff0e551d8e6698ce68ec33344673475b99a633a23a5cca71975002e0058c948e93002c64942d78e920b5c5e44749978a2f7219fcecf067d0e56766833e870b3b3c76943679d9a3b4a175c2eb18f90cc61758c7a80170bac0058c7e85e70cc463242eb8e920d9c1ca838505e60bac6164749866231a23a3c33118cd0cfe768833e85973b0c16544e39d66138a3a2ceb109c518f6757863c8e873ab431e45379d1214da3a0ce870a6d17ae74285ea8e7b3a0c2f545d79d02175a2eece7f0bad173671185cc873f38841cf45299c3e14a42ee8e2a8a5314a471b47359b261cb616f8d7c873735341cd45e79a9e0e6a1c9cd4b07250e3e6a4838e8bcb35141bf42df872e17942f38d4305be35522f3c5e71ac517962f28d7085bb344416e472b9a260b721b7cd0f06dd182e686836e86c7342c1b145e99a0e0ce21cbc729072e17a4682860b1a3117a62f48d268e5333bc391ccd90e33330c38bccad0e2b326c381cc850bab31c41c6c35d18bd0dae601832e86bb17642ea838d06d63094600835c8bab175462845d997d6155e5e28bd886472d6419143a196ae0c8a19fc3a1067e176476e433f867e3b921d0c3a10aae176476d4557867e3b8a29bc5571d3a14dc74945578aae3a9a2f5c5eb1d3614dc74845eb8aae3a922ebc5d71d3214dc74745d78aae3a8a2e6c5cd0bba38ba2e6c5291c750e7e1cf85dd1c590e7e2948e38873b0e742ee8e28873b14a471a439b87360e7416f8d5c873b179c6b5439b8bca35e21c9c39307360b7c6ad439b8bce35a21c9c5e51aed0e3e1c7839305be35621c9c5e71acd0e3e2f28d7486ff0dfc1c782df1aad0e3e2f38d6486ff17946b942dd85ba0dfc3058d2086ff17a4697436f873e0dbc3058d1e86df17a46964363873a0d8c3058d1c86c717a4695433987360ce43058d1a867317a4694433186620e4c1798c2906fd0cc62ea8c54865f0cbc1c7836f06c6309a197c5d518a50c8e19c85cd0bae0cc4191832f0bd51c060228a488bc3386c70c85e11c320f1470d45e1864e29521e8c91314960f4452941558a6a15144ee4131854205f40aa81308bb70a7c2f085da8b931b942e4407d853e020c03e46fd94a21ec430046f785420fac09d81308de70a7c05b809900f9171652680410b8905062278140853b000415383e905390c7e18f8a4c8ddf0b8c5294283867a0a0a1e9c2a107a51b6652b88df15ca239a07ec0fd0201114e49484528da31e1452840b5856a02d2290c52114b5148e2918a5a887710ec52c46bb8d7629321d2c3a514a91b3e00087ce858b0b144e446cb92962962364c94914b115ce4a88a58859b0b342b940d781ae2922362c78714a11b0e3c18a508d7f227452a46b99132295235bc00105391ad644d8a548d67239c52b46b191be295a1f1c2a102610e8e1d18a54874f0e9c52a43a98752295215cc2b907c519f615b867c8d4b0a7c03e40d181a2))) (q (ReplayFast.packedGroup 6 0x1f1433d89110122163a135c6a307a216aa0a6c0a314ae0b544eb8a510c3a29443d589090d8a293413589428147247427f8a5714a20a843ed861f0c3a0a5428484f512c2294c524850f014620b436740a389c21fcc3f287f50cce028c0538a59029a283446784bf0f562414235871f025617bc3aa829700060a643ae87670b05247627f84f514a2295c3ed861f0c3a14244b0891d037d25a638f8965941a278a48ec2a1052a294c05184e1105a1b3a270c91d0fe613824b0c13d12811f6e3ed890892a7049c1af829692a329443d587c2929f015c28e494d878a1ac24a5c04d01f925261d58316812302445244943949a12944a147db949a05e45248043094a1f6a479c8f314a11fee52c8345069213243fd86c8928f1c4c4f689e2928b1c7c50589e2921329443d589089287010c0cc459185c616424a0c2b3037d163e524858f078a24fe01f8890927b04f410549399266296249bc0030531053652c814d07c602cc074493585620b4a499c7f30d9d20ee310883b124924763f9891c9263015c525492f827224a6134820a90030f0c4004927827a1072492ca49007e0f0c06c491d8fea10ea48dc3c30335244e52b86a30f9e244a48cca510e261e4c33649179346135248ac82f122720b426f44d5903a1352488c26f0415243e47183ba921b1e6c068803f1491242e528833d12131c7c3fc49078d02124a482c7f30fea1112481c03f052d23f614a83e10fe623ee40c86ce8c37186c52848f78c4220ec06d48f594ae294c167834b0b262a043348619149523ce3d587c291db28244f1483b8c3220ec524461b8f561f1209ac13502920f8a03ac2f700ea03e205dc0bb0c36292a473ca5b0aaa19da0eec0d300f203520ebcc811906075c0ee829691cb17941758c91191e21d438143f985620fe20cdc2b1093a0c4a057c199015e066a471c20b0162083a470c2ab06352206085810d14c921560a782968f0712742fc4747889a0ab420d464b8c9614d40df42c18582294a3a0c2d706d6043c5f3464d8a6a1932319c539074915b61e283d10d65124e30c8492872f18cc6378a4910aa2f5c1cb856110ea15b21d0c3a10e8117862f08782873b22042f0839c8baf0e842eb45dd87421772294c5e10a5117963198746864720542f242df8c66205419182df1b350e3e40a838e8c1b18cc191860d19ed0e4e40a83928ed720543b543318c660cc2179c63305e50d76191863306b90bae31982ea8e6b0c8c31988150e691c6631983230e31176631983230bb10ce61918633102a0ce46df48df864618cc1cb48dd864618cc3068cf091ab18cc191856c871b18cc191838c86d718cc191836a85af18cc19182d68bab18cc19185d519951d2e005874a8f3b0e843ce44e38742138a3a2c3a10e8917ae1d085ea8e7b0e8439e478791021e1a3c2c8810f090e7e2f0839e8b9b178470b85cc91a7220472148d19102391224bca651012125c21148cf82b20f8a466c2970b2a0abc20f4061833201840cf46038c062942465c2970b2a0ab420f41c98e361c743d58a590cca1f2414a869703920c0a464c0d914f2035a463c6b916021ad23f4ca4d008609a43f448c592e21b0a461c0390ca1230666a826119ad22fe16088b0916b0d5401f83189167268c52c48a394aa023c2a083a29143296c38f8a0d0d05227e2f788aa8f03282c33287548ae3294438f8a510ae21eb45788780913b0c8c319838d0caa158244dc31511330d441a98a64912f023c048858e912b207c449c8ef0d61224652480d5150a0362109c0890486084a447c145111d162652480430786162241ec5411079223e02184af03452236529862d1b65222e3168dae910f0e84732885d0f2e1d1439e887985961d0c28c887a8e9f1d3c57c874c8e93023c524400b8c661d244438c6f110621e400548878662002a441c1c718b5220671e84011c7d18ce610814718450e863198a5286470c8c38083a090f73b5419f487985e60baa3ebc7d714a921de25f849490eb195462e4873897e10ea438c1450331012602480350c8521be505891f13c521b614a80df0c2e16ec070410f97fe043c5fe424f849e15ca408ca4d0dd21a14408486b852a158c331841684a7014c01b424984a60924458462b941a28642914037806e190a0e8c63103a218aa26ac98b09a921a615e86b690cf053c1de8296849f093c36448658a4e1492431c6e50cb21b82063c0c7052d19362a88524863f2934372864d063e2b5c35d4861892e299242fc6e50531217673a8e7709ce396472f47d38fa61b3a41ec08f1079216e72f8e7090b333543b38cd690af195464542d797ae0b5a42ac3a1008a0c8a429cdaf10a3360c6cc46ff99021bfc641405f81ae017c06941c79902071c64142238cb615cc11186de909f29640748ab7088521367268e5e9097262c25888371499212604482570c6d209e1818665104d1be664086f91905210e6558cb2843719643aa821b0dbd20fe0f98298907b0514105483b8212292a41cccd50ed2335a41bc1450845080e3a982030e9920d64c5897683f715740fd858e9067025c05a46f199021bc464145559412155452c4809889620220fbc8b103ee22a2415c645052120a633289a30606209e0e986de8ffb1d743fe482597fe2ff408d8121052d208e1488294902f37b4700407f80fe1a9240acd3f0566350215fc2bf0d6d) (q (ReplayFast.packedGroup 6 0x39f409e819b052600e4524418f850e2f5c0c742df94a2028416f436b94a2025416fc20f0b4226c2160c021003e006416f42878ce229420c7ca570cd235ec655850b192e2f0c141836b11ca329465b8ccd05e61c0c42b8ca11966182467c88c11992337c67a836f0726361c3a587610e561dac1428de10d4636ec27d8ebd1c1214347558363031e0e3c2be8d831b3e1db4457823b1b2222346cc8dc50ee21dd42f0828706461ca438b889d17d20b0216fc58b10650b0652887ad0ff21c7438d882f05290a1e6bd8a531b2218b43968daf0f42370c6eb8ddb1bde37a47008dfd1c2238341cf852911a2234c3c38e53110e392472642859bea0ef46fb42838042007c4128a48831f37843348d7b05e62f0c4608cab1b76142c64b8e0906d623943818857194a328465b8cb3199a18246648cf919be182c67a839306c6361c1c78d831b3e26246c88e090cd2142c27d850d1d56063c3168a52831f35ec4608cab192e0bcc5e1836b0e06215c6508cb31992337c67a8363071e360c6cc8de11b7623946528cb7199a182467c860b0726361c3a5876105ba1dac6cf876d0a761dd42f087871d7a36bc6e18dd51bd237f4706852911a6394c4438e491c99016e528850b09e6016c4da8a4d04221a3403d41879c0237f47088e0d073e26fa03dca510b42017631d8aff0d85016e279850b1396142c279807b0416061c65588c1048632fc04a8bfd04ae097c4da8c5b149a16f42df82b514ae13ec2838a5119d619c430c86210b42292c5f48bd7178226f40c7805b07a203fc080833d00b229fc141868113760a1438d856b047215a402e836d1c920a1c37483cb0dc21b6c52c8667099210ec160847512d6272420e428790c613cc14c87e506e20a1c72c8e5b060624ec36782b3037d0a1e27d8e091bea142c64b82d711ca329465b8ccd05e60d7442b8ca11966182467c860b0726332466f8cf506c60e3c6c4889d0e2e1ca41918d851b3e31bc32a82df1b6a1d2c3b082dd0bce1db46dd8dc50ee236bc6e18ddb0ef617843c28ebd0a1a3aac3c48d910e6a1e846eb8def1c0238441cf88d11ca2398c73a874505960a1c43d405d949a294427985070d02203424b8a5880b713cc28585bf012a295c52886190c42063c4da807b04be095c121820b030e16844de8a4b149a141c35983c501b21a3402d89cd0a1613cc03d820b030e095c2df809514ae294430c8621031e097c30e861f17ae32ac46085bd136a090c65f86710b4226f435983c501b2141c27d8c97138e016c7048df519d62f045f482d711ca329465b8ccd18b629345fe82f306ba215c6508cb30c1233e430583931992337c67a8363071e362444e87170e520c8c6c28d9f138a17a46da874b0ec20b742f3876d1b7637143b88db11b86376c3bd85e10d1a292c75e850d1d5637844e18ded0f4238046eb8e111bd20e7c6fe88d11c1a1e1c29488d31ca6294c540854b067a19ec38d823900ba1fcc52c86351012241202ecdf5115e15f43d387b5073a26e473e89d310fa01724e9c3a305661b3c2b1849714b1273607f8101067a016453f880d05062964142856b092e15a24e5c5831491272615986ce86e3139c2a98a58850f37f46f08de8832736941b88da680bb125c367856314b1016e28584f30b7a090c04a8a5700f61acc1e285bf031e292c105818704ae097c00c805b079a294a02dca4b01fe040415c8059004a29fc141828700ba226402d418f8326063c07f436d9b4e0db46d249c7949a294431083c501b227143388ceb118232ac5e08bfd18b62f5c30c8be9113a1c5c39483230e5a36424e2c3c51af623bc18583a2938736946d3816106e229924e0c7b5073926fe46885290f0e234c72989b8937b295c528861f0c3a2934528882d052a1c6c4ddca510d021eac33d49b99c9e221a4dbca1514b126d62e8850b09e6082c1348a48936720b40e149b194a218ec3618afe8aef207c2bb49ad8c3e18742b149ab8d42248c4ba49a78ea62ba43a8415394b2113c0a9884e8d2b1a544d1892312f923264648a48934b268c06f897490f73824706852911a6393472f8e710bd61d0c28c887a9343202408c811f0b29266e0968296932f1654108c20b00f608424c8ccbf0c52332466f498d94922f5c3a0498991a20e7c7088e011bda37646e2888c92f70b544b8c82d0d9d20ce1dd88328b1709042c549619492010c13480d0915f22c44578ae092a310ec0928442928720b435846738bea19ca49bc375054a0b84434491d80720c4a484ca51052a137c30e857e91db295c30c88ec90c3126c430460999ca182465f8cc88aeb295c47788950aea0a52476ca57120219a2449c89314ad216642c88390531124e2498a5089a70b0426947f5862e2ac418a41ff84061d4c0ff88aa8fe30f8447647db917a11ea3e3c49d0b211d1e0ec81db14c9163e05b80b905251386228846514b20a5c4ad893689830f04532448d91a23942239ca570aea1ac440f84de876f2ac41d4426b94b2130422140a38146292211cc61f0c3a0a520a6c08f01221f1a07dc0f9151a03ea053c17d0fe1028e09e8a57014e028c4eb8950814f028c4eb82a114ae294427a850909fe143c0a680a702f211cc2468481149a1a6c11c861d0ff21eaa11cc9d714ae1bf452589cf052a0f8411c823d14b2110c1db8747089e0eec135859514ae29443d58a510c42) (ReplayFast.packedGroup 6 0xc94279440f88961e1c22488b501c30f24260402789ee00043928a4d01c206b401340e186ea295452b88af1496294c27b89cf13da000428b89d10dc21c94526850301de03c407980f514a2165c4378a5314ae0f145248587116a038444d81470c96107420f84b1081e1a5452c40e1852a20bc3e787df028e104c1698313020e01cc02280e100b2189433945978d62163441782951136051c20e84b1119e165a3efc41d037e12c43ef48af94ae24042fb858d10fe14a244dc65f0521104e2588413093a233c3ef8445052a224e331829090df295c40e88928e4b03bc07a8145095e1072276ca5709ee145c1ba8a55000213b4392886f14a11c96392839d01bd1c963428a4d0e4a2942276c4ed149121be30e81c28e1b1c3443747258e3e070c2fa81450bb6082c1348a4889db294c1ba8a5514ae294438f8001115e08e449680f501e203bc28b84f70a061c9444d88d1125a294438f84cf118e1c7c3f484cd098e13b452c84b10cc610740a38290918f197c3d582910cf61b7c0a386a7118e1072468c65f0522051c16d841d037e088425886950875233e267846d12f9165e1e88a5101de03c407985930682015402c80570cbe1eac148867b101a051c1378a590422165a463c4af149922be528871f0f5615fa44dca570e1a0fcc47982d48e4b295c392889b14a21eac2bf489b836a08e452847d99a0609bc68042eb8fb20bac44a8c7685d70bac64748959902320c5528c6e87f7077c1fd88ce911f023c134820b110f2a9c10444c9899212fc2b9480594a21eac34d857e8c2b296c1d9880484a705ec129461194920f0c021860687ff184430a829481d3004c0078a5907fe15440ac80e890f701e40468073016921a64bf8af312e9218e6f68e631c02166c246485f98ba19c45268c8b191a071c637837e90af295419386b48b831f5436740598b820164525484994b219944d186c890670f5c14c88158fd622c23fdc7b906051fe652b89010d451fb666a825d19ad1f963d6857e8ec7238c14b475b8ec61d6c66a8cd7199a2ab465f47df905e25da3c3c44d089e16541dd82828f0b167c44d42df903a0b7a2e6c5cd0f0d0e3e2e6878486c70d8c1c743318662323a3ecc2eb19211e1e4688786873723447294393872620541cd8d8c8f7f0e4c6c447b58726361a1cfce13073d06563808194899f133c4d18a58899f133c529426f84de29223cdc4890ff515ae00a856a8ee306cc0d6882f1349103e2078413132d1d8601088328447088c52c474194aa15043ef47358aa2239a395c94314ad1c2e134888e84a702e41294703912a295a370c69914a11b6e17487d885b3003416c403780a200da1fec3fd126d138623384e0814f0fec053468f918e2952339c7f914a1192638786490d0e0a42338c5e50e05194e3df8a488c6b292c04b80fe8c430a84149439d8e160e722f3c82f105a0a522f0ca090cf1177e4f686768ba71c4c33a45d188061ada2d0c1451499166e708839e84770a5411d88b0896712cc166457d949200e406c456b87fe21a22b4c7ed052514a650688ac8a0f27d434744f38fd620a414c449785aa0fca23dc65310550fce4f6870d12c90ef61f983f505250e762ef8672817702ec524436d949603fc53f810080b717843c24025804a29340a2805a82eb29443d5882f0d32025201bc0b902ea00da0c9c36d032629921b8c38d11aa15840e38c6e850b0a143138a5486d724042c64287949603fc540854a80e701cc03b820e85072924044843e839f37f40c7c8d31c1a14a20c3ca510c761b0c57f409586de15fa046c08d0142083a03cc079012a083a06bc6e910bd001e0e78006804b295c01286b1105a20bc013ca5106de1eac3fc402580b6051462d82f3027a2f0c14188c1050e142c64b8cab0e96295c6dd84fb1d7a38242868eab09e60f142e880251cfa009c03d868d14a1009e10785d30142025465f8df50ec229245eb80d101ae1d044e28ceb004e23943818857031e0b741d98ca519421dac6f08dcb196e32cc4808ccd0c1233245f48a531b2233e466f889d0c5a1dbc3058cf50e2e14ec1c983630e521dd46c3838f064617846ce8d830bd21cb44468daf0f4237146e187a71bb237543da8ded1bd20e740c342df90620c6c44c8a52804b29443468a570ba20f1428584f306d60dc428584f314ae17441b585650ace016c09e82df00f6083c03b825f04ae009216fc07b09e6142c2e882df19d6016c0a28c5b0ba632fc0c7437181a201ea012c3d11202294c5258025078a23bc52480d7016e163c24e83d511320dc2012ca550766009c012810086e30a9c18d436f8e3a1c6c14a418f831e372c334850b0d4613ec704850d1d560ef452b8a5300b6051409e8a49106217441e2814709f613cc28585670aca12744b9896714a20dac1b8870106de1a44153879b0636083c424825f11310ef673e8df517ae292475e8dbb1af60a1c6558c9717861d044728ca5196e3334179870310ae3284659860919f2182c1c98d870e9623043b082dd0ed6332466f8cf506c60e3c6c18d9f0eda14ec4468dc51bb21dec2f08a530c5a36446cc8daf1b8637546f78e011c220e7c46887871bc237a46fe8e0d0a52234c72988871c9239321b8ca490ca20c4c068841903f2099423d889886df1c0401c8691052601bc2cd418f94ae19a43518831078a016c1bb8375031e)))) (q (q (ReplayFast.packedGroup 6 0x1084564841a94d735ec5298d910c5a1e82270c95d09c129a66cc8a4282472ffc0918bfc93a7274c1238cde94c702ec2bf4a6194ae23bc40e86b0823b04744d04a5f8962270a52ec25d02e1293e4408890948f33e43054a45878a181a213c3e70b2a109a470cc8b13e110ce1a788e0885310cc21489c28aaf155c6414a439b5e27da520c089075528fe1bf8560947b079c0f4829294770f442c248319062295a511ca231cd928e62b08cb4900b20144bc4a378ac21c5a335c66b14b518f62ee85198c7a146251acd851b3121666d789f71ba9052e0a589f6800b27ac002885893a732d44e9421b843629624e9ccbf132233244e94a339bd2073a518ccf506c51a962b08cb51991020604086a4945f162c10a4a2d896225f2429c85313ed28ae18d8a7d063128a629a8145095e0ef420e45c58b8a1b7a513c4af13b9289625889dc94471194233829680a3014405c86da8d9709e417b46478c8e195c49b465d94b219744ae86ca8e1b27b43864a218c4a0eaa50fc001047128764498238806700e40194a1b92de26b43584a1784da0f242984a0f87760a1a324c6610c91249e29a8926940f23bc40e88e8940b1ec43018afb0c7527fe3d5869914b2247c38f89fe9407247c50489468a5714ac29047a18e5a1e82500c7d5126527fe52c84db0bde17b652c8a1509e6212229fc1bb07ae17b429f49fd949217fc21f812f077503ee07d8a4a8ba7296c4f685d293f7030405f8312882f198420b495b94b21fac4ad47b38f6600223f3ca510e3e26ea1f1c13d07c51af635e80d68fa71f9c3e949f98cbe0a424adc95b0d95227e3f5855e911722ec44f487994a21a3436143fb98de0fea429cd9114a635ec316885287f7237c1fd483f8bd621e210dc21b0b9e093c41f874c87f7158443a8370829736445298d851b32222a099c14b026504e609c83fa8aab15542a8867893d733541308cd693cf04e41f149df92de19d24e5c03513cd271652c89eb052925ce4ef8a588e871d0c28c452d8a4e14b45324371938a25cc1b8439792e627141cb489d938a25cc44e47a19b761e82306c973138a18323b9cdbb0ee514ee6dd853a86bb25cc1ae471992e6271438c45d992e627142ec48df92e6237a46ec973138a237246ac973138a23521c6c97307190b5e4b982d68ac327142b045d5938a25cc2ea474b938a1d2a005c9c50016329c65e42cb93960b2a28cc9cb0a3127de6dd8dc293eb271465249f1938a32824f7cdbb1b89109e0a28535084d27ae2b186630d91279e02386428a47296c2918aab0a3519b6390866c900f1d7440349e182760f8a4efca15109127760a285350839044613b81110c69276e0a583e2867327146dd89731b220ce243cc9cb0e8a21e24ecc247197d27563d6857e93a7338465587168e471c8c1b1466b923e19aa4cdc4b112ed21be09e886e8137053c073829680cb026c032899a826704cc1f149cd895e0c424e5cebd14323afa4e4cccf0c11253e4a78a5284c309844e3c25d052d271664b8c990e43294439049c3884a2a6421046c18b1618da35ec6bd0d82093a4dfc48d1cc524761e1891c8a7b262c29e49bd8d3219024d8c3c3136126e615881be8d1705ec34547298e520c8a3e3c297007e1f1a4dac2b10a6610924d8c03f06392696524808b07862322109c145042520de1f68535106d084e1348212932f25cc5258be9021e0e324c6c6cf052904c609e81309313179c4ba497f931a25ce5e080bb17851b6652b88ef0db125ae3da8d9c906f127c41b48219036208414a4965828a223a4a1c70f0e220a5212bc3ab04ae2262106c1430419157652a88ef0ab924ee3038a4a926f1a8414844ef89de2c1c2b94905855a16b454c842491cf0a5c1578458903f2924084881e86d336941b48da691cb0d8c66f8cf491a3234434148d39492224406d83c5112d1f6609d841c8def056437b43638fb20d8a191c7d90645182e3ec860a8ecb1f643b242dd8fb20b7219cc7d90671234657e86788a5f0fbc24e8494859b14bc166481f949200f43e04579903e15e2463c15b088d22be48080bc90e7050c22784229087338c3048629108505b60b7816d084521be2a0820a900b12c4200841c8ff728542fa88a88e0b32043828c828a6314c416647df8e0e186a3e7c8bb03ca22b2239ca5708e61c9c11c46bb8d762b5c34e47a5825e0962375c7910f32299a373c6e70dd60f72276c005053101e603c8282815b296427684bf015a11123c3c3d7106617bc2044725837e1274370c0b30849192e528871f10090b0604482c08b2f16ec3fd44ed90e62962068c10701120342260ca53075613aa209c245047e2992207c097050d0966529834b15020b3a07ac78f0f4a19ea079c98313322602013c0270dc203cc38f8a5081e729443d5857e81df294c26680570681009e52b80270c3e2942013c00114ae283401384d913c624b411c8a50804f009c0778a570c322942077ca4b14ae009c05d84f706ea29544e789ed0002145c4e886e10e4a2934276850301de03c407980f514a2187411c841304b209bc4dd425994ae18bc12c8a531136015c0a3841d042212c4467859684b318bc5248a0d0f56197c23582910eaa17bc0a3864b05b60964260841d0422113425885ab12ee294c1e7881d081d189652481070505165e1d582ce8827109420f81470825130652c88491346) (q (ReplayFast.packedGroup 6 0x292405d850f09fe14342b2856700ae028c07180a314ae2834477871f1492187430f850f09ea0f8403b83d1147615dc56386630eaa20ac13080030f0d01de52b861f0c3a0f8438f8a49098e0d0403b84d3150617040a38a1c81c7296410a829701c60f3407b880900fa111442780ed036211c2071c215098e292c561827900ae253c52c8a4b0776254c08088090456213a053c051054e2acc15680e301020a4c150813d0472029c495882d1271038e05d8a491496014438f850f09ea13fc28685650ace028c149808300fa057419e80e30b01057605d8a4914960144149807d0bf6020c50682e300ae131c0ae80bb1492292c028829300fa17ec30f861d141a0b8c38f8057098e0f841f9806901960bdc1e88411115208e42698ac704b2130412d825482bb296410a83bb07561f1c17b843f0f3e057413284731151160633d826f087d11ce4048a7a81970994171810d0776033406581430f0a1184211447180920a4a10acac514b101de38f8a570c3a187c26383e1141601dc0828a490176134c07685c1052608e40bf8663112601243aa89c705b501de17e834c80c7295c4778a490c3a187c05d850f09ea13fc2b28567157e292c02b84c700ee018c418847114760bdc10a84731591018e52b8abf0ace159427f84f50a1e02ec30f861d1492131c525807705662b0c52b861d098e292c02b80bb0a1e13d427f85650ace11cc52c8ac514b22834477871f149213fc525805707760a5c17b854b00060f441e68a3b0bf622b42bb88a907ae134c32282590b02226c0318809139e234a564c3bb10e6296210ac105024e0d0a03bca0d11de1c7c52580570112041c03a854b07a20f3451d85fb00ee15dc45484d3158e29642c088090832099410a4ac787c20fcc16d8892958b0544227884e91a709944694473941a1c7c52b8a490c3a187c1f083f3158a292432b8a5711de292430e80bb14960eec14b82f708e6040a562cac50036050c2c182610b9d2b1652b88ef1492187405d8a4b07760a5c17b84730a95195e1208ab688e7000c1e88a3b0bf615dc52b88ef0c3a187c1f08a090822102423983d70cae20aa561c105024e0962560cabf1496143c27a850d0e3e01ec361879314920a9c156805100d2028c09e821080d329242c7829300fa01a447183bb087d2afe52b86190ae114be153852f157705f41494ab78286160a55ac7130f262ac233ac677162a19d231aca4b020e18d2558c6c315c619ea557ccdf0c152ab63b384ed04c12aa62008974954f17dc3a94a69811a0a5a512ca4917ae265a509cdb30ee521c619187190c521ca2402c97512f210045124781900a25d226eca59123e1372102ca590cca209c3a682050ea9137652c8a0b0cca13743c08827040b07cc1024557907223042ab47bb8f5609bc33d433f94a636443168a68801323fc50987bb0011093e1348870840b15cc127820505310b2e165833e954b20744bc45ed8c3217b254ec3bb0a952a6e1f089448def1fc430e858c83d707ac37b42298f561c1c11448238e4618a23aecdfd073d19663df8d9c83db07b437942cd84e20b32114c6590eba08a234bc69710451d5e5708756827305e409c4395817618643128a4a86cf0d9c1ca42298eae2b841144991932228c254cc2d706fd2a5e6d989f4952b37843d34a6d94da3752549c539011e083a295c5470a552a464e582928f93296450a839d0f920a52547c04d00e1274e6558cb30e2a274a53fcdef1c0129ee269858093df0a8411c43239956176439489d9064514b6083810b021214b22aec8ef0aba095e56e86be84ab095c12a889893ab0f9c51345578aae32024bdc0890429206605d872113a9170640c85c08ecb06cc0db897a8c8f248c387864687271d941c942dd85ba0e4a3b5c7650ed50e1616e876a85970b2c1c2436785960d9a3b9c9ef0ee5286e4f78dda93eb27bc6ec4331866227d2175c2eb13e9182e67d860a93e332344f84a0594f6296a1ffc3ff14a124c650d8a5690db179c43648cf94fe2942210c42114a11f7e5028a508f3f294c1e8890112620d120bac82d02e915ae008856a8ec3007c3b0467f84de1e7a019c0b9006513be2778a5888f719fc23d43298962233a0cac7df14a102860a3819481370164194404b8142026a01ec03d021207140258070951b117c23083ba9043158c4104a8b8f562032365ca4b11021b2c5324a898d3229fa543c71d0bea136e3d584da9297292c084894a8fff011402c87fe950707a4041820a8a8716d42a14a8181061bca111c7ab14b22854111421994b2195c2778219126d288e29a851a942338046f08dec91bb0eec17b408181260202191c8dd06451ece5118e6a843728443d941c98d32296450a87ab1052072410d4a7f8f561c1c2bf4a7d99be1c8a088c111149518366f08de886c718341b14a7b8a660ecc29145ed9202281a111c2230bd920864108a01052929de52d85330a4629dc20e4a798ac21c5229fc1bd0a7d29de09d83b294eb295c539c8ef103a1aca424ca59142a1fcc4908848833b067c53c819c90bf217c4f849f79b6227da538c33d0cf5174e20083e70ba514b6086852c94df18742f3452d87ce14b422c4a6d9b0629a23f2c62919bd1ad62128a95083d0ffe1ff87e48b97071403845539cd639b42a9846708ca172a300c7390e761ad2210c7ad0c010e6e1cd8e628837) (ReplayFast.packedGroup 6 0x19dc0b685450d06100448f8a5915660ab45258057098e1eac439867b077609bc0d88283069a134c07b4171847202f20b6ca5b141a1c7c33b8619120217dc294887f029223a2066c0cd11c505264b788a0826b18741ce40e594ae240430c866881a3296472d84e710b5032e4808619156202f438785e6813f0f641eb8256813b282440a407782fe2aea031c2e307da1284525805714920a9c028868d147a032c03180bb0b1e05f41f1814900f6147417c82fb01a1018e2508a4b02e2032c1538a4900a228f41f6868d055a15942b3853500ae018c04f80cb054e12845258a4900a228f426383ed156605c452b85650ace015c27d8a1900ee004c04080e5075602740a1816c81cb0d343cf88c6813f11a404f808300da03e4080833d02120eec0a1894f14920be417d809d0b0205cc33d87070b05027e1538a4b149201441f6829300ee055c4db409d85f222b203bc2a7149629240288a3d055a0fb402b84c7052605f409883e3027a0394076853507da292c02b84c702ae0f8c161866702920b2403b83bb013e0cf41b685fb013a1d3c2df40e582920d341dd81b081970a9c2508a4b1492014451e84c707da1a3415682b102e2295c29a805700c60f4409a8469019602ec037858f075a1a8c1bc82a102ae0f141bd85db058e0b0c16740cb87da018c2508a4b02e2131c34681350a6a0a9c5248051147a11a41e88057019617ec03680e5052606c40ab8a59142a1b62065c3ed08b6128429a81710ace15941538a4b1492014451e84c715661a3409a81cb00c611a41e682ad0562295c02b81ab105a25b44b7882f06de096c14f80830bce032c16784d30982097c46e8a58898310c4333866304d5096e5248051147a295c1f6837905260dec150815707c60b1c11c81490586161c31284c083570fb4250853502e2159c2b282a7149629240288ab30d1a04d40e583cd07a20ab452b8057056615b405e81ab07da0a840ab823914b2248449941ab8526020c12d81ab09d510c614881470845097e224844b12a506ae52b80bd0c3a187c2c288eb0aca159c29a83ed09a6156c45c88bd09fa134c30e861f035610c44d68423131a051c27441ab9492292c10a83bb0f8e10fc14380b504ca097c4048953109e06ac27244fd94b228544d6898d12661c6c4e28995133e0f6c37587a30cf513a638d8663126d116e2488170819729241568ab30aca159c29a83ed05f20bec0d880cb0c0d096e1568ab3149215942b3853507da128452582fb0362032c30341cb94960f341568ab31492069c07283bb0286108c22d846112a504d61e882ad054e292452b853507da13f427d8a19026a02ec2c783ad0cd21a8c150817d02ae0f8c09e83c50cce05243e3896d105e01ec3e48210826b0f445248051055a0a9c52b83ed00ae0acc26381350362072c150815714b211cc3fd85e7017a26b42fa41cb87da0a9c52482ad00a204d40d883d100ae231c27541b185f20bec44841a7860e0c2c448417384be096c14b4171898e0fb4559849502fe14bc031853503d2146c036806f0a420ab42508a4b00ae29241f9817114920fcc26383ed15661254031853502fe14bc0f4851b14ae148450c806d00de01ac14f868d055a0d1c2508a4b00ae0acc1e883cf127205cc52583cd079e015c2a3895306a613940d381cb153905ce0b988eb11e20f140d8853507da24e452483f3055a2acc17d88910196181a0d8c473062a22c438081b112da20b441789c48363296452b80bd0c3e26b44c68933117229641b7866311262714435882b028e258c4cf891111a505ce52c84c715660f4449c8a4b079e295c24a817f0a5e146c037806b053e015c2c2893112da179c4e384730cc21b220b8c0fb02020a0413c81b1034e04341dd814302e21b2c44c845b09d105c60b7817302e1234e46983d6938f29241568ab305f20bec44880cb0c0d24e652b88ef1271254e525888114ca09e41434939903a1612295c3f70a5517d630e82390bce1b3a2edc2fb0d1a01ec416882f0bce181c1b785f50bb504d607283bb00fa0a4c0be81e70269242e3d1867a91bb28544e248d38af6169a463c4d301da22a414985fb00fb07a403e48ad94920bec1a98a4e90f7022406d44a18942295a3c2c08910f51b6623988a88c8b2adc14b44a18d1a12822c0c26f01a512864808619017a108438d871d0bcd11ce26982ce88e3154446340d181a20eaa235c105024e164a207c5790db10fce2508a1684571eb419a406387da1a3403141ff87c224ca071c8ef0aee28ea03bca4b01c62372031cabf1496015c52b84c700c601dc05d861f0c3a292417186db0e3e283429a8ab3055a14bc0f48083092e05741dd843f04de19ec19e8a4b05ee0a1c1e885fb012622a41d584d304b105760a1858301ce108a0abc17d03ce055c1f140f794960eec14b836d000617ec0ff88b71155038e08281270699029e5258107081d01de5248abf00c6292c48582e3098e014438f807b0d861e4c29a82ad0a5e2a0c0f480b7028601e4525805714ae0eec14b82f7007e0eb41e2889080c72afc5258a57056614342878ac1017629240538ac10e3e295c52480bb0a1e13d427f850d157e292c4778063067a09ec33d826f0f2601dc525810700e60db440e8a3a80ef028c03b82ed00fa2a0c2fd822b083211ac332884e80ef131c55f8a4b1586018c13d8279067a))) (q (ReplayFast.packedGroup 6 0x1c7c525849d0bfe0d3c1aa8351061e1c841f68521138605740b780f70502254a0beca4b00ae12740be8721098e09bc1d68281079e0dea0feca570b4a001c30c89010d461c6c0fe85e684f303e40318a570b4a001c13c80f900c6001c2d28a57057e1c443c980ca84f31c1c525849d0bfe09e413782fb0a6a0d3c1aa872107da1c7c38d805d0a3608e42b3800102e6126432242bf8c3201ec13cc2fb0a6a127439083ed075a159c38f851a81f30afc0be80e51496015c1f68063098e14d41628183068203c42c7807701f201b41408278858b0f4449c42bf800e1c1c0038a57057e039452582c511de0f443598578858b253c1f6817d02fe16940728a4b0a6a1c8438f871b00ba146c11c85670aca00040c083e2857f295c47780070ef21ac42bc40079492001c0ca40f794960eec14b8093050d01ce39283aa80931b8420e4007881a292c1f68063098e14d400380f7057e0c8402480bb14c1012607b82c500da0afc003840d149614d402b83ed00c6131c1a0818301e2106419e839d0a1611d4346892702ba19ec149826f009201ca1cec3ed093a1252190c49d0e4a1a3424a85ff0756041c01280bb094101ce0398296858b0afc2068a4b0a6a015c1f68063098e03ec19e82810ce602ec13c8182857f03dc0038535081a292c52b83ed00c6131c1e883cd079e0afc1e88938857f127439281bf05f6270c34684950bfe051c28583ab06aa0eb40128265113220240758a590bf626b450a889b082208e207bc40d149614d41f68063057e03dc05d8a60857f127439280510d1a249c2ff834f07560eec0c086b7064212843d58a628303116c14940f7881a292c0c08057098e060c1f680630a6a0afc20e89c301660eec17b833d0ce61a34205826f01fa295c1a084d301ee1b6c16240f7872a03da15fc475057d09e652580fb06da09e408681090776050c20e841f01d6218215fc4c707da001c24e849483070fcc4a7418187a224e2089c12f024a23d2081c3b5075d03ae23081830302117c1dd8103052d001e29a840d1496015c1f68063098e05f42d282bf000e03ac00382bf14ae1034525817f0b4a14d402b84c711de0e744a78341017603c408980f900ee28f419e808300da19ec1b6826f121d03ae24e8725138617fc09783ab077612842c780f10681001e15f800707a224e2003c49100c614d41f68725093a17fc1d58089081a292c4e1812f07760f3c17d8173037e051c1e683d114ae16940bb800705f602ec1ca826f04ca07c433d8899067a05bc143852100da009c03b40078b0e19cc1ce86a313fa0cf41e2860512ce03ac38080b50d3e0604003814886af0f8444942bf89220afa162ca19141a28542348a590ad628f215fc06307da10345258a570b4a14d402b82bf058a02ec53042c5881a292c03183ed082a253c02b84c70682044c2d2853508320cf433d826f0e4a288215fc49d0e4a270c2ff812f07560d5c1dd84990ad61adc15f8a590642128405d86730d860cf43cc879101f617ec31587af115222ac47c88b90be2204c4ca89570cba0b142bd83d68943292c312826f081512660be817f00ee116e51e858f0101106629a8a4b07da03ec17b80750bf604241dd8143083e16540738a590b06078c26d441587a224e20abc3ed0542055c4108a58881b295c30c86730f59102e525805714e20bda1ffc34507e7044c1a043f189a60d021f1c3ab02e62ada1d6c5ff02e6160c31b814314810e760be8a4b00ae131c33983ad067a0dee1a080f901e2163a07cc0f9068201b4078807686f302e432142c994920b2407d41d1920207421b5c3bb11210d3629d8774861f12641a985fe85f715941f942c987a202f20b9c34f06aa05ca135c7ad04d507f60db81b50e3a0ffa0e8c1d103f90b1e2c5835f08250b0e129829284d71c743394255879e104a0b9c17304a9097e186830f0c0d083e137820e84b71ba434f425793da0f620e5ca15111505b61eb889f0531055615d8296829322642cf831a80c70b8c031413194b61c4c4f68674823f162c3c282968207022405a40638d1a29240a4806314b6047c5048257055a0a9c081840107e2102c20686790b861c8432b85830b16013c12d8a4b00a2163c1dd825f0525040e031811f02920a9c1568a5b1412095c0b681310206018c08f8a570c3224040e541039496015c028858f0526026408183bb0cae1c7c0aa425f8132040a12dc4c70e42160c2c5804f0cae090c1d584731412157c43f8a570c320daa0e5ca5b122616a20b6c7210b51047e52c83e500c6296c08f82571419047e26381490396047c525805100ae018c52d82a70b4604c42c782930132040c1dd8657141a151438f8676823f018c52b8619120202f412f8ab3055a29641f28a5700c61864480858d078a02f408f814902b60b0c52c83e502b6131c2a2887f10e61f1c044824304b605b41358a19117d0b0e1618a5914b625bc2aa42c3842a213c3e384150112090c12d425f94b61c4c4f689de84b7106412d82090e42161a12dc419089e10542c182430f8d047e26382fd14ae1e7c53a41198232047c14b425794b61c4c2ef420f910e24420e5c12b020a05b20d5ca65082609941074171816608220b6ca5902b611020a4ca4900c6296c38f81490f56298a0a4c16d00c6295c1e88a5b141a1c7c3418149125624b40b8416d80c6296c506871f14ae) (q (ReplayFast.packedGroup 6 0x31bc5268c5b0caa28fa086c68d149903de2a582f70bf60f4450688a880ab248c4d18558807700ec526805514a2295c52586190ae1015652880550e3d01a65298ac3069e17fa02aca51007629343408a5700d201540da81b712121eaa051c9a3123e1352034ca5711e50156528803b149a1a045248055020e02243f387ab04de298c21f4055821a0f843f881a301463784675803b18b601546378a4d0caa29443408a5717ae1bf45f48a49021e22740758d9105e60bac63b88e1197232d46678609148e1efc6ce888d00161d6c1c9876d0ee614342878e0914aa372c31389ed13ea1dec72482791bda016c0a58e011baa166c6f4848d1bfa063c7268e6510ba1e5c0348a531cd639b4233895d09ce11d42478491134627fc26a8a81075600cc21d406981ee3964051803b149a295c5248a530a1a13d42878acd08ea123c24889a302ba13541d580330bfe0a9c034829281ef397c7048a571ce217ac27182cb0a32175c3db89a31382135407b410d9bc233ac01d8c5b00aa31bc526865514a21a0452b8bd70dfa2fa4524810f113a03ac6c882f305d631dc4708cb9196a333c3048a470f7e3674446800b0eb60e4c3b687731c12296472d82bf197e1f9c3d588710f3219cc0a58a1b1bda1dfc0c1803b149a06543f384f50a1e05cc0a382d50219060e52a8dcb0c4e37547008e491bd2166c1c784e71bfa12343c4818f1cc6393473a80d10bd6138c16585190bae1edc4e087a7030629aa21dc8030bfd0fae3138dcc857f294c051850f0a1a29245408a59097e13fc566815300da292452c8a5305da12fc1d58259057a163c14984911395060e49c8681103a187c30e82d501e623e43c88779057e27944e7818280db2964036829687a71c9c1e94379852e0ab422c4069801a00543f3819504de01a424e844d12090dae52887130f890a46524803f02120352075c36b1461015602a8a550076293452880eb14a5052615381be81c70b4416d821701c6098202ac055011e292202aca4914a200ec52684f50a1e295c38f87ab029223cc339814700aa187416a4251811e29220d1c10d09ea051c4dc417384de1d241054149832a24443f3410d80aa13d44dc410b94920a94155858f052e0eec49240e3800615ba01ac03511ed015652480550a1a023c27a83c305620e9202aca510e3e068c01d8a4d0a1a13d42878a5114ae15942b38a530d021bf4525825104de1e4c3a488e3021609bc287803b149a29443c984f50e922b343408a570dfa06cc0db81b91492143427f88ef0aea15dc07187d50b821ddc2c2810d09a6295c47785770b0a294c444813d00aa23f44538a59097e05ca086c8a513c5042e0858a630f55042e1718a490786189421f859d021a042c15581030291094601d8a4d0fcd068e01d8a4d034619cc52887aa80ab292c52981ed05da23f402a41a3807629345288a570c3a08e41f582910cbd019e52483c30072181a01dcacd093e277401d82b114a900ee12884f50a1e12641288837159a127c4ee812b087613d42878a4902ba022414b80830d1610ec00c80a309422b3424f89dd14ae0acc1748a49006a051424f8a5104d2093c0d1806700761a041bc44a18526020c524449980ba29221bcc3790f96292c44b89d10df9118614b83ab057609621acc3590825117e047892f0585116e04588c884a3094422d82b114a9116e52b8a5108b6187430f849688b7294434c88ce85870bb4161407f812601fa22ac49f0fb10946566849f13b9092e3b0824b04a2299221dc2a7159a289a20cc6610d2d10560a285988197032c52d440f84de1e4c3088a4c881b2ae41a143f3962625da1f1c40110d2268c1f38a58876f1c244fc43a794aa0edc1d343ad9966333c421439d94e6295a0ceca4d093e05143f0817703390dee15883ae86d725fc2f28c7711c232d42ea87e503f90c7e5268681063d0d8e2ec8822833b0674526432381060172190ca4b17d2043c46f430f94a60d0c55e834883af075c32a8a4c860b1c7c34142c594b62824341424f849e293215fc4d113c50a06524808f04d2184213ccbd71492292c5f4810f0645085639089ba83fb25fc2f28c7711c20dfc2b089d3195617641b189d90e45060e07983dc815b1c84339405594b212fc056844506960d0402a812f023d05ce50684551156199c269843a82af1a2c2528494800f0b8c00340eb85c6001a065c55108d101b62ca82bb0889001e0038a5b0e3e01b43d5867280e7050c227841e80db001c52b861f14b6187416a88a080c7195c08f405d828a24a2003ca49000e1c1c52b80cb149614d402e80070e420fb403184c70e3601b4003871d0e36295c0658a4b00ba0fb4477857900e61acc35880bb0c3e03ac27d83d100ae131c3cf882103060c14180821506d503ae1f684c7093a1252036c49d00a20bec34685ff092a0d542b383ad02e6099403d8583113208e40a1813d00020eac149818100da03ac2124073800e295c2bc84c711de1c7438d80cb1496015c03186b101c60d1430f8239000201440ab83ed0a6a0604039417d827a160a065c00714ae05f43c987110d1a032a0bec535098e295c30c805d000e1c841f68063081e127417d868d092a159c03d83ac81f304f4149405d800e017438340f794d61e9a02ec49104f2001c38d8a570b4a018c07c81fd0a6a0bec0be805d0472000403b806d0176) (ReplayFast.packedGroup 6 0xf1451e80e307510b6648f8085001a004c1d9829f141202ec52b8a530c32236c2f389b3006e292c39382d903da0f0c29989e30bf60fe4204866306ae22243a880e3074d0c8e00a800d147a0c8a31cc9850c710f6e52b83db07ba1612329c0e70b051146228842287df1a2c1f7462b883204ac20e404794960a5c1dd804701f913d613781470d5a13d22fbca5712021612292c04500861a42287ca490b1e0eec045857c89f317dc48088a889bb296c29a83e703c6032a26dc539097a00ec1fb8524896727dc6c8872c84e30f2413884b286cb0f3c2658364806f295c0db8036823b047452a44d994aa0f0c26d424d94aa047451e403794ae29444d985e7105e0b5441684d90c56294452b89b30e421eac33d826f105e20b404a88d911b61e142f3865f05aa13642108a4b103a292428785170a2a13e441884dd006e014452686ad0d2a078c312824d14b113765288a571366179c32f87210842292c3d5867b04de20b441782d509b2025446c88db0f0a2074524850f0a2e145427c883103c6189412684dc8c57051c28a84f90c56145c14e8a3c8c5729644d18653083a0a9c51e44dd94b2268c26e424d8072051c03983ab1196230c00188f70786024452a862b0a9607cc10b829907ae093445841b7836e06b40da8a510d3208e404a43359496240419a47af802a0a9c514479794a20dbc2104405880a279a27ac4f514991166158849d07ca012422c83ab13611e1605d857e8eef17ec309848a89c7127c271476d9b22294c316876e8ed30ab414b4761827e178208ec3c302390d6e1ad83588eb3283455346f58dea29422bccc6f0caa1baa28fc3ad148d12f628f8acd08d10f7e3f783de896b12d425e8a6489c70fb42bc418383061c5a1b1c60b06c6138a3abc699134626023a7c831096211dc2dc474d8fe6263215bc2b7018d0e5e5f48a4b1492043c1cb4741895e1a34526444594b20aec2268444810f29541bb80868383070409f8a5c8e4714d41f385208e131db46c88d9c86ff25fc1bf470185661afa37dc9a30d3228b237ac6990df91bae63b88e08dc333ac52346db905a06bc2f346d98bce158c33746b785ce1ada365c90714a10ba6174891c8c1f01941dd8127074507760108023003a14cc2c340d581aa183c0ee46c99412278a33ac9050b1517766668ce2866b292c3dc83348a53320464186f50df6299a061ca57078a1632058c0b10186067a28cc52914b5138e6c887bf1b3a1db4446853b13ea37b43bf805b0f1238042cd848d1cc639d439e84e306ce14642ee8e711cbe39340c78dfd0cea37a234fc4b1094a25f20e8ca4b0f5a17dc0e8469b8532201c2f7875884071eb42fb82028d27179c3514679898a19e2343c40108de266a33cc54f06c919161a78644823b29540478539023919d66c1833f1ba919be34c89a312e919763c9874910dd177e4c585de8ca712c424e897c8c9f0f0c02187dc8c9b12742638494882f1c3c49184168b3f14d449e4137826e276a274c3f709d10b161628a588337066c24e80390116167a322c2ab0631190e05d86a28c6304f400b8a3d0a6a084204ac7ab01291826010802314a60b8c1d582bb097e09620f9c75503e61d322dbc3e71012108a1e5c5b70dd20f2a302c00714a117d64908a008bbf20742ef45d994a21c1c2ec45e183c6160a2efc68d07e5176e52585f712021eb430c86308bb32944346842083bb077432786508baf2a3444045d59492041c4d244e9894a0b8c43b4205942a08120a0c14109d10fbe14983ef13c1174615485988b870abc16883a28b7f29642a883e702a516964d183248b4712c424e83f28b3f0fbc49a4529941214a457e86828b3b063c54a8dfe8b0f0f9c274457b8d461acc05d83c508b513a614b859509d115e615989dc8aeb001c526445b94920eec22d82968ae309a441e418392fe060a1b8c89d06e229322b7ca490b1e1892039c873156601ca2b0ca2314b5157e42b82b306250cc61988c8105d60bcc62e8c5b1546320a218c4b1131d1066343843086c70d8c0fe41af835e106204fc09f14a915763dd8a5089b306bc26c455b83c619321abc1af06ad03ae46a80ea83ff06dc0ff453d87da10041f388b30a7905ce3c981728ab32ad4528426b84d62942295c52b14b508ae1158a4a859b0f1c166421b935e086a2aaca8914a110362068a5083db0ddc0f6429d85c20a721e9c69307a501fe05b807e8a971d5c3aa43f187a20fc2297c76915590bbe5588a5083c30784540425385de094a063c0c71be914a62f08a5a8a3b007400c81d689ff008c00f81d689eb010c27a44fd8aba2952030c42300c2067a07ac0f514a113ee4de8a5889eb1f8c52644d989b227e208ec11d14a913ae4ce85f0860b0c1452d42b7856e19ba1fdc4cf12f9060e1fd818285a70ab416942a5941222c2057ca4d094a010c1e1859105c602bc40082a50d1510562a082a90829111652c8445153e1102274c2af0d69031e6fb82851015015602a8a5880c3018406344db94aa0ac43a0411d854a0e9208bc9a1023a045c2ca44c18cbe27e435386de8943041c3294499894a1fd2206c63b15f615fa0cbca4d04d205141278aa1032d0fce1f9897881df294c2668057081a03ba15ec5d1052507b604281ec853b0af414e44758d1a20d221dc60d1c050bde2a285390d110afe470865510bd068e34d8a508307))))) (q (q (q (ReplayFast.packedGroup 6 0x161414a84df07a20a840d78661028e107c23281250992066a07bc3c511de1f1c24e82d280bb02ec504801300aa029452980e300ee033452b861d0c3e0f844a3853503c6195c45d83ed056a07ec35f89d1012207943e7805d11560f4452687f312960a5414b81af0cc2051c24e862a81c703dc52b40cd94ae029430e861f07c2072c0dc8727035e051c504861f0c3a0f8407187f100aa294c0d084bf019a293403b80a514960fb424e86090bfa268c04e85e10cc20bec2c58419009a11240b0817312a9072e30f861d07c202720d0c055093a0334526861f0c3a0f8403b80a500aa06840dc809c83430f841f6829509be06bc330845301c6051c2f08423048613844d184ee82e717f421185e10486138204ec61d0139033630f861d07c201dc0528a4b00aa294c0098a09134603340b982c3054202720b9c49f07c20fb4000829509be06bc33087f101c6051c2b985d10b32108c52a82a309c227b400c858b0bc1033624f83ed007621dc34580270ab5027611c85e7126501de052805507da294c01d801314122a1c245871f0cca1eac2f785cf14ae187c54d827d01ee05cc0d0868107da00ec4d182b1054e295403b89e9019a22dc36f86e7013906863d5866514a629341a389a30d320c0c41386df013608d42e3867b065e1ccc146867e82e7029452b8a8700aa187c54d854507c21c7c0b981b9035e051c0df41738c3e08e43a6861d0bcd03de30f883105da07fc4f740cd81ae1a041f6803b05c603244d186de814b295c07b80a50c3a187c1f082b3149601541f681a10c3a187c1f08055019a06e439381af01c6051c4a040cd80aa004c52981730d322824124861d0c3e0f8405d82390aee00043f985c1058607dc52680d7131603342c241a1854a1fcc11c84df035e038c0a3841d093e245c5264169893e293424d81691496133c26384c50bae0a1c19e86df0d4e19ea0b0c4d314a611cc1a0816104a9033652682b3078a210406685a682e72824124861d0c3e0f84159805507da294c00982a1002e08e42bb87f30b8207dc52a85330342293434080d703ce249c09e84a702e6169c42085848393078c32b419b94a60d04029819a8343115416140f791b6029430e861f07c221143ab407785c601dc32640a58c3a187c1f082b3149601541f68a530076004c50480bb093a0b8c2ff8355069e03dc1e8871f01c606840df8725028e0eec0e48a4b00021fcc45585fb0202014c1958293014a12520e4c3d3047103de0e48a5305660154171849d0bfe0d5400983c511ae0c4c01c81cb056612741f6887d14aa14cc07b41cb854a134c3f982390542066a0e4ca5305660154171849d0bfe0d5434c861f0c3a004c0e481a109be08dc2c241c98c3a187c1f082b3054a1fcc11c84df01c606fc0a38356834312741f082b307da1fc4071888514aa0f0c07b419b8526009c15e40f794aa1c944da819b10ce0e8a066ca550a6609bc3c987490942170c1d2805f0a2e1d8a064c3470ae901a6047853900f9015652980690fd2015203ec1e7125d01a634680cd123e01a4258897714de295a034c71f123e033434681a101c6267c267891f0d1a18e4066805500fa292c0098a09017603dc28a83f5077a278c22e8a570c3a179c11c85df06e61fcc3b2806902ce0acc01c8a550626280c4f283db0ada03243c8840a81ef033400980f714ae117411c87f30eca0acc49340f7819a01f402a8a57099e1a3452580570176187430f85e70472177c0ff87f300d20acc2ff804907560eec07b833d0cf609bc1ca41bd87ea249a0d0c97514de295a071c5450d9103364d180e281930eec06480cc81c71a8402a891f12fa038a0b3c2b11239038e25886a107a613d4393867b0f55015603e8be905ae1794175800b1496043c48f8e7d0026378450480bb18de19bc4de89a30d3231dc41881cd006e35ec4be82bf14ae12c465c861d0bce236c46c875b17ae0e5c15087270cc20f4c70480e3196a051c2a2828b139239243b5805509a61fac0b3850907ce396410c857304ea098c0d086991346247c20384670bfe0eac15a8222834339ac4af841b0a6e0ac44c98a551b9610c43138a030d5e195465589d318b60d8a0b3c5451062268c48f85fd083a108c2c1815d054e0ab41dd82930362014c461825906920f041e481a1085a059c20981c881c71bdc52b40558cc2268c02a895507ce114203ec61914ad004e52b801314aa282430f80e314a6004c52a8a09053e187c1f089470c32292c00a800d147a020c16c86f309ee0c8c52683a70646293438f829f07c21eac332807d037a051c0e587f30d2d06f61918a4d0e3e0a7c1f0868100fa051c34b87d301ae268c36f41bb837a06ec3c343a78c0a19ba16cc01314aa282414f861f07c2251c38f89450a8a0c8c52682d9074e0b6414f861f07c2004c52a89450a8a28244a38323149a27a44f2871f14a6001c434899f132a0f6c3c887a309750e9e3d5848b0d02199403e85ef028e1a5c3e980d713461b7a16cc01314aa282430f80e3853e0f844a28545128e0c8c526871f00fa051c36d407d802a003451e808312221f9a009c2d9001a004c1d980bb01c6295c3bb807c85b3292c30c8a5681c7003400983b30176038c2fd807c81c7295c0f6829f141210440e1871f05b2247c042800d00260ecc00a8239128a14cc204866306ae22243a887370b0a) (q (ReplayFast.packedGroup 6 0x294412880d90c32124c2c083c5103a1ac206cc27d04a200a4017830101b209f412882c50a66078c1068a4b14920eec13e82af058a0fb45288031090e11e44e1811281b303641e2881d0d610d5e54382d6860329440bd8a4d0536002c30e82d78ac6245a13eca5102f6293452a800b11de24c448b418f8a6a018a0a5c3ad032a32aa068c62d152d00d632a8a3908f5002e1808dcd19d605ec62d82f3149a05fc2bc82d70caa31bc1bf8a391392291c005875b072611ec198853b006229240148a5512360b1429980351d562944704881d1bc2034430c89010179034622c8d851b9a295452c84e71cb639245298d910cb2052c6cc8dd506ae37bc21d8de90efe0e3c2cd8789091a398c73a883f01a239340c78dfd050a09f223dc65519d60f6c0ca439f848e2392180c49102f6316c1798a4d02fe15e416b865518de0dfc51c89c900161d6c6758a470726292401a8eab14b2139c72d82c507da39240148031073e00c4014802f058a294c52c84bf07da14d44778a49005620742fb858514960f4424483ff08f221cc1dd830111210e7e6bd891b0626372c29d86271bc21dd45298d910c5a25ac54b8ded1c020e3c3c4839f149a195462d82f30af231bc1bf8a3919d60f6c25b8990873f214c6ea8de91bfa0e7c2468e631cea20fc0688e4d1c12063a1edccab07f101762d98810806b05ec5268a51058a00bc014803103461c7c32587e70842292c01a8a490e920f0c2c040358f221e6430e8a59053600d452a82d5103a13540798969135227941ed40358a6a09bc250861d0e3e29241f6829b1236127403980d506f20f14001801d006a024452985ab0ada179c52a805d05660b5435f847b07ad0b160bd8a4d14b60b143f3442387a2252a0b4ca59097e05a2162ca51058a296c38f42c59492108c017802904de068c37e8a4b09421f040848541058a16a452c847909351286524810710f5108e2d48ceb14a205ec5268793195605fc62d82f30af232cc32a8c6f06fe0fe40d186fd04f236146c88d9905ae0eb4523832b02960d246e58dd51bde07dc198842314aa39242508ea914b2396c27387891bc2189c6f48e011bfa0e7c2468e631cea20fc0688e4d1c12063a162c40107ca0b12250cd851b22052c6cc8dd5069237bc3bf838f0c4e380224dc87311cd125652886190fbd122e047863284af095c52a4047949602e402344738042007c00c826f0f26047c524446790620f4435141c58d3225d2038c831078a1ac2027c1c5009e01c2232c19b19560eb2181cd83060511666758a4d0caa316c13c819483870a540e18892863f29343c9831e88a736142f44451893e277221eca59087a2b2c220417181ce05c2224c62d14a5108e211834687d30a8c2bc8c5c84830a4c1f4813d0bf10836120820c86e331bc1b8442d86ae108e6c88d98883f09a4526847514a1106e52b86190ff110665218a7d10a106361a7818c862f0d3c15683168487090c2ca867488270f944e142a3854623844f8889506fd0ee61dc837888230ab44ea440b8e0e186a203c5490a9e2262202c3ab007e19421fcca7911ca0bec1fac24707490f86470888305150f7e51b888305790d8621b834086b30ecc1e942c7858e0d842c542c786b20b1a1e9c55103c6136a1d3c7670cf90e9665f8a36872f108c559841e870b2944009871f0afd01264da804910a90dce34c857e85170a2c47089f1112a2a621b8c1cd18ee27c42bc8c5d15310b4e1528a390caa31720fbc74b03ed07ee16982d70eb6066c0fd405d87da01721b1c57b14ad0d760e6835c86af36d44fa43499b6a286a1a3cdb50ee50cc63df870886571efc6cf43138f6a1c22181c7b51b3d0bfe670860a85f7338451842f9866232da175c3311971002e198800a85b30bac65b42d785d632e2169c2eb00150afe1b88714857b0dc438b42a586e232d2151c97f0ce10a364bf85e485170b5c338427d85c61162102c20514b101de17c807684eb0f7c52d4095812a29420d7c1b9035d098e0bc840484ab1c8c52d424984de197211dc3e70ab508de4688a5a846b12f452d422380221eba0ffc00f0c61072e40d85f483172f5c0b987070d32108452b417399d625fc2f282eb14962fa40b9810f057e062c16e8707148e072c1b8861b18b907de3ad81f683f7291c16e41f78a3e0b720f2c98b103a25da0e6c2d70bc9072e65c8cb51391068667583850342002c0c5875b196e32ac0e5897f10be176452b41cb97d20b5c0ca885e83430bac4bf85e4833732fc31485dc831b0ab42ff418b801632e43ad417394962fa4087835c82db1c6c38e86d882d329641f2844482c3179c4c040e38a7e05b206dc8c30525033635d8a4c814b06340c580da8027004c524407787560bfc024405d893a1c944a440138026186452b4055893e1a2c24a40138026015452980a501c628240668a570c3a187c1f0805d14aa14cc03b829509be06bc0a389b881ef174416140778fe624cc46d81f680bb282402a8a53014a004c07180cd017601dc52b861d0c3e0f8415a83ed128e14d40f1865701ee01740b980bb1412004c02a80a514a6038c03b80cd14ae187430f83e1128e14d41f682b503c6195c07b805d12ca293434088bb14960abc0b088db03ee08ec20484d30fe61c9c0d786610bf6051c315841f02d21e920b9c08f14960eec492829682c30f841f68a531266) (ReplayFast.packedGroup 6 0x295437c852913e60f62311ca4d0b661ba4407825a873f2a641cf461b899e185a306c34710b2183230bc15300d918361fc84bc82830424083814084b7096c52645fd87d231bc46f85fc8c17187430f82d48c0b2fa41b88c6f064217f623088750d49096e2d9825a8bf723bc1ec405d80ba29322fac62714fd17961eb836e89c3128427085e48a1f21642fa8728874b143c17541c5838a0baa1cfc079073e0e9417d45f5858a0a6c4f545cb8aae2942186c9a3061910de21b8258883310646f44569902e0fe431385f4843723fc10d44b38c921b62020c3550082172a1f5c1131af629ac25983ea89af135c2e343bd877a11741d985688bf31e242cd85f8897b016c2cd84bc8bf326fc25385d90a131284165435b822613242f4805b1b9a1e24313835a87d70fe42cd84c91bd2016c1f585088b5f114c106454f8b3614fa276c6270b5d138673884ed09c112f64df848d097914fe26d8507094e14fc16544bd897a17642a745c992fa25e44178562876f0edc4c4453f8942176429f84e71cb22132284c48d09b61422192c5c915b20c921acc13906b117de6f08de88bd3044c42c834707f217a22facdcd10b105ee1ae817a86cf0e842ea83668bdf39c42f243479bc20d1a2f5c07905fd17a602d859b0bd10d6e40b84a70b360d6c165423d995608f415f45e9937e1234284c5e10bb214221adc9bf0bb21282007c01f001e0d6a2c2c58514a1143e146850f07d107161b881cd0389128e73b84a28a7f39dc29f45e59cee17aa2f0ce750945176673a853e8baf39343de432b9b0a0caa2eace7d0c79129e73e84a6897b39f425e43a19cfa0e82264ca1309910d1e1a384c88a7714ec26445c394261dd22ddca130ef516be1a3877a854b0a944e445a594722722259c4b31bad16565218dd685a709bc361423d85a608f22afc7070b290d8e00c8362838f0b4c0e3436f8d1e157a04ec9ad0139070e1b781c286370c6c3e345378a6e295a216c42d14a10f7e1ef818282bb057452442d785ae2942169c35d05a500264d480088b3b1a2c2744427855a109a2afc55f0d710d761ae83e887b720c412c41c787b6071c15f423794b60b5411b4599952e1122230c2a519910fae0e783eb08c1165e2f7875f134d165650a86650f561a6a2c6c33d01fd037e0e580df086915de1e685b688c31ea42ce43f98c1a135213ec8c104f908460a28535042215dc513438d852a0dbc32f854a82ab117454840ef88c2294a03aca531496015c077807502a90afe6558c5b054632cc52682bf071a23944608cab07f2239413ec83904f9161638f84208b031a342d7457b837a11722bbc769028618bc1cb450194a2245437a431b893a0b8c156834f063513ee1f384fa886b158c3204361886a0d8220ec50114b50c3606f8596860f0c1c186841c8aeb01c4188455782ea19ba1fac6991306266455242ff955e0fd417f433f867e375220cc4191ba908f62ab8575047a21d415f4061855e01822bac39f0aaf32fc66488e50aae0fe21f4c28d07d115ce52d8a0d0ced15961aa89b0846f296c50682368ab7292c5f4810f057d146652d891f0a31153e25b82ca8a9316ec35586e28a8b224414189028a1f143c151453f9cfa1cf229bc6170f9910c63948cbf05790dee299837a8513171c1448430877312bc1dc4363803e00841b1451f8fd20652287c8830dd5142625082ca86bb0a2c441835c8a0f1e3424684ed89ce396226dce4d09b513863db8e72891b12343c544db891a399226acdef1c0513266f6877c898f1d2c3ad44bd9d521e7225bcea90e85129e755879c89473aac3a244a19d561d0a245c3d1067a188a1adc0110a1d070e2b181c285af1c1c16b42c7891629520dac35b058d05ce0b98a50835f06d40d742cd8aca0b321abc35714a1102e2058a50857f0a9415f426383ce098a06ac0d514a50a9615182a482cf059c120449b84d20514044848689271e544c3850689133784431448783c614d4517435d86ba2382240c9a30d3225f223dc53b0ef511e662e82a287e30fc452b443b8c3202ec053442d8c321eb433943f191de17da174c2b105d10f8611c8878859b128c166427d8dfe1c1413e43578d321252180c53506020de21a4c4af0baa050219fcd85067d0d0629a8072860314d443942d78f1e242a162c02300420da214dc01900360da213ec4ed03ad093652a81e707660932128c04307860ac43278ab91399046e08d85da82f705ec664423d94f20e7a106c4b31ba9071663b83e0834728543fe417f83da0b0a0bdc2a5110628e20b0cdcd152d044e521834881b302ec36140d58cb2034203bcd8300ed01e651c8a7880ef0cac2164031877a1092017c3c50d6500ae24e84b10e8225da014c4cf097e0712005c17b149a05fc0058a51034600a40158721042a187433287ab134626b436f84c10d520582015c49102f629340bf81a300620b14005811314a21eac01483ed0a6a0e1401585211432121c2d28829135a1e1c1e883f1068210dc4b9402994a205ec52681a30f5600c4014802f058a002c06c8a49070a19940ca8535093a0fb4015829b00f60254056807902ba03541e2858d0d62294c1e8823d00ee0d143cd848114321482089c0d9005200c452a891b149103660bd8a4d00160a6c06c8a510f26245c16b89ad0e22231206cc17b149a002c528829b06ae068c014802f04fa))) (q (ReplayFast.packedGroup 6 0x33ac0b483bb1bc2189c11784bf05c60f9c25785510a1a009c27b84e904e2076c02a817900de01ac10688c9014a099c1e085b6845f08bc529825114aa189c528851f18de295c1ab8bd70642372c52c84e717d207141b88a4b021e382472d862d031635ec675814b0a8600d4523881706060c4c2cd85c30b9a26fc3c48131039e37a442c88511b2108be62e82a502a6291c18180770626170c40b805b0b361e244df8131039e37a442c88511b210836161858f00d610fa0edc27f06c9055e12982e306ee0dd416681570fde159c0574141949a0652099c26f008601fc528840f0f820e2c0a040e18bde0382098ca591cb6139c284409986d6156404c40af84a6129402182e306ee0f0c1ba880107661264345838706fa0d441a9824b02661642042c75d1bc237a203fca5714a2147c0db870711e61eac34c840d0cf60d5c04289a3105220344d680af03b6294428f807f032a29343838699010a268c0578a550f5610344d6869f1052199433d8a5300860b8c09841db8db20edc33781b901361ce439d88d909ae0cb2057c195149a0944529408594b2294428f807f14a6065438388f3036e0d5c52580af010a076c2738e4918de35ec675847905d6066c5238629197e2f5c087860511ca0c0c6e585991cb6062c189862d0c4e125c2fc885910a236420edc195149a0944529408594b2294428f807f14a60654383869911e606dc1ab8a4b015e02142738e4918de35ec675847905d6066c5238629197e2f5c087860511ca0c0c6e585991c12396c0c583130c5a189c24b847b00b61e240d1cde1102e166c4df85e1059612842f7884d039e37a442c88511b2102be52881950e0e1a643d58a4d0f0a162452a408b8f2a19943d587070436152c09887330e62209c275836e810b29440ca8a530f561c1c33d855d081e022c04280ae8263068c2a583d70e6218aa03fca5709b2294403f813103b601fc1e584d914a607865288dcb1bc2280c3138d910aaa29440c5862d0ede147c637835717d20714525810f1af633ac25989ad149a31745eb866f0df60a944188a47031a38244b58153152e21442fd41db893a083402182750922093c03f851903b609d4555849114a2147c1ab8a4b14a6083412983ed13461a643c984170446289c0f0870b05660fbc376809d0cce08b411788790dba1c4402c85e70591076e13a8491041a010c24e824f00fe146452883571496294c106825309b2280c0ed8535046909d652884d900fe14641f68a030a6a148a0edc793082e076a106ca4d032907ae6f481cf09b6141c3d389c10bae128c27082ca8067002c01941db8cda287c3f740e189420b2a03fca5900fe137204cc33d014d01fe26c8a510e2627b42b984d907962964529807f14a20d5c5258dcb0c4e026425785d303b62ae40708445055a15d426584b9066e0ccc05d852d01f9038672d8a5909ce294c70484d9079601fc528851f06ae292c6e58627013239243168ceb021e2fa45eb8c6f038a038462e82a5148e35ec6c8896b152e062c18985bb00b61e240a9885110b229fc2cd89bf0bb20e8416585d51ce221340e78de11bd1076e6bd8a51031633ac28f807f06ae292c0878be917ae31bc0e280e118ba0a94523831309b20f2c52c8a531b96189c04c84af1c92139c021862d1cb60c5c6c8896b152e16ec0a9885110b229fc704838f0b361e244df85d907420b2c2ea8e71109a073c6f08de882a7147c6378a4b021e2fa467580eb0a3a126c0eb40e194a62964528807f09b2147c1ab84e70796372c3138c6f17ae0c845f481c506e218b472d818b1af633ac0a580351c92291c03b83131b2211ec42888591c1229fc02d859b0f1226fc2ec83a105961754738884d039e37846f4409994a2147c637835717ae0c8452c8be9038a0dc472d818b1af633ac5268459029600d4229820d1c92291c273831300ee17dc23d8a7f0eba0e3c4df848d0bb20e8416585d51ce2213470481ce80ff296452984bf05c60d5c525860b04a6076c52d83f70aa205a414e815304ea1fbc1dd8567092208d40f585270586163c04c807f050e0a5c070840483b7182c528835709b2294c52c871313da1cd41f28573149605a40a983bb14b20a7412984bf05c600ec2ce87ef013202dc432807f050e0a5c202827f01c309dc27181db01c1182e52681948a8733ac0e2814b148e01dc01a8bd711bd0f2e5298251149a0652192ca510c16246212bca350c5a216209aca55026a23bc40e8699092e095c30f854281c71ec41e5832501c510660e78a37083118c601c831c880b29642a883e702a6101430b456b804e0a9c2b5460d94b20f9425f8a5702a6185c4a583d10ada29d418d4569952e183225ec113068e15a425e42918ada0a42259c61f0c3a26b42594575808612bc0c682ad0ae918be52b8917135a2982284c84d0bc217bc284462b8e660dba2fdc8590bf5178e40e85e28c3720c40c645fb9bd2073c26a405d931601742fd454f8962063226acde91c9214ec26a805b0a9d14f6704876f01aa14ec40b853c8bf717ec52a45f99c1211ec53f853c884f12bc08484270775108e52b881d073a108c29442dd85ba17e2271c10909c517e67048331069a016c3c484a7059612842ec89bf0b36205c06a8d908a7b016c2fc44e3807e0d54547409f98de1c6437c84e3013d14a6342898b0a7a178c30d897887b3) (q (ReplayFast.packedGroup 6 0x3ae4dd8a4c81cf09bc13484bb1499034e52887ab019d00be52b802f01a502c605880ab01ce11bc236844281c332ac557827d05fd037e65581cd05b20dc41d68c6f149a316c32a8a990bd503661e18a51021220ec4868878815f0a8c22b86a5195602bc1bf40cf86e62942059ca4b021e265c5f4823d01d602be28f8c6e814b294434c8094813f14d419140998166194a03fc83702561142037c9bf00dd0186526826900861fda02eca510a3e01743d5870700aa08a40308665142a2a1c2a5859714a21eac3838699105213cc33d88f30abe1cbc2b181c30fa223ea030ca5100ba065452687ab0e0e015403f83f50d320d5c0db80090aba19ec47982d71496018452c86990e0e1eac0428785103e14cc1a4407f9cb629647048a5300ba294428f8229032a31741798a4d0c5232fc02a8c6f19d62f5c1f483a503f6066c523835714962fa408785fd11ca0cc404c8a551b9604d44778627013e3644273872901aa378412b847b102e37a4724805b0b36073c3c4807e8133065452683570502292a030c7950f5629542f884fd0faa0e3439887330d1d017652880550132018447784930a3e31bc1ab8be9038a0dc4525810f19d6189c72480af1b96294c0678a61073a2f5c05d861d0c3e364447f88f9064205cc06f80a514b2396c2df85a50aa2139c52380d914a2018404c805506ae02bc1ce8a5314c202ec1e8894b0c3a187c06f8a590aa2017434c843b0e0e1574113821d028a14d44bd40d988460da462e80eb1bc214f202ec8ef103a1a64526831f131614a402e8623056a2b743eb40cf8132294402a806111de124c1fa8a61073a187430f88f9019d02be528805500c2026405789bd135a2982057ca530a66294402a8061010a02641ab8a4b14b216fc530839d01760f444a580d903ba02bc22d843b02220f1c1df839904fe202435a40d9949a0652067ca510d321c4c16a80f509a2251a04cca5100c2015440e8699013226f41f989ad108e1ac204cc55506ae292c52c80cf14aa077405d8098819f29340ca40af8a6629642df8586814f294440e832508e902661348145011e207c2434085880213ea030c06106ae292a030ca510d32018452a805511de021452880990436207424981cb081a08e44d6870f01e606bc33d80f50be21802052c6f107b102661f6806114aa015404c8a590aa2294c25f816906ae298449c80bb07a2252c24d861680c3294434c806080d709fc33c406183da0264529825308060214528840d092a02ec30f80af002614cc24f806b0ace01841e8894b014a1c844a1800102fe1a2c1f78455026e0abc22d82970706029c1168234814b2944042840d017612544a585330cf61f1413780a50002174411c8147124606ba052c49f0a6607b41298403059a05fc34587ef08aa04ec09b82af0986067c0cc845b052e05ac06780a480c3294404c8a5304a607b42018085081a02bc30f853300c21c3c4a1800102fe1154159809c80c3294c042840d015e015433d826f103a294404287c5013207b42998061054203dc0a38923035d018624f853303da094c201823906c600040bf868b08aa04ec030406b940a29dc150806a815f294c04c825306b22962052c3bf0722092a04cca4d0329022e06a8d90810b29443d5407f873604c2037c5e1109a038202aca5100aa01fc52b8a510a3e01544d187ab0d32199436f880d104e1c1c1ab819511e606dc33d8795010a294c1718a510a3e1a6402a89a300de065452681b70e0e23cc2b1869f00860d5c52587ab0f0a0b5c33d820507ee04cc0458a54810b17241398289013501fe52d87130b5101be52b806f00aa294c0528a510a3e0d5c525807f00de010c02a8a530d320b8c2528085013229443d54099881a26b404c8a5100aa0fb404e82b308a10296052825114a502960f08a54813329544d18a510d321c3c3308647035e10ac33d86df0e721cec0e985e4810b094c1bb8375059a100c3f780af098a055a037ca4d081501ae159809c80ab295c02a8a5114b61c4c47981b7046d015652c84e71cb6382472480550c5233ac528851f197e295c1ab8a4b021e2f5c30288e518de2fa40e2819b148e35ec0ca8a4d14a609446e5807703160c4c52a862708f6016c3c481b70e0e23cc24b862d03450156035805514ae294428f814114a6094452a8bd71b9629642738e4918de0d5c5f481c51496043c7048e5b0c5a062c6bd8ceb0c4e02140a08a5304a22954313806b00aa294428f8c6f14ae0d5c5eb83211b9629642738e4917d207141b88a4b021e382472d862d031635ec675814b0a8600d45238303062616ec02d8789094e01bc165408598ba0a945238313010a0c0c03b85bb00b61e24253806f05950216208815280df12842ec89bf0b36378440b406b80fe1434528805514ae147c0a08a5304a229545eb8dcb14b2139c2df8e4918de0d5c5f481c51496043c7048e5b0c5a062c6bd8ceb0c4e01ac03f850d09ee09c45298a4b0aa2076c528871307ce12bc34c879301b202641bc84e3129607640c8857680d731741528a47062636444b58a9700d616ec2fa808500b626fc3c485d906ce39c442681cf1bc237a2035ca5304a2372c1f384af0c5a35ec42c885102a605142d6405594ae294428f807f0282294c1288a5517ae372c52c84e70b7e3924637835717d20714525810f1c12396c316818b1af6) (ReplayFast.packedGroup 6 0x2a5c2b582a1102e05542cd81a90b9a31bc3c48321047a214442c8de9039e0e6c2ec83a1059617547388e491099010652882d50d3228343d5867b008229d405182310ea60e3445385c0808339246558be91492292c0878bd706ba32fc22b80ab039a0b6467581f7075a291c3b68d9114a60eec704862709ce35ec31686250a8a25ac14b81d707560f0c6e580d108f6016c3c480cf1496294c0268d910082378403540cf83060bec42888590bea166c4df85d907420b2c2ea8e71109a073c6f08de8819b29244a58297023e18d419e80e68193294438f80d28187030452c83e70681030652880130076247c2ab4019803200742d540b1820e04241bc408d807e0d5432885ff064e1c02035ce0914920f0c6e586270c5a32ac5f481cd05b2292c0878bd706ba07dc3b7834d00b61e241d68a4718b60afc32c80d1102e166c4df85d907420b2c2ea8e71109a073c6f4885904ae214413c8d7b18de29d417a84cd0f3d011e5288501083500ee023803b14a2295c028c71f141a030201dca49011a00ec528805114aa294c17183ed01910146046813300a201a4526806b011a04cc528871f14a6295c0288069149a02c452c87ab0ce6030c1508a6e8187039c03f408182520ea2028c051149a10545298051149a0234099809f058501460468a5114a6001c04780b100a20f0c126811d07660b1c2c782930102042a046c08d14a10306525861902e5023652b808d149a0fb4524805d013e0184228408d8d32295c2c28a4b02fa187438f87ab0f8619ec137808d14b20fb41a0807f01d6179c4b684c08147283440e80eb13c603cc0a5408d8f561c7c00980ce80ff294c05d839502ed01ae528871f0f56004c3394063822a0e8a023c047149629443d8806300420064524811114b2004c0f1853501121a64368826f08e616842434063808e292c524811114b229440098a5711da017448080c30a6a072418d8a52808f294434c8a570222296404683ed008e11440518a4c808f294404688ed14ae017401d811114b2004c33483d114a601ac29a8a4903c62824023812700c6252c1af807f027a05c411f8245036a218413680970a6101fe2c782a914c22952023ca4914ae017403f82b314ae0174528808d11da044452c80130cd2294c1e885351492072400c801d009a04244a58047061e02dc0768293027a03040888a5914ae0234524853500ba05c410f826301462932060c48b0afe1b444e8814d041d01fe046811114b228241f6806300fe028c52640978182082a031c5350392078c52c8a510026055c03182970b16293413782d3056a0b6c36889d70d7a0332046c5351492295c02e81c914a2078c0888a5900261bbc24e8a53031a1a641dd808d07a2240409c809707560a5c2ff894b054e0304062893d0b1d04e65288a530d32292452b811114b2004c29a805d0392078c18d8213149a04e2046ca5114a61a645248a5702222964009853500ba07240f180c306360b04046891305a5025e04b82c1011a09bc062858d0da104e65288473030d04465248a5714a21c7c34c842114a6295c02e813914aa0f4c1bb8027149614e40f184bf0aa20fdc22f8a4d1496044438f805d03c61a043d580ab070a1e145498221043a08944a88a0e8273294452b81390c32292c00980bb14a60b8c2a88a49097e0fdc0bf82a10e4e02ac1ca8033068201b42b582930212020c21f417f94a204e4009855114a6292452b8a510c3a186405d871f01560e542f3860c8273294409c8a4d0d0205f6528871f027f1eac2bf41399492295c02e813914a604fc525825302fa009c04f829282fb00ec11d413f94ae294430c86990c062404489405d80ba292207ec13f01f905e61fb849d060105de17184bf0c1203bc14885aa82e7292c10181d082e3077c0be416b821224fa0b4c6e90dca1e1a0abc58b04d21d8408f4153865e19fa0a8c019003e008408f411d94aa0ecc08e414b93d2279452b83dd07390506554884a825304a4163413f87fe0eea09dc8590891035e06b82990cb60e9a03cc07901c1026604c8143072d04de52d8a0d060904460548a5681d706dc16a40ab84de09a407540a98f561c7c50686990152292402e811081531c7c054892b125a08e406940a98e3e1eac09b80a9011e2922054c699141a1c7c2a087ab11c605c405480ab0d0504de0738a4881570e1409d40a9815602a4104411191e606dc33d82d50e7e1a22058ca57026602c409b811082771454282884e826f050c38f8a4902661eac073808f141a034c47987e7036e0b5417b8209041e09743aa865f0d9a29bc43441119492023c52682690222184452541338a3e2922058ca490e3e2834047813b0a7202c40a0801314b205441fb813304de26ea099c1710266213a058c539011e2934134813f02ee04cc4478209026e02c209dc13b0e3e008c00f819d0f5619ca0a0c71f0f5619ca09dca0d0e3e295c30e861f05aa1a0a09bc269027e082412e85ce826b28946558ceb0e5228dc4dd820f197d04c6134810d05a50446524871f0a3e023c52b87ad0c32044450681310a8204dc526813f041202ac09a41378e3e10b209ac51f011e04fc48f82f702e2223c0e08758826304c452b413389e21414471413194b20544266871f141a13e4269844f087a11042008682822309bc36240f79af618b40d0876e81eb0a2c6378655073d)))) (q (q (ReplayFast.packedGroup 6 0xc619f810a805b0e3c094402194a6008440e802d02ee2932016c021105a20bc346809480530aec266844d08e1008e34c8a8a804300a4010802d14c22952010ca530042008c35883c5063500a6014802d14aa00c453084cf14a61a640214031805a29540148a53006201a408f8a0708d601f434c880480fb160452640698d32010e2a789788063294c01882bb13462962018c03107a202f2018ca53069e0d2a014c02d14aa298408f805d195620c40168a5514a62f5c14682d9017a35ec0d0802105c600c40148e5914b20ccc19b86271b96364416282470d321ecc0bb82ad0b46293462d81bd1c920a8c22e83ad0c26378448080fb14962fa42ad827b155e33ac07a80ee8053133c01484010d3225e425883008063047c5298031005a29544188a53017a0f44171834f023e1a644d1866f1552168c4d589210a6a0ab421281bd14c201c4092845d06220d0c14f87fe806329641f38444805b294c08f805d0a72023c1e1802d015200c4092814f025604bc1d7837714c21a640218a4d010220c4171845d07c601f40344081823e298452986450b2609641678039017a292c02c83b30542179c2f985b0806300b40118a5307860084530831b14a60f0c01680a914c20d3c155869901d2047c29c883105ca0b8405e8901149607b4149808112ee12c401840e98c8a10cc01c84b101d2047c1e18539011e0aac15d811514b20ebc1d98081090103a62c98259059e0164115407d8b4606f2034ca590aa205644a8404385560d3c047853900d2010c515831110620b942558687076601f41d740a9805a047c52983c3011e14e40f184cf015200b408f8a530786017404785391062207432284330072010c1848165149a1a34194840100fa0ebc1d9808f03c6167c03d40a98152133c08f8539029e04ac1d783770d462984480818b14960a04526868d12f212c42bd8432815302a426783890d462984480818b14960644140810c815303a434c814108fa120c05440e9899e062c155869903210206200819480fb023c29c81e307620ed41c080a900da06240c281aa805b047c1e1805d011e14e40f1808106ea0ddc15583a3025a053c1688115005a0f4423386a30cd20c6401c8293054203a42f3840903aa04c4437402d823e0f0c02e808f0a720aac1d18115029e04b4040837706ea00b408f8a530786023c29c82ab0746053c096808106ee0dd403e8831103a0c64219818b007212c4149869907f610040ca407d899e047c52983c3011e14e415583a3022a053c096808106ee1a8c480807d1496133c08f853914a61a640a0830f08da014c018407d83161a640c8402d86860d2c418802d052601f40748a4d13461a340c884770061065609e8396832325e45548a5e831711b42428432828305044bc40d983c614d406d80d90cae062a0c7c1e3031d062e0128296830f292c5f4810f03f9060e52982bb069e0d0a08fc699023d05fe3468269149905f617483b282f7186431d4061949a01842284177869e15d208ec011002e04720b9c1b3035a0c32009c4bd00260d6a0b8c569002617a207ec0fd149505ae0838426816302c452440198036006204cc0991491059e0b58a48806700cc524408587da02120abc1c70265003e010800e82ab05ec2fe414d80ba1c3452d4139827203aa03cccab00f1052e0fb876c827329b4015413398de237c11e4129937e03b63c480ed0bb204a4165405580aa2922094c4b700261282037c01300dd047e0be8a5a8223283452d410b802607aa07cc01309a903ce00982dc81df004c29e40ed8026129a075c0130a7d039e00983ea81b7004c20e40d980261372069c013046903460098254819f004c2b040cb8026032a066c0130a55032600986148187004c29040c19256296a054c0130a3501b6009846880d724b452d405183e207d412f40418d161c2a01dc5411199004e0098a56806f0bcc37584571c123784313837f083100ae6f086271465009e4718a6880272944009805d007629240208a55011e1364013851706ee15c44768a4d14961a340f280a313ae24ac496826f07c1004e009805d1492010452a808f0a6a13641e180270a26145c1bb841b14960264015858f052600e4529845d1186183c448402b80ba14d40208a551492136428b83c30562228c009841b1496144c2b88a4d011e04f40de83970b0600ac02589d701b1004e0208a551492017440e84d906ee009c418864f149a1a345298037078620b441784df0a6a01440208a55149220741e1805d0562228c26c83770a06144c0138a53006e20b441784df1062023c29a806b014604c430e801305aa294c52482b1078622d452c806d1492193c526868d0652059a036c06d01510146525805105de072423982490756036a051c06710de0a4a035c021001e03e42de4047899a0aec22683e7120a0d3c1ed802a8083030452c8041089a0084011801d14a2032430e803b0c3e0b541f3804714961a64529806b120a1d3c077406b9492133c01483290c7e186a020ce090c4e33ac02e8cab008e2fa40e682d900762924525810f14a203245eb835d075a291c0fb861d0c3e0b5438f80bb018229642738e5b0a6a030c1dd8a531b221db402081e300d6292453a881d083e0f444a5811e80d735ec316896b019a37842e1806b149202aa035c11f0a8a10fc27183c30ada020c6e5883114de) (q (ReplayFast.packedGroup 6 0x3c524804f004100f66c88a491af60684675810f14ae01741348a4d17ae294434c807b0c322fa415f8c5b19560bcc16c82a5144a156c0708331060632fc15e8a851c92294c3168de11c12139c01e88511b9620ec0098e5b135a039c394802d008e27aa01eca49021e295c02e8a510d3233ac65f8e4914a618b400786271bc232ac70484e7007a09a403d8a4d18b618641798a2517d22f5c16c815702aa0a2c15280e103ee0cc407780d5069a396c40b805b0bbe166c6bd8138807b295c52883e70682294c316803d1492043c52b805d14a21a646758e4914a618b400786271bc232ac1f384e714c217b430e861f17ae2fa4146835d05b211940fb8a4700e603bc21a8e5a807b35ec07b803d012a0e541d5403d9492043c6758a511c9218b400786271bc2295c02e8cab1c1235ec07b834d00b6025430c8be917ae07341ae82d908ca291c4b58a97102e166c075802b10b2214409982bf007a0842039c10f02660afc0398210812b29240878ceb14a232fc0078a571bc201746558e09009e08445268c5b01ea0bcc5128be917ae0b640ab8461054a21440708859011600ac07c402180ba292401080d8810f023c1fe8a3d014501f608481210bb501ce51382fd007901c615883c3011e14e40de83b3030201241bd405580aa00fc084805f009d015600782e314a5013e04a883100e201545308d7b1b22294c038883102ce33ac08f805d195624045f481cd05b2043c5eb835d075a291c4b582e10b1e04f417186990a6a03dc70483550c4e00fc084829b00e629846bd8d9114a601c4418816719d6047c02e8cab12022fa40e682d9021e2f5c1ae83ad148e25ac170858f027a0b8c34c80f71c120d54313803f02120a6c7248087009e0afc428811309da016c4d1807c80e71e0472482b1010e372c0278a97057e11ec428805b00e502565298a6106aa00fc32883c50d621cac41780a48113031404b407d94b2396c273807c810f364465581cd05b20d741d68a4712d63824313813310a2044c276805b00e6268c52c8e5b09ce01f624480ec80e7382429a87810562372c42c85f50b3600ac075404d821200fc02f8a53009a0d54171807307a20d142368a61062901ce084803f00be294c1718355140e194202fc0bb112101563218166808b023c1e180dc8087295c13483950112041c0ba8a570d620f144b0403b8c4a046c141402f87a20e72016cc6f08b1007e2e184c90c4e0582007ca53003e010c5268a5714aa00bc1588a49078600ec043802d0e42079c126845d118610b400783aa805b010c5268a5114ae00b430c80f4805b00bc5248d7b034233ac0218c5b05e6293452b805519560b645f4828b075a291c1898a4b021e2944346801f0076382452a82b10786021c08e8de10c5a023c7248dcd17ae028c15f807b00ee20ec29d80c700b6205c2cd80eb039e37a442c88511b21003e0078a4a803f00bc01d8e09149235ec0d08a550086316c1798a4d14ae015465582d90a82392400d801f09fe1fb40e487b319d632fc2ee8a47015e0c4c4728303008a00bc6bd803b149229546758043149a295c02a87ed18b60bcc65582d90a82072465f85dd148e13fc05788e50606373403b81a106262944346801b003e1ecc0a18e0909b2023c72487210a22108403981351cb200b2022c09907ce39646c880e8807700ec52881368077295c0348a50805f295c40e8043149a262c62d82f300aa32ac16c84c71492295404786550d0a178c2dc89791b22296420080a90da6382406f8bd705460eb4017872103c602b437086fd012a29446758cbf07261db40598a370cb2029c3948cd511821fb40f7883b007500be0218c5b05e6293452b805519560b64524881d0bc629644c580df05460eb4342897901521b1c2738e5b1b2219547248dcd1bc200bc65f80af01e6010c5268a551492295c02a881d13161a144bc80a90da61b543638541011e03ec1378911028e0cec022807d01760f0c02f40fb808629343428a551492023c07d8a5081e704340218a4d0caa316c52a8a4900aa20742f18a59131632fc0578de105e632ac16c82a3075a1a144bc86cd0da61b5436384e71cb6131c2a0808f1c92373413789111526238c0a380c704b60cec2978005008a152c557807d0ef233b447280f2821b169c2d982b7000a33ac55781f711ca1124077407d8d62291419a402f8086293452b805514aa292440e85e3131616e4200868512f202a436986c7099e15040478445005e051c16d89110b1603ec528402f949a178c02a881d131616e4200868512f2133c2228a49011e1a7419d826f008a1b0401780bb00fa294207dc83b0c7500be07d802e81bf010c526898b14ae20742dc806914a102a60218a4d14ae178c70480a901ca2942054cbd70086316c1798a4d14ae015465582d90af20eb46378d910caa131c5248be901be0e4c3b681870cb21164053ce49146a18b4054405580aa01740538a5a81f70f44480894a81eb295c3468421120209ac38d869281d3373442881710891010e0218a5081831a6409f40a99b9a296472d84e702e1025652486f5132d020652484b1032d01f652b8a49011e2074072894d127501ae3d5838c8087295402180e50502292a016cdcd0b5e114c1fc83470b3600b2034c0c100d608e408f404394aa010c02a8a490ae22952021ca510b120a0434c88191495) (ReplayFast.packedGroup 6 0x29943468a4919d6295c02e8cab04d2316c17982d914a200ec24e841307da24140fc89b514aa01445f4828b075a291c0fb85350132292c1dd8cd5104a372c7248e0900be295c5248a510076127402e841307da24140fc89b514aa372c6758cab04d2316c17982d900a22fa414583ad148e07dc29a809914960eec66a88250566051c2738e491c12123c5eb81b1034e0afc2728d7b066201dc010805b002a32fc03d82bd0c3e187439485af0bea166c246805700aa10da02fc0db1bc232fc313845717ae069c47282bd1af60cc43948077003a16bc00f805b0b36042c535405594ae070c41680550872096202bce091cb600ac0374055888e110c26985630d9e070a00aca5714a200ec247814707da154403d861f0c3a015452b805d1492294401d814704d22934137866702b61bb434e80a112ce258c44886dd0ada016400a4055888e110c0e184d30ac625c2028ca4914a209a4526826f0f62295c528868d02f5011e65583df02ae2144287833e808b0414093830e808712740c6403d81ca294201dc03b0026000c52c403b80d204da017c619115d00a60f18150803f189c508401d80ee11ea00dcde1003d005629a81c901f9000e001866b14a100361b080d080131a643d586de800700a452989a3001e29245288699001a295c0a6803d0086172452584b1005e00744178aa90a6a0264001845d03fe06f415682f100aa0a5a001c00f14ae0534528869913460074417802f155214d404c80130f56187c31d80bd00521724258803d1496010c52986651492000c00a80090a6a12c44d18a49027a07fc2cf808907560a5c05f83150bc602042e240098b1e088c1538a4d1386285400488f9009e177c3c886a90d5a204c4ad829713f61b8c4ac82b50c6e16d406b40038052294434c8a571346172425887ab0cca292450a800300261c840f1884911e619ec03581f30386271410b84f509e5000e528869914ae010c007814d0052000c528803b1491000e4d185c90962294c52480130a6a212400a80030036050c0e4815d0b061004130877100d5000e52b80131092003c0148a510d32268c2e484b1007a292c0218a5314920eec14b8003007e013c47b80450c3e26b411c809102da10d4046821907ad00760148a510d32295c4d185c9096200f4007814d0f56199452485630db205b4449867b09ea1ab4147801c805f00a4528869914ae268c2e484b1001e053401e87ab0cca292439088f30cf6158c36c828f112613d4356801d80461b7c414809b0466054c2e34015949206340428a49003a063410885e31499003652b8a510f561a6401486651346003c52485c9096228540238a510086003c0a68a49005200f434c89a30b9212c4529862d105e2aa404f8e4914a2187c0078a49149602dc0878083002a00343818d7b087e01f40388dcb005d011e2b186d902da25d42e581b90d2e19ec46d84f503761b7c41482071065010e34c8a4900f602ac30f816c807b294434c89a30b921eac3328a490dfa010c0b6871b124205cc01e87e88087294430c85ca807b0a542a4886c805306dc52b40218c4e11ea00cc0c114a1004e0098029004229240098a5714a21a6439084211496043c52981e703d21174724862d0a6a003c1f3803d007e138c027805f11ee0f0c1e083c903ea372c1cb83070032112c6bd83cf0e8e00ba01eca490026295c52886990e421084525810f03ce3924529862d001e00f42b78043072a0ff45308dcb1af600ba01ec0211492004c52b805d14a21a6439084211496043c0f483e706823924529862d0a6a0ee418088cb03ea014421f8d7b017200bc0438dca8053292439080aa804329240098a5714a21a6439084211496043c0f381e907ce0d047248a530c5a14d4083810901620eec0b588cb057607c40fa825f1af600bc6e580670779004e52b8a510d3200f40098a5700ba0f9c1a08a530a6a29240108dcb011e0f0c15883fd10de019c303856f0b1e0ecc01f8301052e10fc03684ad0952040c2a68880804300a46bd8a49021e29447248a530c5a295c29a800f07ce008401f804f09c6042405d8619112200bc1e083c9028a289c25781d905e216dc1e780188043295c02e8cab051a0b6452480291af60684009810f14a233ac7248a530c5a0f9c1088c5b05460eb45238313005e18646c88021012900f652589010a6e1864351882d0f2d00be7048de1001e189c0d08ceb14ae01746558bd7051a0b6462d82a3075a291c189834d00b62fa415f8077102e166c075802b10b221446c84029802629240878a5700ba294434c8ceb1c92294c316800f0c4e378465583e709ce29842f68d910c3a187c5eb8be9051a01cc1ae82d903ee0eb45238029072a023c41d825f060100a66e580ef086a396a009ca49021e295c02e8a510d3233ac1f383411c92294c316800f0c4e37846558e0909ce09a45428a4d18b60bcc16c802914c200bc2f6898b0bbe364405d8bd717d228945528e5b0546156c15f82a5099e07dc0a580e10cb203bc6e5883b002628d4016805700ea060c13d89eb086100a652b805d195629241348c5b05e60b64542810f14a233ac1f383411c92294c316800f0c4e378429a8e091af600f40658d91008e03dc30c8be917ae0afc1528851148e25ac00f811300b6205c2cd80eb005621642ca8dcb14d620ec1c0802d058200a414b404794ae))) (q (ReplayFast.packedGroup 6 0x2abc3c4896b152e007c2cd806f006e316c111809f0081000652b8033093a0b8c524801100162954317818d0002017429a81c90052063c1d5803f009e17fc47b82b3054e020c310809c801b002c52a8a53000e292400889a3001a1244009870b0dda199400440139c9238240058a550c4e37846e58a531b2200440038a570c5e03dc1a6805b1af601746558c6f05f219543168c5b05e60dfc2bc85a500f225ac54b801f0b3600d44288015021629ac00c8458801b295c008800b14aa294c00389a305c600045248a15001e19943d580231496002402c86ed02d2138c1e88179001a0e5405640118016295452c8013002229440038a52802300040058a5514b2004c52b805d07ee0d0400b801114a2295c01e8a61103a01fc52540119af6123c2738e5b1c9238243138de11b9629446558c6f05f20a342bc8ceb03ee0eb4523876d069a016c3c4849d1492294c6c8862d031a25ac4128a97003e166c037802b10b22144008801917d1005e6758a511492005c6bd81a114ae017452c80db197e32ac63782f909ce004c72d800b14aa189c6f08dcb1c9238241f48bd7075a291c189834d00b61e2400c8a4b17d20c84087815700ee007c2cd806f0056011c2d78d8f08b2088c04f859c8033295c30c80f4802f2964528801314ae20741fb83410016295400083f1149601fc53040158016372c09d4011801629540038a5700ba33ac5eb8132801f1a04071400b94ae294401d83ed0016292402e808f000214d424e878307860ac44e1813d14a60b8c2b2800f1492295c01d849d05d200cc2f68a4a801f0ecc1bd814f0092009c1ca87ab0159002e5288a4909b2295c0058a490c320174007808f0002292c1ba83770145003e52b800b14921864525808f0002079c00780670765003e26c8a488017002c26c8a488017295c02e800f1492023c000853506ea0ddc00a850b004a21bc471801107660394334800b14a6292c1e882ed0b1e014c4e5829709060ffa00ac0150e42006200ac37514ae003c1f68a4900ba023c000853510de238c064801101ca19a45298a4b07a2163c029881d129a10fc1dd860f008a018c1874011801e292424e817d09b100065248269149a00041378214800329245288269149a000405d868d00f500065298a4914ae005408e8a51007609a452682e70022295c5248a51007612741f68015054e270c29a8001018605bc06780f105ce099413680210852226400d401194b2004431780428023292452b805d14a200ec1f68535013220946758cab04d2316c17982d9149a005408e80070af20eb452381f70caa31bc0008627002e00440648dcb093a0a9c0618de1029207e466a82e704ca09b41378e491c12296400e8bd708b22fa40c38331069a022c02d801f0b3600bc6bd85ff0b5e101c65f83390215000652b8a51007612741f68015054e270c29a85670002034c35b816f085e295c5248a510076047415382e7093a29645288269149a09941368a53113218bc2ff400194ae2924528803b093a0fb402e8015054e270c29a8149028e0b9c000809904ca09b407884830036294c52b803b0ace017444c83ab0896118c0128a59047226b44d181af040213ba00dc5ff11e9005652b805d1492294401d83ed0a6a026424e8a85005a29241348a4d04de007400a801a805b295426c83c30f060ac41bb813d07460a4c1ea8039063a01942be401d8d96295a00dca5914a6189c6f08a4919d6295c02e8cab04d2316c17982d917ae0a8c1d68a4703ee292c0878be9057e0cc4528803b093a0fb45268e491c12001c171862d006600b4195801b00b600746e5808b003e166c0178d7b0b5e042c535402f949209a4526862f14a1007652482b10aca01c200aca571492294401d8021002a112c02e853504da127413281a50b6e07e42a383ed136a29543ed8df70132241441284130566372c0a380cd09ce32ac1348c5b05e60b646758e491c1205fc247848300a2292c5f483bb05160eb40fb8a4717ae06c40d382bf1b4a35ec1988077003a016c03d861f0c3a015472d8789003e36442cd885110b2015a010c5670a9a034200aca5700ba2924528803b07da14d404c8a8504ca09b40c980150782008402682ad023200c42be8a4914ae0174528803b07da14d404c82ad023200841e0814703f204f414988910c4e0ac46e582b3149229440bf8a570246139c02e8cab04d2316c17982d9007633ac542826f1c92382401f830b0a4a05e45eb8d7b12ce258c15181a1005e0eb45258be9148e024c15f8313016a01dc00e815f003e016c08080ff06da166c02c833d005a123436b863b0b5e015c330809c8063292452b805d14a200ec1f6853501320ab408c82b11b9605fc1e08123093a32ac1348c5b05e60b646758e491c120e5c2c18bd70362069c44882a31af600fc1d681f702f227ac121804b148e0a1465f82b9062601ec22b861911ca292c5f48077003a0f3415e801f00b637846c787290b361e84018404d9492294400a802102fe295c1e0803b093a09a45268a8504ca09b4137853505be06f40df8413028e07e408b857d052600bc5258891009a14940bc898b012602d40b185ff05c6294a010ca490782295c528803b093a0fb4542853514aa13643c182b106ee04f41d1824107aa058c31840159492295c132826d14a200ec29a849d04d2293425a88090b6e) (q (ReplayFast.packedGroup 2 0x11fc000ca5700ba29240008a4d013e000c1f680608007295c01d8a50800300440018a51001a396452b805d1956002c52a8a53000e31bc17c86810caa18b46c880110c4e37846e58a491c92382431789a31af603dc1a6805b142a003c5258be906e20eb40008cbf0cca1eac22b800910521bb427180050aa6) (ReplayFast.packedGroup 0 0xa5714a2000c0038005000201a2003c0010221001600086828007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400081000844000008080001000000000000020044020000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400081000844000008080001000000000000020044020000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400081000844000008080001000000000000020044020000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 77, 86, 90, 101, 156, 175, 183, 206, 210, 215, 228, 235, 250] 0x400081000844000008080001000000000000020044020000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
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
    exact (j3.mp hpred)
