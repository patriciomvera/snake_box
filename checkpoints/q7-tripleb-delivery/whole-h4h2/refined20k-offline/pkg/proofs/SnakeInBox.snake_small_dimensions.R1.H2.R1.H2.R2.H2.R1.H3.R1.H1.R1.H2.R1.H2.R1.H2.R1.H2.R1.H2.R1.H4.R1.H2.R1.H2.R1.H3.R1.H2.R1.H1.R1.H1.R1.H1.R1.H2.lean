import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e234466891)) (.fork (leaf 0xee1d439833) (leaf 0x10d613424))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdcdb224a)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2444688b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11d88a)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12d82a)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be35c69897)) (.fork (leaf 0x1021e43a869) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1be35c678c7)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe75c738c)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a224447889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xcdd94242)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x12222408809)) (.fork (leaf 0x16a2a452825) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1025fd3f8)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235462895)) (.fork (leaf 0x1ea1d432855) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de33c5788f)) (.fork (leaf 0x1da2f45682d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3ac6686d)) (.fork (leaf 0x17627c4e89b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe25bd24e)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2444788b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x5a034)) (.fork (leaf 0x14227448821) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xfcdf23e2)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c6a899)) (.fork (leaf 0x18624c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb5d64234)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1be2844f89b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xee5d53a8)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1101e9)) (.fork (leaf 0x16a2744a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd5da4246)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x15a29416825)) (.fork (leaf 0x1d22a453889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x132834)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235469895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x110619268))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xee1cc33863)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1722644a889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xdfdb824c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19a2744680d) (leaf 0x13c848))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xc2d7e23c)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x5)) (.fork (leaf 0x14227c4c821) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x12e8ac)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021fc3785f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb1d5c2b6)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1101f7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xeadce252)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23a4728a9)) (.fork (leaf 0x12e25449883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd1d9c244)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xba1540e815)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1318b2)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3945a8a5)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de33c5786f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xce19431823) (leaf 0x128820)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1131e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2402803004003004)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xffdf825e)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1c23646a859)) (.fork (leaf 0x11e23445883) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb9d6c236)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xf25dd256)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f63bc7586b)) (.fork (leaf 0x16a2744a815) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd95ab248)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762bc568ab) (leaf 0x1538f6))) (.fork (.fork (leaf 0x10a16f) (leaf 0x10a60d418)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ee35c3b857)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1422644b889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12689c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2744888d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc0d7a2f2)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023f47c881)) (.fork (leaf 0x1c22844f89d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xf85e925a)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021f43a86d) (leaf 0x1378be))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1b235c6a8d3)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2744681d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1298a2)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16228448889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x122814)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14f86e))) (.fork (.fork (leaf 0x10216d) (leaf 0x1035ff3fc)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [43, 59, 107, 123] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc39857) (leaf 0x11462126a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17627c4d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe35bf37c)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x19e2bc4888f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc7d8830e)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x73066)) (.fork (leaf 0x1c629451883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xfedf625e)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23646b859)) (.fork (leaf 0x19224444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xb7d68236)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xf05d9256)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16a2744c895) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x124898)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722c454889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x10960b414)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 18 3 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea354698c5)) (.fork (leaf 0xfa1d439855) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622b45288d) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe0dba24c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10f18d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc4581300)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x4e01c)) (.fork (leaf 0x1822844f821) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xfbdf025c)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x12622c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11a804)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023e47b8f5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xecdd2254)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23a472869)) (.fork (leaf 0x1a626c49883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x123896)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x1161a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x106605262)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1dc33837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63ac5d8ab)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe65c5388)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x11018f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xcbd9031e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x11620c05803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x130830)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1b23544c859)) (.fork (leaf 0x15623c45883) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbcd722e2)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf45e1258)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdbdb024a)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xea1942a845)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x10c611266)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1b23542c855)) (.fork (leaf 0x1762bc5588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e27c4b817) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdd5b324a)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2744688b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbfd782ee)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023fc70881)) (.fork (leaf 0x14227c4e891) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xf75e725a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021e43a839) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3ac668cb)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3545a875)) (.fork (leaf 0x13a2544681d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe7dc838e)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xced96242)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x15222414809)) (.fork (leaf 0x16a2b452825) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x102dfe3fa)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 20 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x105175) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da394668ad)) (.fork (leaf 0x1762744d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe2dbe37a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d6394718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc758723e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x6d05a)) (.fork (leaf 0x15629451883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x12f8ae)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23646b859)) (.fork (leaf 0x13224444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xb6d66234)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be2844f897) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x12b826)) (leaf 0x19e32463847)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd65a5348)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xde19c17827)) (.fork (leaf 0x1722a452889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x108e0a264)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba35469895)) (.fork (leaf 0xf21d439855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023e440879)) (.fork (leaf 0x17a2b45588d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1722844c889) (leaf 0x144681286))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe05b924c)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc357f2fc)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7)) (.fork (leaf 0x1c22844f891) (leaf 0x160eba296))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xfb5ef25c)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x138840))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb2d5e2ba)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12a824)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a625449883) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd2d9e33a)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x105e04262)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be3646b857)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13683c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1622bc568ab)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023c4778e9)) (.fork (leaf 0x13a26c4681d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d239471865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1005f925e)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f23646a899)) (.fork (leaf 0x15623445883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbbd702de)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1498e2))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x12c8a8)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13e2644b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12581a)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b45582b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x10ae0e41a)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1348b8))) (.fork (.fork (leaf 0x10ca17) (leaf 0xea1cc32863)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22644b889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xdf5b724c)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11e80c)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c470881)) (.fork (leaf 0x1822844f899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf95eb25a)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021f43a83d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xe9dcc252)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a22c448889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd0d9a244)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xda1341680d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x10716d) (leaf 0x103e003fe)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(bitC h 53 0 3 (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x17e2ec4f89b)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x11419b) (leaf 0x148689288))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe45c124e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x10f1e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x120810)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2102202402803004)) (.fork (leaf 0x1c629c51883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xff5f725e)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19226444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xb8d6a236)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x10ea1b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf15db256)) (leaf 0x1131c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd85a9248)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22e454889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x10716f) (leaf 0x109e0c416)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 18 5 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 3 (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1ea1d439865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3345688d)) (.fork (leaf 0x15a2944682d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13e2744d893) (leaf 0x145683504))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12781e)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x116a2b)) (.fork (leaf 0x11318d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x5602c)) (.fork (leaf 0x1422744c821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xfc5f13e0)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x18622c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb4d62234)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023e47b8d9)) (.fork (leaf 0x14227c4d897) (leaf 0x1478de))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeddd4254)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239454869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd4da2246)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x14227c1081f)) (.fork (leaf 0x1622a453889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x107607262)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11762744c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ba354668c5)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2844e88d) (leaf 0x1458da))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe6dc638a)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x14224447889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x121892)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x14620c11803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x101dfc260)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1101d9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125e44486))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbdd742e6)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xf55e3258)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x142854))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdc5b124a)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec568ab) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1021c434831) (leaf 0x10ce12422)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc31833) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14167b284))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c23746689d)) (.fork (leaf 0x15a2744688b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbf57723a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023fc78881)) (.fork (leaf 0x14227c4e899) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12d8aa)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be35c69857)) (.fork (leaf 0x1021e43a859) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1a233c668cb)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe7dc8250)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14224446889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xce595242)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x102dfe260)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3544a855)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762744d893) (leaf 0x146685286))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe2dbe24e)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2444788b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc6d8623e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x6a054)) (.fork (leaf 0x14e29451883) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x12f82e)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b235c6a859)) (.fork (leaf 0x18628c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb6565234)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4b88f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xeedd63aa)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1aa2744a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xd5da4346)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a452889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x1328b4)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235469855)) (.fork (leaf 0xf21d439865) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x2023c440871)) (.fork (leaf 0x10f1ab) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b22644a889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdfdb836e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2b44680d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc357f23c)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x85)) (.fork (leaf 0x1822844f891) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xfadee25c)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021fc3783f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb255d2b8)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1111f7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd219422825) (leaf 0xeb5cf252)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23a472869)) (.fork (leaf 0x16625449883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd259d338)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2bc53827) (leaf 0x150870))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x105603262)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xee1cc33837) (leaf 0x115623444))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x17e2dc578a7)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x114a27)) (.fork (leaf 0x17a2744d88d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1288a0)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1161e3)) (.fork (leaf 0x19e27c4780f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xca58d240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235464859)) (.fork (leaf 0x13623445883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xba56d236)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1121fb)) (.fork (leaf 0x1be27c4b81f) (leaf 0x149862))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12c828)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd9dac248)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62bc568ab) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x10c16f) (leaf 0x10ae0e264)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(bitC h 48 1 4 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1141d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x134838))) (.fork (.fork (leaf 0x10b13f) (leaf 0x20238440861)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1722644b889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xdedb624c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc157b2f4)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e470881)) (.fork (leaf 0x14227c4e821) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf8dea25a)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ee35c69857)) (.fork (leaf 0x1021f43a85d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3ac728e3)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ba2744681d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xe95cb252)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a228448889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x122894)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x13a2340e80d)) (.fork (leaf 0x10e1a5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x10616d) (leaf 0x103e00260)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc33857) (leaf 0x114621440))) (.fork (.fork (leaf 0xca15424845) (leaf 0x14227c4e89b)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23bc678af)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x147e88288))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe3dc037e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x10d1e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc8589310)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x79072)) (.fork (leaf 0x15629c51883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xfedf63ea)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c4c859)) (.fork (leaf 0x15226444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xb8569236)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x13e26c4781f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xf0dda256)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1aa2744c895) (leaf 0x141852))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd7da8248)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22c454889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x10116f) (leaf 0x109e0c264)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 0 (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1aa34c62895)) (.fork (leaf 0xea1cc32855) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2b45288d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x145683286))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe0dba372)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x11218d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x4f01e)) (.fork (leaf 0x1c22844f821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xfbdf03de)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14622c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb4561234)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14785e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xed5d3254)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239464869)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd45a1246)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1422741081d)) (.fork (leaf 0x15229c52889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee3646b857)) (.fork (leaf 0xee19c2b837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1722dc5a8b3)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422744a81d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe6dc6250)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ca38c52865)) (.fork (leaf 0x12223c46889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x121812)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x19626c45883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbd5732e4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf4de2258)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdbdb035e)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xde19c27847)) (.fork (leaf 0x1762b45588b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1021c436869) (leaf 0x10ce12266)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10e615266))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d62ec578ab) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12681c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44688b) (leaf 0x128649276))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc05792f0)) (leaf 0x16a2cc51833))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844f89d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf7de825a)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ae34c63897)) (.fork (leaf 0x102a03) (leaf 0x13783e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de3ac678cb)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x129822)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1a224446889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xcf597242)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d452825) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x1035ff260)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39867) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17627c4d893) (leaf 0x144858))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe35bf24e)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d639471863)) (.fork (leaf 0x19e27c4888f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xc758730c)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x72064)) (.fork (leaf 0x16629451883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xfe5f525e)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c64859)) (.fork (leaf 0x15224444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0x10914b) (leaf 0x11b806)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1be2844f81f) (leaf 0x148860))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12b8a6)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16a25449815) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x124818)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22a452889) (leaf 0x152874))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x10960b264)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1d439865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023f44087d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b22844c889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe05b9370)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be35c6789f)) (.fork (leaf 0x10e18d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc3d802fe)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x87)) (.fork (leaf 0x14227c48821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xfb5ef3dc)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1ee35c4b857)) (.fork (leaf 0x2022043c841) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1161f7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12a8a4)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a625c49883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x123816)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbe15c0f817)) (.fork (leaf 0x1101a7) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x105e04406)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xee1cc2b837) (leaf 0x1368bc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac578ab)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023c4778d1)) (.fork (leaf 0x17a2744d81d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe65c5250)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ea394718c5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1005f93f0)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1f23646a859)) (.fork (leaf 0x13623c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbc5712e0)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf3de0258)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdb5af24a)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x20230440841)) (.fork (leaf 0x1762b4558a3) (leaf 0x154878))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x133836)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b2354698c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xde1ac33863)) (.fork (leaf 0x1d62ec5588b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422644a889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xdf5b736c)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15a2744680d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11e88c)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x20238460881)) (.fork (leaf 0x1c22844f899) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12e82c)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb155b2b4)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x10d1f7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14685c))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xea5cd252)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e23a4728c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd159b244)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x10a16d) (leaf 0x131832)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 16 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(bitC h 53 0 4 (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39857) (leaf 0x114e22442))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x17a2d4568a5)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3ac678af)) (.fork (leaf 0x11519b) (leaf 0x148689510))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe45c1380)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1111e3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x120890)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x610a212422843084)) (.fork (leaf 0x1c62cc51883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23646a899)) (.fork (leaf 0x1922a444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb956b236)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x10f1fb)) (.fork (leaf 0x13e25c4781f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xf1ddc256)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xd8daa248)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x153876))) (.fork (.fork (leaf 0x108a0f) (leaf 0x10a60d264)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ea1d439855) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2b44682d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e2744d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x12789e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x2023846e8a1)) (.fork (leaf 0x11518d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11f88e)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x5702e)) (.fork (leaf 0x1c22844e891) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfcdf225c)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x14624c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb5563234)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227c4d88f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xee5d5254)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x16a2644a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd55a3246)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xda19416825)) (.fork (leaf 0x1722a453889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x10760740c)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 24 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x106a0b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da394668c5)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744681d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe75c7250)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1da39452865)) (.fork (leaf 0x16224447889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xcd593242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x1025fd260)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1151d9)) (.fork (leaf 0x13a2444688b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11d80a)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023fc7b8df)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14a864))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf5de4258)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdc5b1360)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62b45588b) (leaf 0x15587a))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10d613266)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 15 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd4c4cc41498296052435c435f823607121aec1ad039d0d6e38c89a086b305140ba81e686af0b944d243558fd21fac4db43538aa228ac2a74351933a189451a8622869f269444682e6869b1f6c52187d8865b0cb44d14349933a1c442fe834886971e1c3a887b086932674246891f0c4909660f383430ec61f8203ac07509e6268a128c25904a10d1e16482c5038d0d1636883438fda1f9c0f3433789161fb43da43358aaa2662199c339066310cc202432b90ba0caa197c9a505f60b9a196c19d10560cae43081e6865315644cc425184a2070a038c0710d2d0c9e21984350d690c9606c80db038d0c8621b8404863b201440381c4833b268c413819d10550c6e03780a686272694129827486173864714426984d231ba17ac26918d90b8e1348c6a85c309a463442df84d2319a10ec21d16fd0b7610e8b7c85b308745bd42d3843a2de2168c21d16ed08b61168b70859b08b45b742c1845a2db2159c22d16d50ac61168b68845f08bc5a942ab845e2d42154c22f169d0a9e1178b4c854b08bc5a542a380162d0a122c24515e10a661228aee852b0914576428b848a2baa115c22b15a108c61188ac084fb08c455f4235846a2aca112c2351561087e551821f044a2a5213dc21f152109e64cb8768821726440854089932a022203bc99100ed015e4ca805684eb0bcc173426f8caa2884329426b8cb216f431540cf819e266a134cc630002319212bc6bb0d7a1afc36081e70ffe20044db424b85fe0ba2124c06f00d5091e5648acb048313c44d0422f968e080c5a4422d96ca2d9c2e9422796aa27845ab422397022e0c099c133133a17d210ecb7304222dd210dcb3316622c1c4ed8b0880172bd40058243048a2cb410d8ae115e22c04005824504562cb410d8b2f162a2c5c5838b0915fa2bbc1238ade84372c7c58e8ad713b22b62005c24904960914579824315ca090456a8231158e08bc10e8223044e08b410d800b1c4e389452b400b8016299210dc21b14e508b61168a7c844f089c545422384462a6a10ec21d155508be1178ab884972bd45824249848a090c1158b1916362c1c5848af516022bc4571824795a22b244e98aca843f087c53f81e91501087e10f8a82848b2b9c1078ae8848708ac1208ad28457090c122822b044a087c5528aa7153e2a4c54a8a8f150603ac5404245846a2ad2121c231158509061208235045e2ada120c231158908d65568003155d08c655d81f1157908be10e822b15510876111821d1531088e11382231511089e116822714f508b6116822f1c4a388c52a422f8016298a116c21b14e108ae10e8225152d0876111821d150d088e113822314f1089e113822b1c463884529422b80162982113c21b14dd089610e821f15090876111821d14ed088e11182251c42387c52842258016297a111c21b14d9087e10e8a75043e088c70e8e1b1499088e0058a5a843f086c534421d843a087c70f8e1d149d087e0058a5c843b29ac10dc99514cd002e4c88a588013002450c800a8433002450b800a842f002450a800a842b0024509800a84270024505800a800f00244fb800a800b00144e38006842300144e28006841f00144e18006800700144e08006800300044df8002840700044de800283e300044dd800283d300044dc800283cf265c4c989b2838f26544c889b0838b264c4cb89ae838726444ca89ac8383002c4c48008837f25fc00541bd92fa002a0ddc977001506e64ac800a835724dc00541a7926a002a0d2c781000d068e3bf8006833f1df4003419d8ef6001a0cdc779000d06663bb8006832f1dd400341958ee6001a0c8c771000d06363a6800283131d2c00141878e92000a0c2c7470005060e3a08002830317b4003417f8bd6001a0bec5e9000d05ee2f3800682eb1794003416d8bc6001a0b4c5e1000d05862ef800682bf1774003415b8bb6001a0aac5af0005053e2d580028297169c00141498b46000a0a3c517000d051628a80068287144c00341418a22001a09fc50f000d04de28680068257142c00341238a12001a08fc507000d047626d800282371364001411989ae000a08bc4d5000504562688002821f133400341098996001a083c4c9000d041626380068203131400340ff8986001a07ec4c1000d03ee25f800681f312f400340f78976001a07ac47b000503c623c800281db11cc00140eb88e2000a074c00708de0012073c00708da0012071c00708d60012066c00708d20012063c00708ce0012060c00708ca001205ec00308c6000205cc00308c2000205ac00308be0002058c00308ba000204fc00308b6000204dc00308b2000204cc45300110256225800881271124004409188820022047c3fb001102361fc800881070fdc004407f87ea0022034c32500110196125800480c7091c0024061848a001202fc2430009017610f800080b70874000405584360002029c2130011012e10880088093083c00440478236001201fc119000900ee0808000806f03f4000403581f60002019c0f9000100c60488004805b023c002402b80be0012014c05d0009009e0168000804b00ac000402380520002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0xc642084103840604d408881028b37226c1ce437d83e20df21c1c383133506de0d681b684d709ac4ce420783fe081a199c3331355165633181a116662cc42c8858b099603bc4cc42bd857627f415e4593857e275c15c458f83a227ac0ea457f93421a7c512869c8a3713b410786d910ea146a207c40f135515f620289aa8af7103c4d5437786ee26a22bcc69b134115de34c89a08aeb1a7c4d0456f8c5a26722b5c0010e9d157e46289a6842f085c4b24559800a1e12227c219089d02ae05589988aaf0ba44d245518aa226622a9c55313311556107851a8a9f20b44d1452f9052268a044c0870111088600082208a5b20ac4d1429b8536268a14ec29d13450a8615089a2853f0a7c4d1452b842217ba035c1f100d502be0578998814f029c4cc40a981522662056c0ad133100be0f4802e87030e044d4437f86fe26a2090c211024105660ac899c82a7054c4ce40678006019a0abc1571339146610185b08a2f23244d345158c522672289c62313391446315899c8a1f18944ce450d9196269a285c21912f5142634b89a08a0f23044d340cb8196266a203c407135514162bd899a89bb07c426e44f58afe266a279c575133513c62be899a88ab15dc4cd43938af2266a004c00908a90e361c683931369124e4ce85f3123e18a2154c2030d0e17442d84295934e249421084008087010c249899c846b0aa414a8b3b167a2ccc598821b09e20a5459d821b16622ccc59e858b163e2c8c5868af5046913c64cc80e1163a2c8c5868af504690a5614a84f109e60a5457a8235161e2bdc145847b048e09f4112849f04f62a344e58a8e89e70a545848b0d15ea08d2278cb07161a2bd411a43f79a4e0fdc694415182a22672275c9990e1613bc19a44e7977219845dd40d181a2266a26fc99901be02a226dc86f10ea26da24fc49f154110d621a8dec89b310d46f54295852a2ca2123c247159911ee23d8ada89af268c3ae8889104d13564d084ed09a7268435f869a89a3268c17f875d105d133e60586c31819133669388631a51132e33581a903ce00140e344c9989207fc62344c79832302c4fa8c0c898b33543f78cd6898721c44db42e585ca26921efc3df1351130611e8380897f044c1bf4469923611a225ec4ed111212ee1a1847103cd12e627284e709c2268c4cc82f7014d12de17489ff05c90cc619889aa896717e42ff81c483ff07fc39d899a8947077c0e8447d83be07441bdc1b50366070a163c5030ae90b0e306860f03890a8e1bd89a8850307a423e42438c12180c0e2422f8f1224643dc422d93421a7c518869a81ab16ec34b403b807601740e140cf9336033c4eb80d4845724644538438844f0b1c16189b4843b33541408cd68017089c251821d045a08c45b1822f00162bd41158afd0546086c588400b8546086c1218b151656002c5a244a384462e32113cba1173e128c5c782271721128e1188b5f059a0b74155c223171508c615584a3052a2cac1188243162d128e5a08295164e2c7458f8b3f16662774598429584622c4c57a8235843e2be2118c21f04562bfa10fc295094612cc1188235093e087a259c247159d128e23d8adc893f2a7425a8a9e893b31540038c56893732440028c928933327c3c68ca0892f125c4cd8d5d063e356a24bcd5b1136357224acdbf1242370221acde9086a379a14cce090432382a122ce110012384a121c22b1606091423d824315c108ae14c8495048e08aa24ac47b15bd091e56489a11596091c03a8998891f32144d4823f190511fe2e1869688f72b5c0438ad888f32cc459985a10b3a079a23bcccf19c6339466a8cd71992280c660447583ce083c0e34473934e06640c888c088e31d5c3dc446f910a22044db446d886a103a235c6bf0d7a0d0a234c90b148e2412233c69d134111962e1869c88c7246c48444619336107c22fc51d0a3e071222ec78908b724644844183934613ac28f8829030607121c8cda30722369222cc9a102c2056c34c410f9342043c0f3816d02fa1a6222bc64f0892043c0f34453933604dc0a3857688a311143698354889b20944d1444b8d2a2682224c64b02be193a222c6d50db20d0a221c7330ba2192a220c99b0e66192c1b085cf09ee079a21dcd271a520b2c43b89a28873241451b890c886b10844d3440b881626aa02fc2b500be0aea217c8a3114a0712215c627133910a60ad816d0c9910864a189a0883f266c2bc8123083b16140f3441b8aae266220bc7930f2a0712209c3b1077226d2208c89b133510363fe880303cd048e4cd8579024615d2204c8271345100646189a687ff21cc43c81e687fb07e41fdc12503a50fe61c089e506f50ade11982d5056d0fde435886703cd0fd61a187b287c32efc5ea43d589ee1ad21e9ca1f0afd034e069899a878720bc4d143c19332158c2b48552842b374c10a8dd4877b047c09f8580876f27c40e8435d83e60d72165cd27059634a21dac1e707671d5c41743af85ca26921d5c5f31211021e043850513350e8667c8d0e8427359c1098d68871337cc1c4439d85ca26921c5c33908090dae1b58dfc87130dac6fd43878eba268a0dbc1b713421af435c43858ec2269a1c1c89b09620d821bec51d09b90de617389a486eb196c32f89b686df1f8c51087e086db1ec452187ae86d737dc10b8df886c70f9c4d44361933615d4515857686a7)) (q (ReplayFast.packedGroup 6 0x1afc0f346dd8d7e155236cc9a7036e16fc0b485068dab0c141bc46d386ae1b4612f825b06f51b3e4d2855714020de2366c6c514821b2a364c48b0d911b2e254892f0fbd1b2648f86c78f6628f43da46c5895224bc3ee46b189ca1372356c6bf0d691aa61a181e70eb208ba2a7c1ad13461aa434d832d065628942a7875703ce1aae35f84fb0d691a9e4cd88970d4d1aa64a58a2908da198419646a79336140c25884f28837288c20d46a5934a0bdc2ab46a3880205ec286469f839e27a40ea469d8ea20712240c48105011a6e2e786bd0d6d1a660c081690d6d1a5e48c83b58eba04163d881050f710cb64d1832d065613b41da46958d2a0cb227cc99b0b0613e4282469588b206da343c9a30eba25042044679891a24943d846739332221c24686728cef16141ac4673933213bc38c85508cd317cc30584a3133919960ee81ed03a50a564d3875d0b860a52330c5cf036d03464cd81f901a10506284814108cd135e4d1894109ad041e08385128cbf1adc35a85cf09ee0d0a32dc5bf11ba141a309c1ad0c2502de04380b709e519561ef83db0fb1191e27b85830b01191624282808c03181430081c48c870c4417546398fb21f740ca84568bef17ec2fb81c48c6f121c140434193560d044d4462d934e143428b87590b7e079a0cfc517033e1002315c46b068618a62df85768c4f1d4c2b5424184822662312c039024e00ba311c239044100d601a80330af9188639687028c3f062c0c783468c3b0cfc19e81c28c33056430bc18b031e071a30ac31105d5184e0f981df024a07621fcc3f91351108621089a688d317f423445b18a4e1372182c3051112268a2d7c26104c6070a2d6c7670ad516ae69a8d370596346c67e8d068b53266405789d10151169e4cc80ef00e602aa2d2cd831b290b866bb8d5305c1168e6968d3e8b430fbc68e451d9a063472265cd031a2d132666d8cf084fb09f4662449f9962331224eccb11995126624e8498893730446124495982230aa247c2d117f511d65f38bfa88c32f9c60042b185622f52111c223175d111e5ca8bae887f088c5d44435972a2ea2212c4250b6234ba212c3ef0b5e34621f7c3ef0b5a34121f7c2df0b5633ca16fc2b309923372159c27d0936331a13ec3ef04fa0acc16f8c7887df123c659427d87de09f42d48c3c87df0fbc2d38c2687df0fbc2d28c1287df0b442d18bfc85a30b442d08be885a30ac424f8bd68307039c07184531336107c28e8461030a060a158c28505a22f02142c22305622eaa124c1f10491088e1528223172d0a0e14287f50fee0a0c23a43ed8cc6068426542198e3608644428927127e25ea191c9330ed908364b8876a841708341054079841a01e2045c32301150166191805884cf0c8c13343cd87de0fb21e4c3ef07990c2e21f8424859b111c1e4421f843e0b32123c21f1646091c24a8b38854b087c152830b1649085610a84348b6716cc21a46119b4236c22fccd9f1b6117d66d08dae8bdf367c6d745ed9afa363a2f5cd7d1b1917a66a582f48bcf349469d45e59a4634ea2f1cd251a7117866918d388bbf33e468845dd99f6343a2edccd119cd17666698ce68baf334c67445d585b232f2134cc3104d1172e61982688b93302460e45c7980e30722e2cc09183d17065ee8bf28b732f7c5fa400b80162f3216ec00b17950b3659182a4843f0b3410f8afa859b2bdc58742459bfe0912155cdff1c0908c61188bb284f708c45d8400b8462002c5db423584f62e62118c5b905560b74166823504622d822dcc27b173916d613d8b9a848b380c122436b9bea0daa21acde3086913666ef84d8842b36f410a45b39b76085223dcdb908f5125e6db847a85eb356417a42e39aae0b8a109cd550426125c6b04213842635b22d8cd150b5f34042d6ccef0b573364264ccc30937123c65742d999020b62169cc7f05a50b0663d82c0893331dc159448f85be126424d8c75091e321a24dc49b1929126624c8ca284d3311413442a798860a9a145cc3f0515127661d827c85bf16a416f849d18721324625449d893a31622d4cc230b4f303c2d2cbf90b472f942d0cbd3093f2ef4168cba70563088c5c942a5966e091a111c49504460b441588b59166a0a92111c22317091256590830b95ee2c2a112ca8f04490a665468224848b0c2c12282991c1d09161228e1686170c2c24a82991c1912561228e14842b08546e884951b8d085610a8dda88f711ec6e784951b8911ee10a8dd885eb0bd424b8d6485eb084c6b842e385c6125c6b142e3842635ba170c2e1092e357a170c2131ad50b6616c82e1091e323a170c49b19390b6624c8caa85a70b4c16c848f19190b6624d8c9a85a7126465442c185820b4c2478c8a85a7126c64c42c18932329a159c2b30582123c64442c18936325a159c499194909a613482b30992314a159c49d18c10a9e17a82a709923142153c49d18bd0a2e171828b0992313a145c49d18b909f6170827d0992313213ec49d18b509ee13d82d9046a2d74160427b84462e22123c24705a60acc1538b5a848f088c5c34225851611ec123827d044a09ec24f44c38b8e268218fc89b063e266a238c6bb0d7e1b0435e81e708de11c20c8c34303ce1edc0c887de880b26ac21884048877349c694843b0985167e09884a289a30bdc26844c1934a0bcc1744411935210c4260431985d2) (ReplayFast.packedGroup 6 0xae20dfc31f06221f74258899a81171afc0f386c108d60bdc18281c1022a06fc3f140898116022203cc07907e5053e04381bb0576079c43983b2822b1d5c0cb83c281e30c7c188899b09621f741a184ed08a614b2015c9ab134208443758661055e11b4043811501e226ac4d289a305ee269c0158378822b26944cd831106ae017c15a832500b6034c012837a81e324bc2e78661134213f4258864b0c12053a003c9ab000e10c44d44007800e0c7c07889ab0af61084003831f0d4a155c08a40f193561a942ab83050af6108407841bb8376268a0e0c9a30d7e1aec0f384bb0eae247448983c310da26da0ddc4ed026e14b20dbc9a313420d0c27684d7134d03c64d089a701e2135c08f86a8822b268c4d089a701e2070408a84d681a31d741174007800e26ac4d089a5055e15ec23680d10d4a0bdc4d3831106f224644cd86b700560a7a068c9ab055e11b400389a50376268c4d582af08da001c06889a1060a06dc18289ab065a13dc27e836313460abc23681c086c71aa44d3432d93560abc23680f0836f266c19686ed010e267448f87b90f661d5c3a8848708e226840db85cd06c511c60f384bd0d7e135451785768377155c188899b037613dc27e847113460abc23681c088e3079c238429f853e1afc35481e70a8e1a44239836e8a8f1a744d389190eb21ed42a58043000a268405380730c32269c48c847306dd0a7e0d689a1134e2464232829f125e1f74320429f8d7213dc35481e7000a1d643da80430a96029c03a80730d2900ae4d082110d7a16fc23284670aee151c03a80ab014e00ac011834706f6015414f46b79232268414b875d045e1ed441188870086029c34ec1e503be142422cc5c3133906ee18889a3035a11644d089a3134e1d7423881e70d7e06ec35c864088e3269c48c89a30eba1ed402187b9110e2684002869d08e21f8c23981970d2214ba238c929125a11c234ec9a108ca029c10680a900621a562bb86198b86130c4ce8515824a1862232c1df133a079423289a088b326840db845909ca07021b1c45909ca0712003c007010e26ac4d0846b01a22694157846d06c61a9417b89a706220de44cd84f7068618ac10880f30b7e01d42338547014e02ac011802b06f60d1c02d82b886c7034400389ab08da268c0438363134a26ac23689a30622266c27b84fd068607021b1c357056a016c1bd802502b613dc27e834303810cb64d2899b06220d5c15a815b00b601341bd42af886226a2106c07509de029a079c9a103ca077c23385bd133903be5998b3101de03cc0e341c19342269c0a789190eba16fc4d481e90a0e0dec46e81bd84720fe20afc17b08cd056e0af899a829f269c48c875d085e16fc200413d885e1172003c9ab035a268423587e90fd61f9c06881b50366269435c86b50ba626a4218857b08da001c4d589a9086211b44d282f701e1001e2ab837906220c1c18785af02b6106420a8007135606b44d0846b0d721902003c92f0fb2001c11f813d06ee19940e04007935626a421889a7123210543ec8907121208fc0de818706ee09e41eb820d000e25bc0a7415b935626840ad89ab035a268423586b90c81056e0ad879f0f3206ec1a186d882b726ac0ad41c187ae26d20ddc9a309da114c297415b934626844d389190d0e1d7436c84ed0685053e0e0896a81e3268c4d089a709ae24643ae86d9097903464d28363135606b44d081b50366269423581bb035a268423582f7060a034425a815b01e21d044d189a1035a282442b883b08da1a5435c83c309ca053c34e415b860a0bdc0d689a108d612d40ad874081a30c1417b81ad134211ac3f380d1134606b44d08a0910a6215c41d89a908da1f6434a86b907ce0cb41e184e50ba60ddc2e6875104721d0a068c6b50d6e021c42a84fb0a06174c3ec81e71336084418889a901a210c41f3832504660dda0ddc55706f20c44183830f055e0ab42d7899b0af6140c21086b50d72214c41d85d313520fe41bb809107ce0f5c3ec84ad0a2a053c09e8665136a10644d389a30dd21d740dd81c48a2b26ac0d689a108d61ad441d8949128e15ec21087e90fd61f9c00389a302b61e7c51e852f09da079c36c436386c6215428a84b50fc10d8e4d581ad134226941b189a1035a0bdc18289a30e8a1d1a1b1c557055e0ab41b189ab035a2684429883b13520fe43f183e706ee174c0db86b90d7e079c4d387590e910d8e35a86af0d7e1af42e9873b06c60dda3a4c8db0ab11d1e35a86bf0d7a079c195876310b11d164d189a11412214c42b883b08da26a43f1869507860cb41f384e50ea206dc2e681c50ba607a41bb823906f506ee272852e800f268421089ab0832269c4da8919000e199448389b7024a06ec232899c8e8707140f4837a8e831ad428ac0870a06266c188815f83f2032a0adc9a3035a26842358a0910ae20ec23686950d720f0c19684e50b9a057c0ad87510f361e740e28515095a1bb44cd46258d8226da22bcd1f1a6901b6036806a81fb033406080fd08ad014602886248e7f03fc07b84548e7b269417d837904aa093c1bd473b8686079c3b187e28e6f0bdc1bc47238eb21ed2080c50f02021442249c493145e10aa388c5ef1af61bbc387cd890dff366c6d546ef8b66125c1b584d905560e2412246ed83be0ff2375c1ad0d3628a433046e98ece1d4c451856a8dcf))) (q (q (ReplayFast.packedGroup 6 0x1bbe09781508c33086c152875f163910fe29485fb095a18da158c21103cd0a6614c8d9d0c221e6437740f18ef22e8c4cc8619161210fc1f087710561022614c80f10ef6339467b8cdf01111f0e14c86ee8bd303c42f442e18ef603c4170421381e2084a2dac7790b69126608a84988583045416042d3822a0b4a2eac1150ba909ee3bc827a846b1de411a4223844a1de411142318ef208c21f7c225022a1de41f78d1685671de408a8225056509f61128779022a09f2247c779044a123a16fc2250ef2045416f8cf08f8308943bc843e8f7f1de411282b0850b1de41128284854b1de411282a484371de4112821a85a31de411282d11801170600585c08b73002c2dc45a18ef2045411285a08b670a642d942158532085223dc29908f5125e14c84968bdb1dec2f645eb8ef617aa171c0f105c50bd60788d4d05e91ef63bd8d788f5f1dec6bd47ad8a4614940e247a99116142a36dc239056914be385852e826b04d409c81c28a3f147c3048280894b147c3048644883f266c06684a5083d1b5e36d86d703cd1e9e4d0867b0f471afc116452f8e62181c381423f847e26a2296c0ad139202aa16bc52f147a14b2141ccd50506335a167c2cf05ae26d203ac07513411e86127825503850ba64d282f705d11e7e09684a2896f12dc4d2479d9666162c5984695934633fc16586948f3707cc0eb47999b5a364c6cb4483933a120c38c850e8f2f368c3b28da48f0b08943bc828507c2139a3c1c7870f160712340c68113410e6e1cd89a88f03269412982fb05cd1dfe48c890c8eeb1c244d042dd8eaa1002005c77905ba1dfc5d1877d0eea002a3bfc27b00151df60c98b8e8ef735cc1a08d748ef32d544d384c316ad0a666e5892e844b089430c899909220a62078cd511a9e03c43bbc88d13311dd611a82308ee707e40ce404f825e013a3b8c4e717211dbe4d4823d07b60dda3b6c1e508b214223a8c12f0ea11dae4d184ed10f211323b4c11b023213ca3b2c8dd11b6079a1f3c3e707ba241a365c23f047a1fb43654761810e140c15c465b8cb6269a119c233058a164a3afcb3301c22cc2154c1c50b76090c4d081c5085e0aa2249c2f705d508ee11e830d057d08de2f98492844312bc110404f809e1d42110c221046e08ec49787d88ea300e401747378e6e2692076c0ed01d613ca07cc50501f213ca316c9a703ce18b43ac81a50f711ab627b86ac8b13161c2c489b68e9f158c51185688e9b266c0f384a7083d1d2e49784b1048618e23a4c99b0b0613dc282474787ba0eb20b9c17702e60dfa3a2c7b70f72124449081508e8713f41be435393321c6424683528c530c3449781be8ad3268435e86288ac7268435e85bf08cd0d464ce89250b860d4220dc92f09621f620cdc7b303361ec21e0c9990ac615a420d83c08e8326742f982468e471c8438c81d3024a26720bac50902ea15e211bc23704411c4601e802e80f7266c281836080db01ec03646d983be04c40e946d3861a0b92366c3430e46079a137c6590b9e09ba044ccf51a1a347c04446c98686079c3ac87b8805700ac3dc427f84fe071a123c99d0cb216f41358a1d0add051608f8247025704ac0a284548d6f19640f3411f827e047c22a469d93421afc27682468d2b341c1eacd1b1a61091e4d08577145e15e210fc34308d60f5210dc21f0436091a039c0730c2d1896021848d014d11660ef84591341186614c80430449153e65a8cc88a97368c46e8da483272ee40c98bba85b7349c16d8d288a8f1cec238c7ed0d9911964d482a313f60dfa1ffcd851b2d0fc65dc866b17750ece5f18bea86c7173c329817d0d710cb63f686c881a70c44069805f06490abe69383ff1a51058635a81610d5d0a7e2e786b902fa193214bc3c302861022117c1e503be267448f826a8383097c12d81c2837b07bc0e941bb8fba29043ef41b7894e1f720cec1df024a074a079c9a10d7a03ca0a7cbb90cc62eea08acc71070a31ca078cd4f060a3542045c1e303ba26d2003c9ab011626ac4d28007061a1b4a003c007018e26ac39e80c106861b1418f86a50aae268c1828697134d022e2be8431135102262f385ab0bd2351c2f582e30e2101e635d862480ef06f44d4400793562694003830d06ae1b442be84311351001e4d580070e7a15f421889a8800f26ac003857d086226a2015ca1d0f6d001e4d58007086226a2003c92f135626840d689a500ee02243528557134601dc4d589a10af61084003892f005606b44d282f7060a03c42a7835700f2053c35a86af0d7e1b040e085d103ce12ec3ab8115033a247c1e187b70fc61f7c03a84e509de2674439804301d622640e281df057602bc4cd800101660dec01381d281130c440df899b010711ac32f407988d60d0c0dd86b480ef26842bd8421000e24bc01589a500ee11ac0df86a50aae022c4d14077935615ec2108007125e00ac0d681b50366269404489ab134215ec2108007125e00ac0d681b50366269403b80070056269417b8305036e03444d340778aae0de418f8311061e16bc4cd84b10fba1f644d48343047e083c27684d509ee079435c845506c2174c2c882a306ee02ac04183e9052e01e403b408993461a9417b89a7063e0c44187837908ca266c2d784b10fba1f644d4834310a608fc10784f70d7211541b085d30b220a8c1bb80ab01060fa414683f10112) (ReplayFast.packedGroup 6 0x11441a2835491bf26ac2bd89f3080d1ad6290841d0ab512ae39884ab0d69235618a83568dcf1af43734229807a08a23ebc89708350ace188839c8563231c6758af50566132441482b082ab1f5c10787648297052c0aa840091a715243d844a18962048c31c448189421202467c475119712541454829905233022dcc9a91bde10f46f844eb918e2f6c2dc44c7980a131a19ac9a10fce1fb41a184e911920ca619a8a1b0651057e0c0815e86b3021c03e84f481ff1a44275855101fe0d62464c50906b215e2463cbcf0d022f4245ac9a505f60de204fc09f095e22d2462c3111335230e3fe8d9a8757247c1d548c18936126245fcaf509ce26740d0801d106907d60fa869e91772bd44cd8b1f0ebe0a1245ac41703750a9657a82a50c311a9e5f68bff0d4d1f9625888970fc922ce38e8ccc9163268c44384ef08991e464d282f70aad1e3e3c7879103891a164d389190a190a1e14382be8a331a0c34281c4854b0a9410d879d163d04464d4861d047a0442081c61d02050be6306851885df0bbc17c46ef933a00e437742a185aa21cc15048af8312112a401cce308ee335466b87f7196a1fd440188ad8516305461447538d2a20ba119c34704660aec03e81c68caf15dc0c481508b97134c3a942138f5e084c3bc8115044a10946a2428b8f5e0a2a24cc7af09310a9e3d782a685bf1ebc2e542698f5e09a2159c7af056509f63d7827c85631ebc16f42a18562071a14ec2bb05720c7c11f87e284530134017416d82da195a039c2a1053a08a4039444f8832113a016c2bf005a0ad2455c2f305d5177665a8ccf08ee175c67b85dd1a16178468f88391a6a17bc431837f0f8502f6290870b0e0502d605e80b509621ad2420c8a5108122a62668d128767306426384cf076520864528468903f0d0c25d848b0d8d050e0a18821103e068a3ebc7d70736071a3b6c4a90ed91b5e36b89a0914f12c439884488fef33543fb8cd68d4f305c5f084748a2335fc6c240038736000a072c10101ca144213fc6a70e66266a10eccd519ae087413f47138ade1c1e50e85108cbb1c1c38989b68c9f12a432e864e80071f5c001440d99aa103466b48a18b7a1af432c852a913f021418882b48e1f077c4ce89410e1d1ebe61b81eb186908c63d78231113a2eb2118c231178d22765dc8bbb13de2e8a322c5250c89226e2c8859703cd22464cc8521133503e628180f88637266418d81c291172674384877a8abf269c2af8a3f0a2d138e29385290389137627184dc8d8326dc360893b0af1220e18f835690ff2e44223899d17862f140c98ba3086921c60ef83b7876e074a42dc9a5062a07041d7475382ea079a35ac2430c9519e639685210a0918ae0ff81f30d6917266988d33099a344c26542f985f226d22e2c7530cf101ee4cd889700f5085e49c82168aa717242e28c0b181a300c4fa8bf6827f154c09f85508bdb2c7457a821a8bd718ac4d045e98bd217b217ac2f50bd90b0617a85ea85170a2c160427b84f62f1a3d7c231179117b63d785ec8f7b1ebc6c542d9842634b46a242d385a6045416c8cbe8e430b4c65d471d85a632e2109c2130f790b8e6a482e283d71c744d0872103d6266238ec99d0e3a26823a7c42f10b515ae05c856a8a5f148429746eb8d021baa392c88710e1107e063841e83cb077c0f284590a1d1c8e3a789a08dd31c2c39141bf861a06fa334c78f0dd116c630386688b0f14843928587072512fe34284e50b6110ce4d48433097d108e2108422894b1e4425243979b4636941c8839685af0b5c4d141338d0204cc37981ce888f16d4223487d83fe1cb40e9487b923e066a43bc75d12321ec2154c2a9134121c6277886a90db12243db486b8eba25044184867867226a2431cd4705c5217e258864a90b7071412185d10cfa210242cc9a101a2250431548578e5618e2428c1ff03f224bc12184af0c7121062dd8518894b12ac252451f8956147a1bec4e306f91db632e86508a1724fc285444b9342112c284470f93421c742e1844b0ed917fe4ce89a70e1e1dec2ff842e907b1c3c4d3483b8eba19e221cc42f087120e62f485ea906b0a143df83e103262e8a419cd31105f1ef46a18212905b1d941fc482b91a6369235bc65d0d6d03960bf81e6803b007400d8b33166203bc07289990f3a266a2b5c42f0eaa15aa414ccd51406335a2d1c5a305c1209e25887dc904b26740ac89cd02ad208e35a881b94661aca408c12d025e070a296c52d13311c3e2e1891b0801112e51d844a8ca72fdc2678bff182918664cc8b090c310e3624b837f8f5e1c3a030c37700c20dfa192c6590b9e194a06fc0dd01be0e3419244c79836131c5fb8bfe86cf0d9c1b482b486770cec311480f805e070a1cbc3971369200e60586d718192006040806a8fff34d46d58d471b360b8c3fec7af1b111f6e4d483dd06ed1f5e1cc89a88fab1c24284429b93460a844e8829a84831c2c277855080eb01d412040038eca000c0e347d380060b540e347d1820a18b2088c11106ed1f3e0a0876489872464316435f8be214420c4c4c3134d03d607a818906bd068e3dc810503451f363ae89190f721a5c0d1c1a303cd00c6053803101511f264d581ad064106865dc8bbb034206a40e3441d8b061072023c151008e054a151c5d305451f1625883928f33037406f89b48ef726742e1891b0a1d)) (q (ReplayFast.packedGroup 6 0x10c42be40b58e6602d2418c9a108620dcc4d389650b260afc15c80870eab266c3998382855313bc3a189410e660aa44b68755106210224b7c31101860ad24b6c593057e1d8418f836092d710c4498823b134225ac218895d0af925ae1a089a7123225944cc8789121225742d84965906a28143924963810e0a724a1c3e112862eea495cb33166224ac0774883860e26d2388c4310afa06cc0da87a10e222442141cd130cc60a0c69a8cdf10c624043fe8d071106242a4b0c1c10da5257e11f87ae831f07e40ec406781b6063c03344bf89fa12fa1e8c7a107a120c6502883092bb0c34368839c8d831b044d0495b83d615e24a1cb91128626724acca05057d255e4a98941134d2556002889a92a705640c4840092a32c1c4cc8b91133a266c58e879d0449080604282010195253e1888556929b1ef46cd42eb861a093417549358a42231425b48f391e62692288cb07172224d41f080050a211fde6d587c28ce7335466b87f70ce5252e2f682a50dda2c1a4a2ccc912651dfe1a0877e8ba310bc48640b58ba202d2044ccc1098a02223a8c227057d03162f682a504362c1c58f80c50ea106660d28198809f097c027494387c208942ca8bb88eff1dfc4d34623810e0e0a096c12d0c46204249fcd351a0e218c68d82f510660a623a4cc2d054d0f4e3a4841d07a51b6e21886db038524ee5e188fa920f241c5258902926f12dc186803c8c471e843114935960e26645c8899d07c208940a7847887db0fb45dd493399be2402495c2111135249e21a83e08da71b4c4d2491d808601043d841c7910e071a486c9091472243248bcd351072218c3f947ff9a260a0c3318ce30bc223dc41c8d0b0bde347c3ff491587c22fb2489c3e108e90a866938d2905b60a82479c311096d0b3e27b82ce91df32dc66442a190f20a82472c475118122fe66f89011a0d055e03f808d02ad13d65dc8bbb0342083c27a4089999202223ffc7ff0f85220e6c28d1b10651fd6614828a8b73266438585b88fe717bc3fe86ff8dfe1f0a0e3c343038d1e5624487b28d8b0d04345c45d134d1776395826e85cf0b9c4d241559b4605546d245c99a12346c2e485dd1a610a0627181c5095a0a0223fc5790aee07ac3f944458eba246423f4345888a0d12175c2fb05d5195e17d89191282135c26884e50f1e050a321c1c50a0b13fc25f44dd8eba24644a0840088ff16fc46643d9893e13221e8c2fb0c290e7e33e867f03890d6e43082d684fb26844a0847e8443302c3618c0c804300844d084ef133a0d6c02c89a68093073c02481d0821b266c44b85030a09042e18f8629032a106a07ec2fb0c8503563ae844c81471a2c26e40599342250402bc5c30895008601089a4808b2e8c3fa403d863e266c12184b10e660e0c22184f7082e1d2a014c4ef12820352010c9a9134e09f44d589a110822504277802900420e8c1d284311222103c0f48789007a046c47283570e9e266c18f8044807b00f4159899a808b061420d403d8f2a117c1bc875505261022017c0fd0d8900a61d2830d06ad00864d488f3014623bc4d389ab13422504277827d07460e7c1d283a707a20f6444181eb06b607440e981b3044210c4488840f0f12008401e871102a2011c0a984b50312042c014804b021a016402b83110c2a02540224021910e2464068802f08d6008432b48839342269c277827d1282134c1d289310f1217ac0df83568f2b22341bc42219082220c45f81e90f2a08841bd48418c0617444204911935610c4311890f86f615f245fc31d09ba105c45f48f387460e7c1d283a70e8e26a2477c3a5061a0e7226ec50109b9028e13e89a7073e0e941d388ef134213bc4a0870b0a1206242e181c906f2054405188f291df26ac1d1857d086226a2463c31f06221d223fac7c10fe922fe45f874e84fb26a434083a304f922fe21785ad8eaa16b241ac4ef11dd00be388802f0922221c3ae87b085ab349c16a8d288feb0f843b882248fa7221c3a6c34301a11d263a4874c8cc7349c69482db0fa60aba255c5d3095506660cc87ae89eb198c33581e6859f039c071841d09ea287c3a4427d935610c42be41c78d8e122425d40bf84fa1322022c045004202fc02382bd00be0b3c0e347f38312055a3d7c7df143e1f8a0edc9410e45075e0ed81ed03ad1d0e33f87428ef3292422646738fea079a30cc1db03da074a0dec1db037904562d181150bbb0b2c67e44d98d7e1af403c87f303cd0e2626c838885670acc4d245b989de19cc47981508a23231c45f442595ea1862170cceb0b72177214cc5b90f7a0a642884225918e2bd441a421399d6231c57a8212822b33ac57a88c70f5e0b8408a82250ef2109469f490b8b720a62044cceb0b720222078caf5118e03c23c2c8c715ea1e123e1c5b90f85132667584c88bbf33ac2ef43a199d60e82111caf504450fbe6758af5118e1ebc1f7427d95ea231c13e448f95ea231c24747c195ea1f023dfcaf5118e1efa142caf50509086e57a821a87c3231c1f042d1918e2bd416845c1918e1702005c8c700162f745fa45a199d6231c57a87af0b410dae2dc836a871316e41c4490199d633d247fc8c717b523ee4638bd891ef33ac67b48f3910e12442a848ef910e1a1a475c99b0e5a1074473c3d30a0923964d2831106ad238e44b84a70e7523861a181ba88a3225c25687d8868b) (q (ReplayFast.packedGroup 6 0xaa6373857683e326a401189311332221c3ae891913422504277872510c207c43c4877f05521a042f5856903761eec07b832a855310c42be41f1926211f448c85b70c121e243bf843903e2173434081b30552216c4cd45cd880e0a4c36745b78f12241a17cc8a50d1216dc2e682f8817b19ec05e45ed886215f203dc99b09621ccc03d45df999212ac4998d1f127d17564d08be1099e23922d2cd7f0b49174665685228b93089c15d44d7815e02a42d4807509ad16b66908d348b0f06ec07b86c68ad708fc1fc4523893a131449940a38a46028a1f6c3ed1771154640881d28a6b368c0018da48a572694186839c860716fc295407393460c0c03941118162026c42840118022003408842df92ba2692167c2cf1335040e0d9801102050b4e16f82d284d309a4169451985be17521b5c2690ba90aae1b582aa89d723dc2ef44db91ee3432255c8f71a1509ee13d88fe846308c447f42a7985e0a9a252cbc511f510f621e89a887a70f4c4cd40ff8d1a03fa14ec29d1349126e4b089a489331a0431041b18362269213ac2751349084e10989a4892b253c4d24491900a16b204fc09b013d120633c899a84cb1e34132447f8cfa210223ec83513450ca61948998887f1e2c21f44658b0e266a21dc5c90d29109617b84d687e71fec3fc807881df2ccc598895501dd06c617b86ce824f095409341af835e06c43d042298a021ac2093c12704510fae39583d58cf61c0a1e8c94f13490df660a88ca866b12d406542418482266216ac9a712321d7420042cd9a3e245a154c4ff06f90a7636882e4851717bc37f427987c21182105c6110fed008e01189aa810b0f5417140238046268433d808483330aa44834085810a269a0bac87f11f5050e6708900810b24644d4802302ea269413c8431134224c404289a9004605d44d2875d123226844a082790862267449884bf055215f43c4890d120e2294451842f12ce25a42718481041613b40cc856303be1cf40a184d10502010c106420b926224644d084bf05521e2448688a51146241c4b48967085e10c413c857d128215a419a82cd045a1e9c35d895d05aa222418c84ad069502164cd83110f1224342bd857d051602140d781b1057a1b6c14781e9085e1394105428b9afe24c448c89a113360c443c4890d114a364c5c88235046213ac47f8be117de154c58f821b10fe23ec5f584c705be1d7c6ee875d1282344c4ce8db317ee194c267829d185e2c24153822505a611d424a828b0e420f4427684e50552241c4b38969049634f43c88557096e1a5c67e8657195a1e5c2df856305c2141c38288d108750f464d0899b12320c443c4875d12820f0419a822d0d760f4448c896712d2092c25b82d487a324c43c489070c0d0f064d085bf0a0e06042bb4199923224c438286930a0e1d941e0819903ce229c46b83f906aa257a1e0c93107ca12ac232434b86861f7219ac9a1066a24c425f82a90f121b94483433593360c4412582e90d0d0b6613b86d285ab1d7443587b903461fac26d42cd84260a0425687ab0f4a1f7c3ee886b0d0e08fc18f895885532464306860f0f1e174214ec75d123226844a0843109de1c2c44389650e46134c11d878906860a7448687bb010e121429a86b1085d09e64988341134e24643c4890c82eb26a401189a5134e266444389a10e1613bc498894112ca24644d5843104761e2448688a511461eb42a884850a3210bc0ba833512c61ac2109c24d0da5008e01189aa82af133c60a4149847e09e2019c9a5133a0bec02082e704da1e840198150807b13f401e40b38bda0a943b98b06804726a44d0899d00461f240d681f5086224c41a08373134e246434f81ff016626643c485b1121102ce4b282bf0c460ae2016c0870705008e4d489a1133a1e24011899903be00b4092858f033a1a040da81ff02c6001c025c99d068218744d3803912321d744a08952805b26744d489a512d62684011899903be1e24218804b005a08e42be8681036a20440e981ff000d00b64d089a9134a25ac011804b18422f84212887f11f62fac3298c2905162fdc059868113321e242188db3005a0c444cd8733000d00b62078ddd036a06cc5d18cc1172208d411884eb11fe2fbc2a98c2104d2133c6018c19185a0a9c16984c50bb61c846668ce311ee177c58489991a26267401682bf051e33f46858d1f0bce05244cd8b1f0ebe0f440788cad08ea32d424d8cc90932337c24f8901099216ac26585c905c60bd414c82d902ae084a105c4d70aad055e16a81a082931a043998006816710c42be404b933a26640ef843112620d041b9833d067e269c48c875d12821174200860b0b62062423e81d3036a055c01c86ef0132255c1f4804b07d60fcc166820b040e0c441e882b5078e02cc17e80a88047008c4d489a51062266c18889a10862103c4d388350526155a011c9a9134a25ac41889a109de10c4498874312da1a040d981b50552129411f8239038607a44d089310f121ebc23587e70fda2674092888709de10c420784210b9615dc0f586e9031221f40bb81630e2211fc0ac892100721244011834b0b3607141a683c1029112964ce8931134226a421889a5106225b4154812507c60f5c1fc8619081e02444d38965106a0afc20c8882855313bc3a188870f1202d425884a5038a0aa411f856b134d0aa615489a692db) (ReplayFast.packedGroup 6 0x1084304860302661d742d882d5063a1e3c0ff868513322c1c4d08be11a2605ec44382a5099e2fbc34b84350b8e300c15784a506d630645f587490ca61c743fa82e1005a33f221cc12d13561a042f643a58d02283c2f6414b8d02102c2be89a708420d043ae89190296116a19dc6c50af909de507857c80431e040108998825b04b44cc8277135624c419d8341141e269c22e873d0b610cee39e840484ef04b44cc82e3135624c416c878904ee1e2416c899d074a1b642cf89a706760b9415981ff134211fc1bd831f133607a4258841b0ed20f3213bc9a107d232b461089a1172208d45d18bad16120a9421a84a517c22fac32987f5196a37746d9899905b233045fb823117e2300c1d9800b0aa61d24169871d098a1764689827687d3210c42688491096151c3f143cd830a071213bccc91266333467184db1a3e16ac27585e71a7a218c17a89a518420a64417843b0992127c2ea83e10cae053c1f88311055e1a9421c41a9835209dc29541a9926223cc4cd80b509621ccc25b831f0ed206a4344428f933612c439984310afa26840da81b30f4224442cd81e90ed21d3c0d4c417030a1f62096c2e31262269401089a70dde26ac2188d7f134e0b8c49880211b662694096834106e6117430589a103b613bc4a0878912321d7444381a911e612dc4cd8755037e13dc2f541a981a21a5c42c87b10fce172c29981eb03a607fc16788c70b261ac42ab412d8f1210c4689875d1bba30844ce85ed081e26840da81b3084213bc69e812d134213bc20784210f1224643ae888710260f3414787a101a21a5c42c87b10fce11ac2e5853d0aaa021c27b88c5057504b667e88b1035210c420784210bda06d4479812d0e2212d425b899b0e660c7c34a41a987d21a8426289a1099e2fdc5c8823504622f845f78c031832002c2e3874905a6176c39184ef0f1224643ae888717462eb44ce8cad01a21a5c3d8871d0fce0abc2e58549160e0a9421a84a503511bbe4028807048624643ae88870f1201ec09e8485095e0db43dd84b7063e0c541a68847108a26842a3c46b1036151a35dc30d0bda1b441ab46b185121daa353c1ff0d3d1a8611d8cc08d2b06fc22985ea87d31c8c3ae89a109de221c3b5887307d2079a349c7f50d1b2fac3294689934a23cc49b46878f12071a341c7670fad0b8e4d582e3134d116e3c7845a8a8f02ec2a345d597ee175233cccc9117d00b614782bf0b2600b415c420b8b2215520d4cccd19c612ac68f83a11b26178441c81f1196a1fd43538d3507c2218c5dc8bbb07e21ff40d48d9b02aa082a334c4f70d71195e4cd8b1d1285191616f85ec8c430dec0c743a384c20e8a141c83905050b362f082cc89a31cac33d80ba809f013c17183dd135110962df850687470dec25142e3809e0e8c171435b92820d6a1efc4af0c890b8e4d484d1009e26744d089410c420e9417143c3933610941e842e387be0f6c4d282e30e560b9418f8311133612c41e487370785188636c813103fe128c3408789000d151e355824086b713b41ad43c388a6047c16b42e38e5626943c682e5063e0c444cd84b1052e13f429384f2852f12c43c382e283470a5c0d183c289a3013c010899887d317ac43643cd8af60a4c17343c98c0e215a171c7830c02110a158cd3105c50aae3908ccc8177173c35e80ba848b0d541b7424186861cec25481ba845328a435c42098cf61b9c2bf420789de1c2c225419988c2055a0b1c67b0dce1a82088c289057503b6155824481771ae4514869a813f194c3fa40999666226c598404f8332013c48c893100461b9437c8701134225041148789121a229421784d50ac602641a1809e8133014c4d281b10cae1b3a046c99b0a06225c076828080a7266444384850481013e0118931135226744d2854703be19a434081b51342014c4ce8111184226842678b91046a08c45f08bef035a2fdc6018c190e9226743768ba3175a2c241528435094a2fac32987f50e42002c2e382d30e7a32b465a8ccf0bae11dc2758789128206d434081df099a023430581d303fe1bac003861d009e00e423884d7065602ec2688556811b2c2423f8ba30ebe133c61089191b6624241a08ddd000e1ccc58f80f108ea230429184db0bc60ac417b83d080a7266c3c48053024a06740b1887d0096001a029c6210e7a266c4d081b5035a1a043998941133a077c48c8931000e0d0419e861d10220b5401c81d30096062426b809900a602340a8820704120f241e683c707d20bf43674669933a151c48c89311352128c305878912120d042f646218d02221c39e8678856334f43af8cfd1a0e348469a886305ea0a644178d310a3a0ac41e8814f0cad151e4ce8023135224c44d2899900f6044644381110d0206d40d989a1128211f4392872306561e2433e869682231a7c4d0894108fa1c9443087890d06268418f83150222151c33486210e451a0e2ab8293080e102a33ec7a104e9101e50884068cf326844a087250e4621843e6402993421a0c38580288923228c248418f83be04940c74623843610d2310c67f0e9d184666685df99c612aa2e6c1250f3510e667e81f1999a338c27585e10bbd0666011893103e2269421c87890332268428284e5133610941e845b780820bec0534439933a24c40f884390f121dfc3c481df03a607fc2518681000d10e63058789120d))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4c12e89a485b301e43fd8256858f22341bc42298e5a0f52102c3a10bc100261028008830306041148698853313b40b1427d8cba15ba139c887107508262de820884db13bc13e40e581ca145a133c4f1145a1152132c887091a0db2103c13b075907c618e8642833320ac6d1418d935210c43b74121888e24ec27340ff8e5a0b1a008c9a908620042049cbe117d606644d04089840e268203fcc15054d013e44388d2804718041ef40218f12008401183e51351008e49880890046013c49889a10cf60fa2029c71d0c21013e4d5804f134d008e16c878903e224c404489ab0242008c490890d068226a4218857b012615f434089a100fe00844d289a700a609b4139837880a70f1c1e783cb04ce0c2c14c831100a610840c681170ad203fc4d284211342125417f80d108d60dca07fc99901fe039c3434053885e07a4029879105ca108c132809100ed0a66498890d068226840c689a50af610842be868113360b841a0857b0afa1a0414c811708420d043d38859102e108c048836485c30b0c2178053095a24c414c82e109aa158c18f834a86e70a642bc4365822e24c44cd83f9047e1ebc3f687e70532172a14bcccd052d0c2606385bf02c50bc648c8789121907c649880890242269c0f88999134213bc38589410896062433d84d5134a26ac010899d1232221c42c8789121a26a449a83410bda04940e485b885df1bf43808902852f344c14b405393321494029408d85862294217899b0e5a02320f8c789126202244d5812103e2267401089a7135210c43ae8919121a0d042be857b0d02108439e82ef03be246414c899d0ac613541a1812501a2054440a88ae85df010c48e86c7102a1fb43f385cb05331b9436f83e68507010417d80a884ef32dc33c41f19356013c4d3417985e20c1c2ab412180420f744d440ff934219ec4cc80290e1613bc44387ad0af203fc22540b393322c2445d4089934200844d483dd07ca02244ce81251a7a0a0c0908789135608744d3845d114a02cc403831d04ee26643b984a3033a266c34081ff0a06114425688450376058410f40b3934225046ee83e517ee2f844ce8193172202cc223893b17d62ffc61084cf046a08c45f78c0318321d2432987f50e4233046668cad1006131465a8cc91266136c00585c705a6175c27583dd1b66344c2f68d1f03e21a042f385ab01a2218c23582f5053220bc21d81a90baa05e40ce899912a213bc4ad83fc8243267401081251356084c090899911e601ea090c99d004202244d48bf717c2064c5c880b3088e24ec5f58c211342194c3fa84cf046a08c45f78c0318321d24390800b0b8e0b4c1f28cc1199a175c4d581250426269c4cc83dd11e6254430c8d7f0baa32dc23b8cc909d6087409042839356013c4d34177949222c2099c2630745044667184ea811300844d489ab06e6269c6bf811106e602244028807048502264ce89ab0042049410989991afe269c61081931722252c223893b17ee08d41188bf118060ecc3a489a117c22fac32987f50e42002c2a982d313520f946608ccd0bae0f746d98d3d11e625442ea8cb708ee33242758ddd0c3204841b28d931b460222088cddd022220144038242822330844ce81931722252c223893b17ee08d41188bf118060ecc3a489a117c22fac32987f50e42002c2a982d307ca330466685d717fe32b440184eb196a1d744a083dd1b66269469e8d1308620c242ea81790c7a18ec0ce899912a213bc443813306222164088855682cf08fc3ec4121934a37742188d13134213bc4a083dd1b660f8c1eb89e51a7a04942f687110af61a040d981b502ee059c39187a10dd209d4173822d089633f417786c3031212ac04881211a3e179c14143739356013c4d343718a3626da0f8c817101a33f469481f0822b0fbc08a4309995a148c0d484db0876347c41785e70b56361441c88630ffa242a171c9a1091e133c460408988ee333c2eb84eb1a260222099c1f902650a5e65684c5196a338c2758088851f1d743dd4021804226a2109c73d094506a666084c507b1044635f84ed0d72021c09b8111089904b63f884d880430084109812c8043269c49882971336008417189ab025a06a405a828f13490a5e479812c81fb094c07e42778eba221c48c89090f621214217412d804204b44d589a707b6181c498891904ee0d043c4890884ef1aec4d241a99262283c303821c825b0b8c4d58021126209dc010812d0cf62682096c931135604b40108607043a06a44cc89a508620c44207842105c2269a13bc99b096210c418489310862266c258872b141e09dc3408371133612c439586df134a10c42f6840f036a06cc21085af09aa166c3b4829707910dc622189a5133617b40da81b30b5e24442cd81e90ed20f341a643098c0e0874453833b081e1a0421089a5134e1e24303890712321b9426a88570d0e0c7c4cc82e18f12241c372824b0ac613543a6421d86821a2a0d4c021134219ec4d084ef00421c2c44389ab0862103c21084d510b2269a0a5c9a505e20c242ab412d935610c413b81b5036604764d285af056500b610e820f0819008617189ab005a04b43408931086200840d489990b620cea016c2e3025a26ac6ee811d0d0230844988b91046a2e8c5d68bf70462002c6568d3d1b260e946d9843906820dcc1b883650816052c6d189a71afe) (ReplayFast.packedGroup 6 0x1cac04386610d0210c416f82b30f1a103c21083e704820fcc42786410d5d035e4d0870b134a10c415988f30f1a155c17f840f08420f9c06b834301a2269a06bc9a3050e269c36586a8809b1cac4d286070d0206cc0da81cb13421c2c25b855706ae1e242d783df066a1c2c026815b01ae14842c5809d0652138409e89a6866b1b6c26c89a10dd606d40d981c10b720fcc28183348b731e3423886610482048435489a68b6f0c444d242418f12090226cc3e7079a1aaa18ac9a107ce0f34356429d934a0c5414e43a9862226921c3c34305371e54364418f92321484340872d0b02161429f853b0a82150c0cd818f0459003e1d483af02ea0a945838b090b72003c3c4829b134e16dc3528386875326a419c89a706821e241d4436d86da1fb424484d88b730dec19e89a8875f30841d787f48b6f26844d386810e7a1a942db89a309d21afc48c804f045916de4d089a70682269439e86a50aae0bfc4d18919128205ea2d2c9a50b5e0b922b8cbad12750ea648c892f12190a9e1d782a682b30d041bc83a9125e2432049c9a117c2024c0d681588537267461087f5075e05d410d82a5163e2c7458380c90575089e4d18227053515be0d685cc87cb123443d401193520f94008456b980630622a8c9ab0862103a2a3c8d111ae26da29ec5cf11410aa64d0875911720aa2292ccc1098a2512291c92f10bd145e01089a287170e2c4d54515935610c42be4321864226aa264c70b0991143e396850302c114364ce848d0a2514163ac81e68793170c3174395879234a21c7c9250a0d037e06f838f072a1e62261c4c3134d136651f87b282a715ac3f0407380e6054a0d5c7d903561f82208c5910b2e1b3207fc99b112e03fa1edc9a907b60ce4208438b88620e2a212c99b0962114a1a8c99d091a0d421d7c1ad13422f84346437383fe1cac0e94251886226a20ecc43d0af9063e37389a082bb26a41d7846d134905665fb84cf119d05464d0822d068a24f449187a881eb1aac39d4069925224b403c4061935626944d480f509b2268c4d386f70dc6063c26c89a3134e1d7448c89a1128201842dd88a50801018637b84d913461b8c4d389a11282135409889a90a42266428a89190eba0dcc0ef833901ea0f7427180010f120d0c0d187b50aae0de4021826309ae08341bd80690a1201640ec8189084a07b40fd815102b2104c0ae8060831f266c4d089410ac613544d189a1067211f43ae8999031e06cc0da82510a19046e129820680c3109c03040f58a1e266c2948505133213644d189ab13520ce44d386f70dc626844a0856309aa10e44d38941134a046c0d981b50e7a16bc1bc89190eba10bc17f84010b7603d43e84515934a094c45a450f8a0a266426c89a3135626a419c89a70dee1b8c0c789a1036606d44a082510ac613543ae850d934a16bc48c83790f120d0c17f87b88a0b26ac4d4852113362694206c40d056513ce210857a800b001430b446d881a26aa128c3bb04a211b226cc9a9134a13644cc852113360acc20689aa89e328fc3db44d9935626944d4840d0e6d0ebe4d283af05ce0c4417b88908993268427487a684bb269412e852a881b0ce4130826306f610e20dbc7ed036d079620689a4815b269c2e1891b033d02ae4cc80ab015a010c0f243d79a0e34842f388390bde0f5c3e144918bf618da247c7930921101e4d584070815044e2e981130d5d11de4ce85f70a1d0fa61f487b888db04a43a34045854a011222dc785044a267222cc0e701c61d7c04c899a88a307ac38581d087470c44455427b84f62ee4118823517222e3c4f68bba82f704140bd41a385f6068a046c8a3011900ae015874485870b0c1d141578f7e055a066c0c70199008e04d8022861303a418443c18782269a222c94108890d2e1a589a8830305a40c042838506266207fc0ff133505e60bc89a4843b0ce410e43df8c0a0f7a21dc5b7133110e62f689aa86b70d6c4d140bd8e5a02f2036c1b500d9032e0ff80ca84cf099c4cd405184be0142051c80701450c66403850482070034081412185fe0c6200fc12102e900664418750802f006400b81a08037007c00d81a0884b26640c485c308b2267401885148257048c09586e10dea15e2211c5f308c5017602d805d06ed0f3621e846c808b01141e6440d8b5e1cda1fdcd9b0bf10f9e1f389a087e724bc47043ef86861e243ca86a887d3286c3da43e789d2134a1f1c4af125e0d32070c4f301c216021ebcdab1b361ff443182cb1a690f5621088de879f23544d243cd974626745c784e7124d0f2e6948d270e2a1c6c1e4c86510d226da16cc43d0af9055e0ab87f4849301d43ba850880e7187c0394081810209220afc14102be079a12bc2d90ff2095a1e3c9a10af20fcc2e542bb8d3e06d415d43b383be0fea1a3cbeb180a0eca15dc1df0aa101f600d801700fa0d1c15d405793421c6402b43a5863e155a1d1c41705010b460c481eb0086186c0a84157854a16d45d6893b17da0b440ab89a086eb26742f8824686e7269c4d0815f0849068e44482f7034505ee200850d02f612ea14bccc10e420a5a1b6c7ed10d9033606684890d6906a665681a884fb26741ba85f104fa1974383427d933a17c41ba827c85ab0d0416a42ff85fe1dda1b2c9a109ca01621a5c3390fb506860d0899d09cd032e043857101950c2e2d28da885c3)) (q (ReplayFast.packedGroup 6 0x26e3278a330ed9025e4ce80b1013624942438476812707ac38481d480bf03a436b401f910e0f92000c00117221c644d0400183d608d400f821b054a2c74583854d0a8214dc2a489a51356025c4ce89a10e161c5c38f894b17462eb449d8001133a017c0d981b5016d017e10d8b1d0e160a9458381eb03aa1e7c06180b700d602843674001862202744ce821b163a024c18884b117762ee433683f1029e0a9458381b3036a017c10d8b1d062212c4399894b054a2c1c000892f0f1202d428f81c509fa160444988990d4a1cf406b405f83860aec06180c50f1a1e8449781911352083c218805e813b11440ea879f025e030c04e8495014201aa02fc05f034102de10d8b1d03820f3a052c2c3082e1a0a04ec0930db626a204bc7191341024e25887330099019609883b680c72e8c273857080bb0d1c3a4405582fe05a43284047934a0bfc3674045808a11d2019c9ab067a1012015c3951a4d00560f083c5089d004e2eb85d910523332007c7c5133500364d08015163a086c0ba8093075e25440078b91133a00ac5848657086a2e8c019800d00a22692006c033001a0dec009804703822692023c6d300671e2400a8b1d043605d4049892f12a22e444ce800f075e00ac584822508b22ccc4cd8731006615742b086610686209a019c015163a086c0ba83af039207340da81ad134a1e24049892f13362e444ce800f12a200ac584822516662cc42cb84590e621a0413f8033008e2694258845916620ba418f81bf01c20d343f38343047e24ac34d843d00a9011e4d1805d063e159409085570cc2025c0778047097501763c4892f096211645988731069a209c05b823f0fce0d0c495869b087a0ae4031806500420e02023c921008d00ae4cd87310d021484385852f03be26940d681cd12ce25a425882cf125e1e2439e805d0e1613bc44380cd005610c44d4405d93460ba418f81bf083e0e4c23287e706860d5429d88c903721a6a02ac2c50ec1009e5f08346802b00544d44023854a10d200ac023002a2c241528175039a0eba011c0150046009c159402386f600544ce8023053a01743c4805480bb00540ba81cd075d015610d8b1f0002182c399892f09620494221864b08be174c044859b08620172011c0150566009c02a8b1f043605d40498b91002a05c45d1843507c22684288875f01e20ebc498803700460dea02ac015133a027400a829d00a90276097837a80ab00044ce860b126206b40e68125075e02d40ba82a516122c1c22f878901120c7c2cd86a500aa145a044c4b10e66191c31c4015802a2682026c503112e160200ac015054a2c1c584821b163e24bc5c88235133a269402681eb0e161c7c38b854d0a8215241fe887d03a60ebc5d180c9036606d42588bad011224ec2b988931132166c5dc8bbb029e0fc43c8878d0da21e8433680d6809b005410d8b1f0e6600541528b07134a2c2410d8b1f125e003c5c88235133a1a0404e8015134a01343c4899d12960a945838b0904362c7c0078681039210c41d483d10f220bfc4d184ef019a00aa04ecba309622eb404e8681063e15cc44b85670ada166c3c8878d134610c41e884ef096e0484052855b0912049c4d184ef0f1a1a04015412790e2074c33086d1062a25bc1a1895e813b022429086470622049c25885030b0214ec04e87e70ec61e243f2409d8b0a1a0420e86e70139049e218878905be0d343ee823f0686227c15a8087053d035e4d1837103210276214857481130ebc49d81df03a6030c06488710d020a743c4814f0962209c3ec83430fce11ac10f84f70b0613a42aa84f5064e20dc15b402b8af6035c21087e70eae02240c4802a809b26741528b0705f6049c1bd824f0c29009638584ef12820c2200acb9102ea024c0268ba3086a005458f8511028e0acc01283af163e024c3af80f1039602720a3c17506f60ebc0498b91009a2e8c21a83e11342005458f85110ebe03c4006892f0045035e2bd84210b9502761e8809d019d008e1f8814f0e7a0acc4d28001002616bc4d383110f12008c4d286070e1604f412584e10f4e1aa200ac175075e024c5c8804d174610d41f0899d07e2005c4d0872b17722eec3368667029e006c497800f0d02269400a860705661e3410b878d0c0e1cac5dc8bbb0cda199c1f8814f0036005c34081e904be09542588523134e241c09e896712d2149c27e80d7104e106c42b85810fce11ac1aa823f028e13d4193816d0545085e1bd800100b6096c12780b50a46138c4d3890712ce25a410b857301ad085e258872b17722eec333882710ae1f9c235835509ee13d419385810546051c0b6c0650732164c4a3821681af0c7c44b8567112626dc218812104661aa428d89a2802b269406b82b2801b003400a837a809b269414d804d04be096c1bd404d82ea024c5c8899d03260f840268999161222ec258800f125e0ebc0d6829b0c0e1e34395868105ca06cc0da86e50e0226843d0816d0dca1cac340831f0ae604843c88661134610c42bd842109aa0d0c06889a682db209c0db87e708d6197c1e685cb08ce0ef41a185cf02d90b960ba83af053624bc303878d036606d42d78907134d0a6e4d2831105c909061e6856282b71af4235829a81af0984131837a809b16dc0ba83af035a24bc007804d0b6e05d41d781ad125e003c340872b010e198406b89a10e16) (q (ReplayFast.packedGroup 6 0x33045f0844b17d606245ff807f05a6176c1d0803100da12c44978789110e035406b818b065100c65c889ab11e62c7410d8beb17fe34f44d48431125e00c4006837d0afa0a6c58382fb12321e240ac40319356267409289a9086233046ee8db3055600c441281c90675062e0cb87de82e300144d289350e160dc2036c8b500da1e82018c18b1b2614d43ff8d7e800b26ac4d28bf7099e2e4411a829f0b8e26744d484311b2619ec6608ddd1b66344c4cc8b0904da0a8c0d083eb12d2259c69e800505960bdc24a89a71afe2f844cd831717d61cb45ff807f05a61b940ef87010e6e00d43528171063e32b420081230726131415488b319fe169c08885df0a6a0b32002c9a7134626ac1f5896712d226644d2899d135210c433d831712821bc437281df0e0200d42168999133a077c092894105f60104479818d116a12dc14187a1006208344cd831f00e215a40028392885b0f0c2004411933626642ab80a7063e010c20883928803266c48c89990f12250426a85630686034436383050242220402180a907261f74106859912521b021f5c9a70f12181c483892e800b062444d800510490f0e26a856302861d32153ccc105560a9a1b8c60707d502fe26280be80e7268c4ce804100e5017e606805f18150d7e06080c70ce50b5e4d1832b05ad0c5e12b89aa854f13142ef42a1995a174424e82e484af019c4ce87090b86246c1af41f18932149c18b41cb8546009c153419183021112075c96712d2095a033c4b11332269403389a305ee0f444cd40679282019c48c875d01d607c42dd88a5080103ae0c880670c7e26644cd89a50f12050c159814710ee034407587c7019a04f440383c2832310b439e899882ab2694236873680cf12c44d28d131a7a364c2168b0904be0a7c4cc84b513362c7c0c881cb07a21e241b88bf7028e0acc17f82fb0546133c2b589a319fa21dc0688697195a154c15380430fde1f2c26285190552019c66083a10542055445985e10bbe347c69a886305ea03346ee8db30516116a07ac50f01e90046008849a88b735fc3fe444f8d7e19a2223c8631bba1fca1fdc7bd07f502ee5848999050a02ec07740f981f2266a00dc01b01dd10d61ee8339086910b621689a888872f84349443b868215f20b1c4e505ae21740b142d789ca201c16b40ad933a1c242e18141015907c624781f08787268c27284bf0785057e2af819f02bd10d609480a0885b10e41a0838b12321e24486864886d31a8c023823b076a1dac26140e5835a269c48c89a90c921e24190838b0682243200ccda307220da400c40ad934e26742fe891b0b8602b407241038e460e1a01ac035020510ae00682968733003465a41cb8396266a13cc279073102de05b8d0688530934295435f933a18d41af441f918206a4684440f92660b92093c88d05ee049a18bc919085e241207dc0fb07ed0026216831700110c0665a830083e312b40f840fb8ce200aa07bc0fb01ee144a1a4c48f03e105464ce85c30691035e385822d01ae0542180c2b5060110362de816c87af268c67f83d6881326ac21883390af51016386850a87fb0c6c1d4cba3163a2664583879d0f820ea21fac999160e1e7411143f1885a109c4da43e7899226821c7c38f134d0f86210855086eb0dd44ce43df8be217721bac70906e9049e09383f485e70bfc1798408879f32dc24e40f98e5a03e20c6c18d13310f2614d8913003a0fb21e2c421080d0ca64cc85790a1219dc19443a9922a2eec5dc899b163a16541d440a1877602821dec111075a0b121dbc26d00c62e4218dcba306350c062ef8301075b20a466443a9922a1dc413f426d84da24ec252889d00450e664d084cf11590cc62be89a70682118a0d7c9a7135206bc1cc834106610e663c68253035e16c4497891912110e56210840a86e324ec3be821a86a70bdc17f835282eb244c3be829a826f13b427b813702ea03521a8c57b134210842e187d4869b1c641a84345934a10344d5412d825a1b9a02bc9a109de250402b43358f06189a10dc21b1276129444e8622863706e45d684a500c62e44311417782ee268a18ac9a7133a222c41e8309890e10ba0bbc75d128205dc23e405d8b8201720e1c29f0546154c0d081c282b71afc0ad42238372088a180cce509550b9667284da858b339427542b799c6136a009c72100250ad63908cce85531c74009427b84f62fba152c27b17e1002e13d800a846308c45f742a384622fc214fc23100150a7622d84608537116c23a427f88b62fb2136c2a5088d097e15285b48437086c22341cd81c6073212ac8b7055104ae08f812a849f19144d5424b84da268206ac0d513450896473899a802b0c0400a42178f160f7a02fc0c700bd083e2e184dc840317c435b83c8839b1adc2de862e83970c44100405d8aa60172032c1df00c9070e3a4826880bb017413441c1925e11720dcc21b0b6906865fb84cf0ad506464cd8b1f0ebe088a0b8c25502e106360ef843a82eb050c4cd417185ee093c020831a82db1c4c4ce4169868613c41c34147934a0c44174414391120f4206ac94101a904fe245842a825f243c4d54059934213b402c41279332123409f401797722eec00b81550cd503c63f6858681af25a44b38344819b11b44d440c58e1613bc35a40b79266050c414849e8163249436640a184a60eb204ec8670319) (ReplayFast.packedGroup 6 0x170c38489410cf60cdc08d807d103e09641a1832b03ce22045208895037615640d380790afd01f6053807d133903c607e89a4814f268c0d889ab014e26a44d289a30672018421a878912320574002899b112e1cb433d80ff01f2043418b85830a7e1c2c08386cc80c30ce4002899b112e1cb4281867b134a267438485c30e6e1e34131825304c224940788521062e115404b837b00c103c64ce89250b861c24002899b0e5a19ec07f810d062e160c29f853b0a860dec286819b0f660f1408740a7828e268a037c5310a72056c116406785c2019c4cd81090f12019c078899b0e5a001428188970cf601bc3858521090213e429d853f0a8605a435e822c80df019c00289a5062e03fc37086fb1336225c4d480f105ee1cb433d89ab0672041c053806f079a04ac12c88f1036d042605e8521062e04244d282fb04a60de2084c7891346266c396867b000a2464084818111f21112084c99b112e140c39689a304ce03144a0812b04b1031608480c481ef266c28188970d5a087c12c80c58e7e1b1a05ec9a31282266c39680050a06225c07f80f9044a0c5c29d853f0a860094062832b017901be4cd80ff0a4e225c28182670e5a19ec356821f04b21f8439f85970ece0a04296820300de0792078c9a504a61cda033c067135503362df81810a0d019e3c089a5000a03dc48c878911e223e409189410eba0334078873702ee1a8c033832b03760d0c27686d501a9048e0a389a281ef19ec002815111fa23c44b48967062e06ec3f587e908d626742e1870908ce24e413e40a78e5a26742e187090cf60014083804d014e1ab2026c99d124a170c3848005009a03dc12b848d0d99013639682590202025c37d804c8237039c14c41078482143a081cddd1356364c4d483d70a2a0e6429240a7879a050204bc99d0916041a030c1d90d5a143c12c4005800a01844d48339135501864d2800502461e04091867b134e040c2e18709000a04ec49289a907c211b421c84090bfa1d1c0a085090ac607243c483430236025c4d3831700ea040c0028061029a12e4053849105ee10bc0b34097812e02b43bd842f008612e20b3c2951345046e246811a824719ec4d381030b861c244cc812313520f842fe891b0a1202b424184e1085d048e0028123135610d44d44123934e040c4928999091a19ec00283e713520f84236872306861e2408dc34f0f65040e00289a907ba267408183bb02362692081c9a9135610c44d383e1000a2674030891902e226941a2825d08da10e4340878905ce166c39682ff0206266418b81550246268c3ae83b5097605ec32d88ed02ce0fe20b8c9a9000a0d144cd410387ce040a0acc91f0d3a207a029ccad1982131402941378e5a148401282cf038d049e65a8524821713146608cad172208d414f82a30aa60dac2ed8ddd135615f45f0800d068e1d2414b40d796120b8a05ec75b0899001600289a901ae02f44d140b19a2602c206bc9ab134a0c34218823d05be1b3c1438406817b269c4a089ab134a10c411d830d08521b3c1ab824f05121e341a089190eba0da2058c5ab00da347a055cd130bca178468f82cb19fa0c02036c2b7075a0b92002c005135606b40368a3906420d044d381c080db26ac00281ad086e15f44d38789045500c6303892f120d00162678bf7198237746d98d131352364c00287090bfa269405882cb134e35fc5f0891b00e2170467f85c7006232b4262878901560f9c24681511a7a064c06b872d017a14844b48967026e01b40638b1d037208c40d085190bb60e842f0883905161ff44318d351a3e177c459807f17fe2fac49d83f50d4a042c10040d7891a1e2448d870913360c442ab888d07ca0802055c005134a02c401887891352269c48d8999062e0bdc06b815913321c2433d8147087e1cb417b8789134e246c2e185fd07c210e42b18249039207c405587010821035e0a3899a818f0c442ab406d8a4212343c4891b0e1222341a981270b8a138417c82c2806326a44d3891b0b8626ac21880350e1219ec018893511e6266c396806d08760f140cf8563118e1302018c9a7135610c44cc80310e7a0e52058c9a5000a268c03889a680fb1c2406380e9041101c64d58709135210c433d85c31236250403889410e1226a433d824b006101c63c4875d05aa09cc19b843906a226640e480590ac601d405884bd0c4900c62e189ab086200d4384867b13321cf445a84390f420d04038818d015900164d38031098a32b44d289ab000a2fdc2678b91046a0a7c2e389a90862364c33d8cc11bba36cc06b8d7f17c20f9c11881a10a32176c69e81711a7a330426284cf172208d414f85c7195a14642ed8be1123226a42188d93062201f43c885570a6a2c1c446826d07de2fac3918bff072a01fc215417193362c74290872d04362fac5ff807f02e225a44b38a39026e0a5c006843b038105c63858370826f368c6d281990a9614d43cb88db11b2162416484a7118e0d6415e40d792321e24385867b134600944a083c3038e266c07381370a4223aa018c9a7134a00144d58935135210c401a870b0cf600c4479899b0e5a01b41e28563096e1e24463810a80db06d433e4031972208d44d289ab02e223cc58e821b05460684002899b0f3a268c01289350de20b3c3398a3912d225042778cfd135210c401a870b17ee133c14f85c70cf6)))) (q (q (ReplayFast.packedGroup 6 0x33042ed8235046206843a488b3022233f402985e31a7a364c1ad847d0f2e2c2413683af00ce341c2d6886305ea17bc05480ed014a125c6d588c31afd04361a0820f134d042635282ad0d02037c4d48431134e25043ae85c30d3a141c16a882c81bf26944d1873700060bdc1d2878d0362037c3b3841a81bf269400489a30e6e1a9400182f7074a1e340d880df024a184c25186810105037e00489a9021206b42f980de8213000c4d289a305ee0e9439b878d0d4a06c4084867f0105042600489a90966037c00189a513461a9417b83a50e6e1e340d886810105037e48f84310b1e07ac4d3877b0b860e5421d848b090e037a041c733083618a44298082820f1ca439c89b681f3269c4a0875d01f104064d388a305b903fe23d80f081fb369c07dcd7f07fd03e64ce883d061217fa07bc9a9084e15ec04883f881eb0d0414a409797ee07fc584878912260a6c04b8459042212c41f9401f81e61c6400f40f38f120cb200fc91f0f1213bc132801f1032172a078c0a701e1037e1cf815e81b326940d7832e80eb0aac65a80ab199220e449985ef0162037a02cc8c1106606a428e40038006269a019c4c5056d000e004899b0dda07e400180f5039e1a044ce81d303d6250402c80f312361e2424a88f31112207a001c009133603d40fc8003036a075438780751001000e004813913361bb44ce891b01ea25042e189a903f204d430e8033086208e403b868101ee1a7406780d900061d7428340f782d605bc1bb40f59346266c4d282f70929038605480e081e3029407640eb9a360d7c45f402984361df401440e98bc2115c41c844681cb02a46d580e181c203b206fc0a910c6037c07640e1892e029206fc38d0149037666084c50bb501e64ce83f700f21032066c7bd1b39031e3fe85f4818b348469b40bd9a3e179205dcd1f1a6d02e614f85c68017002c2e340b38b82171a057c29f0aa502b60058552815337742d940a79bba0852052cddd0711028e17f8556812f02ec0594035806a26aa046c0b9066901c607481cc80c3031c4d2405187fa266a026c3a91335011e14e826d04fd002600489a68053088c49d4009800a0024014878d0e6e05da014c00900c200144438919004a028c24783e700520d0c0e28485051d0026038800880871a8c316400980861b4c004404380c2001433d875d123200244d289410f1a010c306860f063a011c18c872d085e06440d186ce808f01344cd89a50012096c02886211355010e4d280050086025c030804d001201444d480a504b61e343ae891912820bfc17b86970f72011c05386bd0dce068c19581a5100a11343478691119a2294075808c814f1a5c281872d0cf61d7448c894113560c9c066862d068204ba052c6cf0011025e02689a51336002412d80510c4226aa038c04d0c2626aa021c009134a093436940098012010c3c480308087269418b8061000a123c4a0804d00e20c643968503112e11fc05284e30086077c07085a9015e02a403a82ff0eba1de426b407d8742178a038c04d1356184c39580710cf60c5c0048a3900c2250400284d10f120fcc0e0847105ae1aac1ad842f107e21141f14071828e266a030c00900c21e240184061934600144d58061114a228c03e84e300e203940a380fe80e3001403e85030e5a01c44d289a305ee26ac2ab831f00c223d447481b7114a228c271867b068203d41e682d9012e029c1f3818f0e46238a053c00513460c5c0a380fe812f1cf44d5407d9346051c4cd4071934a268c17b86ce80c30024178892e809b01840268005133a1c2448d85c30bfa04044a0875d02c60c52030c9a3009b06c44ce80610b8601344a082d4809b01841a0867b015a269400489ab134626a44ce8061068211a41e2891b0bfa1e2417b8557063e222c384807103921cf41358625009a01d43d340719346051c4cd4061933a1c2400485fd00c2208423488a3011a01f44ce807113490236271822880fb266c4d289a305ee1252030c99d00c201c44d24061935226ac4d1843100c101e61fb866f01f5019e656812680c3269417b899d0e1219ec2ab831f0f1225a44b3891b0b8617f4080888b0af60d442108545015a119c18b88e9025a1f72004c9ab00120ce44d44009935600243098009135619ec4ce89250b861c241ea8467028217f40b6810102fa14144d483dd0b860f5421987cf071d00261708008808f2184276804701a900260028067014e26ac004899b112e0c643968503128219ec4d289a900c21d7421a89190f1204dc18b8455018a01e44cd872d0cf600142df8181011a233203cc25901ee1634227843d1292251c2e9834b047e1f840d5835508de1012030c005014e26ac004899b112e1cb42818941133a018438485c3017a1484294831708aa249404b811b00f2001417c834880f31e2412c4009800a029c0a3800910c213b40a180d48013269403c80050cf6029c4a0875d028e05dc48c831700fa1c3400487e90e0a0d0c2df850703021cbc2a3400983d604a44d484350f1206ec36387b900860c1444084df041a02a407880dd13521e241ee800906720ec41dc80df07e204840a940f185a201a42bb407d814e250433d807d014e250433d856280fb13544d280a7135201e43ae84350f1224641a181430f7101e603c878d056501e6053814701e200140bb831700ce267410c89250eba) (ReplayFast.packedGroup 6 0x364c203809508860352008c9a91332266c3ce8b1d0f122c1c21c834100221a7c4cc899b0f3a2c742628c21134232b4583825f024a075c014858f03e607ec15181e1038606845f0874900a20aa404f8cb5056a0ef46c980188023003c026892f07562e445f080471b2610e44d383410382182c0e881e117c232b4583825f001e0a8c05784c70a3230843a482a900921a7c26289a1133200440fb80e101a900466568b0704be003c15180af098e146461087490552269421c8341125e1e241d584071a7a344c2628db3134226645fb809f099e012c65a88c1056a0ef42e882a10032004418782cb0aae0a4c06640d5995a32d400c82b5077900664d28439086235fc2038d3d1b6632b4008841501aa330400c807481ab269418686cf047a0a1a008c9a51afe269c69e8db3134633f406a8010819b115c4318d7f19fe341c3a98d1b1b0a03346c9807280ef09e42738221172201da06ac919134605dc27788870eba250406a830d047a10e4218852b057e0d043c688790d461f32077c88d00c1039627d86bf1045024648c8091070d021668982cb010903664d489a70f120e2c06c401d96662cc400e859d07d9038611088ac81bf0d344ce40d9845610e44d4405d81b2218c4d48d930bde35fc02e40d9859616b205fc2cb0bc502ce163838680a326644cd879d163a2c1c5f5802900a1025e21e86b281232234030408f846202ba025cba3160e26745c880230095022e6c280cd1b2601ca008c053195a33044598d13098a019c65a80750162341c6d18da50a96218c68d839b0cc60042025c9130ee2012a041c607125e085c09e407990a6213c12240698eba2494132404b960e2664489814f05360f240738478807b266c497803d0ea900ce66080be805712844cd401f9b2617e2007c25f076d002613d81a0800300044d54003933a0f2c01580790cea04fa000c009001e2674001800103be04940ce84a3036a059402589a880071e240014011918601ca001c0030012003c4ce812505be128a001c9a7123200043ae8009001e26740ef80030ade049443e84a30d02001c4d2800d036a06cc1d981fb0cca1314610801f17221bb458e821b03860a8c0d0874900d232b41548cc1116604440c989a9086215ec0088db302f204cc1ee82e7040e2224209891d010500464d484310af6364c4d389191afe34f46568cc11166019c0198be11722086c00889a712321d744a08d7f1a7a26942628cad08322074352881707820c1c0688397043e212c03a401199fa341c0458cfd099e346c28e8d13035205dc008408b818a218c46180731a4e34a42668879101a042c1da8796810703dc048823902e6203a039c5e3106620e46c285f91b2e36b407040698012003c4ce8125042500566d980e480270c7c1744001934600043c687368023025c46040019352268c0aa89a3036233fc0048c21003e003c5c8899d0dda2c7410d82a303be15bc0d087490386268c4d48be117d6027c00983a10596004419e82bb03f607b409284a30806005465683010bc635fc0338d070b5a0b044d389190d0236cc00189a51a7a1a94431831f0002344c0414015934626740ef8125002a01cc13883bf044d00466d980091352268c28a81b50aa2106467f8c21003e003c5c8899d0dda2c7410d82a303be15bc0d0874903862f845f5809f00260e846bf8125134a34f400882130d4a01a4656830f060e19941cb810280ef011c456405d86fe01da00fc23503722e3c3768b1c801f26a4007801f086204342be401f801226945f0800f0b1e077c5c78235046207740f1801f1a2634f46c989a91842268c67f82cb028e06c43528b1d060e0c3c6bf821b072e01741a38beb0e9203741d085e1107217bc034845710c6230c6d58077871603c4037cdb3092d01a60048c2100a60a9c06c809e801f26a421880030d020b7c39e8789123e003c079810d00de13cc2bd869d134e0a543ae85c30a0e1d9403b83f906f608fc0f4842f022e0d942f585770e361ebc068888100d101be0048789123e003c001810d0d02001c399400f80121cf46568c21035a133c5f08bf701660dac16f8cc1098a176c0da81b3003e344c69e89a319fe0b2c0a386a503ca0e8458e831f1b6617840dc823103421d24029845710c60bd4000cb1d13460b2c67f80090d02364c00189a71afe230c2fc80a901da029424b8dab1b5a368c6d2854b1b2e0e6c46d8d8501de20cc68d8d0700ce0ebc0148b09000210740378733001d007e00f80df135210c4086857c803f037c00489a90862000c34081ad05be1cf40798503112e1e2448f801f024a077c1d9887d021a001c279884b0d3a18ac0b084bb0e7622044428068803f2694004873d123e000c0d6850301be03cc0da81b30d022f844d4843118422e3c11a823103421d2407c884b003e2c2413683af021236cc09d81790b4a0f7419c85af061e0ab41bb8381040e03dc089808f011621f2084c0df099a002416f873d098a06b42678be117ee02cc6108cad06d633042ed88b3022232d4033806d0bc61a0469e8d930212269c67e89411a0e1a742d6879710c60bd42f780a901da029424b8dab118635fa07ccb8f00121e2434080df1352000c087813b0672001c43e81eb134e0d9407c410f8e7a247c06f80f31b6604244d380df099a002416f873d098a06b42678be117ee02cc6108cad06d6)) (q (ReplayFast.packedGroup 6 0x11cc2838765034a0f6c1b7400998421d245f08008806b1ccc137401b963a266c489801b00b90076460801c804f0a94056401190c625340084015998223bc00a400f99820144262800e804b0f3c05b402180ea22a4041401d879e02dc68d4015898a103a008c2f50029003e102800e800b26940028011049a14aa00ac5f90029003e04785df08ae218c17a88ef117e346c419894d0bf2021407680a501f601ba002c00f000a0c4c008400f934a26a44d5800506721f24218857b0842269c4d589a9067226844cc89a309de009400882531336015c23f899d086a009c01083850b362664012801104a6022c4cd84b10e6626a41b084fd082e19543a5818505e60b9a002c9a5000a00944cd899900f61ccc4d58011001e06d40d987a104e9003e4d589a9086200944cd80111332102c21c833f0f1209d426087a1063e0e0c20d8087047e01ac14682b8800b269c4d28005133200944cd89a1002212dc18f803d0f26106c0c2847c800b34f4583825f133200944cd879d163a003c15180af17c20d1c4d084cf1346015c5c8804700fe014467e807b1a260a144d58005184200741538079133a26a42188cc11b2600440c9803501121a040da81ad00d21e845fb808b122619cc46088ef117e346c06288630bd2007c6bf4089933226ac012899b1342268c03d8057133a04940c98d3d160e097c3ce8b1d001e0a8c0578be1068e133c5c8804700fe014467e8d13050a0014610801d054e01e44a084ef0e6633046c9801106ba35fc22884b717ee20e42258383122616fc27b88c10ce609dc00f4005804a266c4cc89a100f624bc00886070a42001425b831f007a1e4c044401f9a36031443188c3003e021407680a5012201bc29a808d07fd01be6d6806e812b36ac05340919b5601ba047ccb7056902166d980a881070b1405e4079874202f203ac2c50bc501ce48a84c680db24cc684406983b62682033c72b0d4d01760ba8044809f013c008405185a60372024c7a10745010e6c98d871b2e36b418580fe80530e2c198401d97c22c1c5c8826d17d6267400e89a0804f04c4050402591e60042007c029001d00460128011035a26aa012c9990022268402e8043004a009c268878908e2269c30387890d02020c0e0891909c20f9c1a1825507d1009e4d287891356010c4cc80251342134400889a707ce009c131826106f5009e48c80b2804b017400889ab008601244d0800507be00340338999195a2c1c12f800f0396131415180af004e14641548cc1116604440558cb50162269c01289a319fe341c04282f50a96364c2f780250a96344c69e8753129a36ac07e80fe809326944cc80110d02268402189a70e160144034805d00922662034c99b0f120242021c0691332004434089a100ba26ac02186eb134e1c9c39a85cf125e1e2435e8723123224f449c835503760fa431988bd060501a602e8011135626840d680431332269c3c4868100d2014438b871f01ca25244a3807880d326644d380690f120242034c043133201ea028c4e90f45010e4d080431332269c06f404d8f120562021ccad00ba330461089a1002226ac0d68b0704be2f8411881a10e9222cc021800f075e1314047836b0bb604445d18999009a221c0288db30f12133c5fb8681134e35fc4a0891900d20ed43918b91055e34f40118d93195a33044598067196a02c4431806d1a26131403a88c3002e01cc489841f1a35010e4d0801113321a04021804d134e07e427788870f1224640ad86e90459013602e84c5198230846568b0704be00444d58be1011e0dac2ed89a1035a08c40d087491166044467f805300a236cc02689ab1b2626640088043134603bc02e8789134e0db40d689191342056c6bf8c21160e097c5f0823103421d2467f8053059601446d98d13098a3304656808f06d6176c45981110d0202543cb8d3d01d1013600783af00ce34f4026409583f213a4374822c80a3010c00889ab036606d408e404393420044340899900a2010c4d34051812a36cc656805d198230844d08011135606b4583825f17c208c40d087491166014404f8cb500ce01b4262808f06d6176c0888d3d0099010e4a0888713361e2439188770fa6034407384d509ee010c43787eb0e3e14cc1e98875020d02564d589a906720174008899b036606d434089990aa2269c2108723134a16bc0458048811b0b6c419408b93361ccc27b838306ad01de27b804280e3123438c891f0be601c202ec9a5002226ac368852a809b268c0258cff1a0e02146898d1b05961d4c0458d7e8097344c1658456803b2c1c4cc8077003a09e2008c01113550126497878912320d0c1f78121104d010e27485830db900464d4838b01b2004402183410afa10c44d44043934e28e40e04019820a010a008c011071626a2008c999134200444d380de802300444cc89a1134e05dc6bf8019098a30846568b0704be07d45fb869f099e07e40f781fd0172003c1b589a9054615ac5f0874917d60aa404f8cb5056a04444d28407083234f465680610a2a0bb41488293067e0e5c4008cff10b60c0403380bf1a0e20e402e4019935200444cc89a71336225c218843b0d3e07fc25881c106c2180c27f8855109a02341214011802230844d08cad160e097c4cc81f517ee1a7c26780b903f207bc0fe836b001e0a8c0d08749055201842628c211352) (q (ReplayFast.packedGroup 6 0x155c4d1821d0af610844d3872b0cf6181c48c8031006e1a5c25e86e509a5001e4cd8607125e001a005c00b068a26a2005c9a50002000c395867b0f12181c4d5892f133612c44d48431043a15ec2368421073a166c0df8015005e18e408f87e70dc6172a004c9ab086e06b40018607125e0cec4d581ad066626a2003c0150836138c0c382ee8007269c007860b000601ac48c80071346250400485bf0ad213941218100801334f466089ab134a000400785b10be6003400b8cad0a9e13140038cfd117e268c3ae8c21174600cc2678bf70016000c305800904d20374155840f0042250448c8789036a06cc0ef837303a62e44035892f0036344c68d803f10c60bd400e81fd03de0f440a5811d02860bf434b82af106626a46c98397002100762628cad17c2133c5fb8cc113362c7400e87e70fda0d0c04c82af089e13544198d930c62013c4a68bbb161217e408a8042803b209c09087b88037268c4a08471091e0b5c1214007802e32b44d287891356000400785b1036a06cc5d180030066182c00481df06e601ac2f984cf17ee24bc17b8d3d00c20ba439b81e513360c7c0df84b1083611ac014865f000e214c1a0803b0072006c1a185cf0c9a05fc22289a919fe009200dc99b08a6047c27b80770056155200bc9ab001e1cf42d8400f935624bc007821d1351003e4d389a50f12009c340801f000e00d44d189ab036a06cc00e8033000224bc48c803d006a268c4a0801d0eba24643c480270d02007c0038d3d184200cc5fb84cf00022e8c4d58be104f615ac3a48cfd00a606d40d9800b195a0dac66084c50bb6038c060869d09aa0abc5c8800d009e01f42a78b09117e008c2d6886305ea003c0a1811d00d2344c6c98d7f002d003e5d184cf17ee002c656836b198213142ed827b0ad61d2402980c101c60abc03e854f117e16b443182f51336006c35688c11b26212c0d48d130a3a003c41983fb005900f601b84b1095212bc4cd8143023a12ec09e811906c500de49784490c720d0c09080d0806b007c0138681134a1e2449782f707a20ba4003899b063e06fc258841b0fce1da4424818510120524191880a803f00746568cc1184200cc5fb84cf00022e8c4d5802717c209ec2b587491166002c1b584c50bb6000c0ff87330db20aec4cd8b1f06360ebc2a7840f003e2694399899b06220ba200fc9a319fa008445f8d3d0566016c00f89ab00660004399899b1a7a330400e8cad004e2c7c18d83af0a9e131467e88bf1746133c5fb800b18420dac2ed8be104f615ac3a488b3081e268c01081430ebe000c0ff86d90f1211c426685ad134e268c2668cfd0eba25040bb8d9300d22c243cb804500b2004200fcd131a36031443182f5134e344c4d181430eba25044d48d930862164c3b5801f1afd009e4d5892f0006167c128833a803b26943c48001125e000c0ef82fb008200d4033879f003a268c10689a708fe25041e884b713360c7c0df84b1004d007600180411356000449781df134a007402e8048803b266c258801c806b1cf44d54033935624bc00181ad00ca16c421b833a803b004c00e80e70c7100ae2c885a8805306143b48242804f106c31c8183032a015c141401d933612c4399892f005e18e4220811f00ae16a200ac99b0e6200aa001c9ab00060b7c00e8001133a17cc0254003803a00041ba8c21174626745c7823500c60a9427380711612008c0398749198217cc01a899b0ebe2c7c0ab82ab0a7a24bc02a84b5045e269413783730e6a012c34084c5004e0b4c06e86590052121c3a087150e36173c35e805f0422269c6bf854b11a2237446b8547135626a41aa81ad17ee00f45f0803311de00540368003000226944ce85f3003a012c4d581b5045e09bc1b9803700dd000e65685a1018a011c4d5892f133a17cc4d4821d1b261e2448f8003111e01d415887e30582031c461823f0ece02543a780ed0a0202944118091087a0e9c1c04047808e268c23780d0808f07fc4cd8311019e032c06d80970465007600e899d135226ac218804713460b7c20380f50af9011e4d2830d05d100a64ce891f046d0076497899d0be626944d489ab08621e240148681036606d4037821d009a000449785f3135226943c4821d01360bdc2a88047134e108423684930c2a0c7c4cd84b1003901364d1857b0842013434e82ff00a100a64d58789135210c4497899d0be600a2037c2fb0f420de2028c3430c52155a023c431000224bc3c480510af610842f983310d02011c4d282f707a1011e4cd87330962004c023406b8d021bcc2514069934613b4430844c80972674123804b04dd01760da808080af12c44978733005e18e437384f7084a082a028c3410846269a025c1ff0125011e0a28638807f33f4180854f19fa268c22b80bb01d60aba016cd931a2632b41578833129a010c2d184cb03520f6404e83db007e00b201ec99d09ce266c58f875f008d007648c899b0e66170c2f98325028a00f200bc45710c6230c2fc808501da0294048806f002e00741ff40259afe0b2c689800b18420dac1548205107226ac2188be1172226746c981d103a60034180804b10c6230c2fc808501da0294048806f1b46005c1c883ff1066346c01288c11226188c58f8b1d0192030c0de81fd06ce172420c8550803b20cc489801c808f2fdc5d18b8f01be035a01ec1e70eb2) (ReplayFast.packedGroup 3 0x134200144d5800105be00044d589a505d61e2418689a9047a10c41e280070146000c4d28001061a269c17587891352001c05183c5123200240d880008013268c3ae800880070afc0d88002801301a400c4007868210e2001c9a3134e24643ae876b0031000600080030c0e24bc4d280090cf61cac0038211114e1344224869b06c6266c25a843d010e034a003c0030cf626943c4800b000e23cc1e8814705fe268c006896712d21b944d3891912821a5c06884bd078d0036303892f120e269a003c00b0002000c4d287890c0e26ac497899b096202d44d48431000e0c7c0098121096e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408400400a000008080000000000004000010008400000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408400400a000008080000000000004000010008400000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408400400a000008080000000000004000010008400000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 82, 87, 100, 122, 175, 183, 205, 207, 218, 230, 235, 242] 0x408400400a000008080000000000004000010008400000810000004000000 hsat ?_ (by rfl)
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
