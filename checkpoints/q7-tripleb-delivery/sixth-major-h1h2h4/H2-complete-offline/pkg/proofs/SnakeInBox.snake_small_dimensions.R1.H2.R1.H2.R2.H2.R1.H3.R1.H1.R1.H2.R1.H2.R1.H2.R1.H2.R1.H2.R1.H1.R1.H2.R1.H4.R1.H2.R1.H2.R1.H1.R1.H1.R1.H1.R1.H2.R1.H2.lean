import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b21642a849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6589b)) (.fork (leaf 0xd219c32849) (leaf 0x110619268))) (.fork (.fork (leaf 0x107145) (leaf 0x2023f44087d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3346284d)) (.fork (leaf 0xd619431843) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x5d03a)) (.fork (leaf 0x10d18f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1da3a472865)) (.fork (leaf 0xf61dc39853) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc3d802fe)) (leaf 0x3a05c0b015229852028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1742d81d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23dc798d7)) (.fork (leaf 0x18628c41803) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x10e1dd)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb355f2bc)) (leaf 0x14227c4e899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ca1d432845) (leaf 0x1318b2))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xba16c0e81b)) (.fork (leaf 0x115195) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23a473869)) (.fork (leaf 0xf21d432855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd2d9e33a)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 5 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xf617c2d81b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x107131) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021fc3d877) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d21e434865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e635c698c3)) (.fork (leaf 0xea19431845) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x12222408809)) (.fork (leaf 0x13a2644a893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcb58f240)) (leaf 0x3b05e0ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b232462889)) (.fork (leaf 0xfe17c2781f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023f4768dd)) (.fork (leaf 0x15a2744688b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ce39471863)) (.fork (leaf 0x108a0f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xbc5712e0)) (leaf 0x1c62cc51883)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ce1a433827) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x20230440841)) (.fork (leaf 0x13e2744d88b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3945686d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x141852))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12581a)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 3 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e634c59873)) (.fork (leaf 0x104a07) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d21e434867) (leaf 0x13583a))) (.fork (.fork (leaf 0x101147) (leaf 0x14227c4e89b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b6354698c3)) (.fork (leaf 0x1c61ac33863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2402803004003004)) (.fork (leaf 0x16224446889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61ec39853) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc758730c)) (leaf 0x15a2ac5288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae324638c3)) (.fork (leaf 0xfa1742681d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x112a23)) (.fork (leaf 0x13623445883) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xda1ac3282d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x11b806)) (leaf 0x1822844f891)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1328b4))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7e0dc17827)) (.fork (leaf 0x13225c4a889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d239464869)) (.fork (leaf 0x108175) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x103153) (leaf 0xd65a5348)) (leaf 0x16a2cc52835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc21742d84d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x20220438861) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3746d89d)) (.fork (leaf 0xda1ac3182b) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1d239c728e3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ca1d434865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x10813d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1d439865) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcf597242)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x10d1cb)) (.fork (leaf 0x1021842e859) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x85)) (.fork (leaf 0x10e18d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d2394718a5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x125e44486))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xc05792f0)) (leaf 0x1ca2d4548a5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c23646b899)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca15424845) (leaf 0x20238440861)) (.fork (leaf 0x1762744d81b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1181ef)) (.fork (leaf 0x1021e43a869) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdcdb2362)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5689d)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc71873)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be36c4d85b)) (.fork (leaf 0xe21a433829) (leaf 0x11161b268))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3345688d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe619431823) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7506a)) (.fork (leaf 0x12223c46889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea39462865)) (.fork (leaf 0x1e61dc39853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x11f88e)) (leaf 0x1622b4558a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ca354668c5)) (.fork (leaf 0xc21742681d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15226444809) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21b435865) (leaf 0x138840))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb5563234)) (leaf 0x14227c4e821)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x106605262))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x14227c1081f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1e23a4728c9)) (.fork (leaf 0xea1942a835) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xd4da2246)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x118a2f)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2022043f861) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e636c69893)) (.fork (leaf 0xea1b434865) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2744a893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c63867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc214427811) (leaf 0xcd593242)) (leaf 0x2f0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10aa13) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19a2b44888d) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021c434831) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11d80a)) (leaf 0x1ca2b4528a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ce19c31847) (leaf 0x10c611266))) (.fork (.fork (leaf 0xca13422843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1b62744d893) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x10d1ef)) (.fork (leaf 0x1021e43b875) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdbdb035e)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1b61742d81b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021f43d83d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21a432829) (leaf 0x11462126a))) (.fork (.fork (leaf 0x10c147) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635c698c3)) (.fork (leaf 0xe61ac31823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11620c05803)) (.fork (leaf 0x16625449883) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61cc31833) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x120890)) (leaf 0x1da2b45582d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce35c63847)) (.fork (leaf 0xc217c2781f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1962ac45883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xda1ac2682d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb956b236)) (leaf 0x1422744c821)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xee1a433847) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1622b41882d)) (.fork (leaf 0x1b22644a889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1dc39837) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd85a9248)) (leaf 0x1ea2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c632c61883)) (.fork (leaf 0xba16c2a81d) (leaf 0x129822))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14622c41803) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61ac2582b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb155b2b4)) (leaf 0x3785f0a013e2684b01e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1b432845) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xea1541a815)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23a4738e5)) (.fork (leaf 0xea1cc32835) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd159b244)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3346584d)) (.fork (leaf 0xd619c32863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x4f01e)) (.fork (leaf 0x13e23c4580f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ca38c628a5)) (.fork (leaf 0xea1cc31853) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11e88c)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c4c859)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xee1cc33863)) (.fork (leaf 0x1b627c4d88b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1021e42c839) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b21e42c855) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be36c6589b)) (.fork (leaf 0x1d21a433865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1422744d895) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3746684d)) (.fork (leaf 0x1c61ac32863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x72064)) (.fork (leaf 0x11318f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3b472865)) (.fork (leaf 0xee1cc31853) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc4d82302)) (leaf 0x1762b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ca334648c5)) (.fork (leaf 0xc21742a84d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15224444809) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb4561234)) (leaf 0x1822844f89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ae2644b893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1d432835) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x123896)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1161bf)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d21a432829) (leaf 0x13683c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1be2844f81f) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e635c69853)) (.fork (leaf 0x1ca19431845) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x15222414809)) (.fork (leaf 0x1aa2644a893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3a473867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x121812)) (leaf 0x3b0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b234464889)) (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0x12c828))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19a2b44688b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021c436851) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xbd5732e4)) (leaf 0x15a2a4528a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee19c31827) (leaf 0x133836))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xda19426845)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3345686d)) (.fork (leaf 0x2ec1f83c0770e41982b036) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdb5af24a)) (leaf 0x17e2f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 27] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b61742d853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021f43d875) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d21a433829) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x107147) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b635469893)) (.fork (leaf 0xe619c31823) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1a22c448889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xe618c29833) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc8589310)) (leaf 0x1da2b45588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x10815d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15623c45883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x116a2b)) (.fork (leaf 0xfa1b43584d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb8569236)) (leaf 0x14227c48821)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xd219c31847) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc611421803) (leaf 0x620bc1682b)) (.fork (leaf 0x1b22644b889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23b4728cd)) (.fork (leaf 0xf21dc39837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215429845) (leaf 0x124898)) (leaf 0x16a2cc4a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19631c61883)) (.fork (leaf 0xba16c2a84d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1f23d4728b5)) (.fork (leaf 0x20220430841) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf61b43582b) (leaf 0x118629450))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235462895)) (.fork (leaf 0x1ca1a432845) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xba1540e815)) (.fork (leaf 0x1aa2744a815) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1d439835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe214426849) (leaf 0x122894)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1a23346584d)) (.fork (leaf 0x10218428821) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x87)) (.fork (leaf 0x11218d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da39471865)) (.fork (leaf 0xf61d439833) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc157b2f4)) (leaf 0x1ca2b452825)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c64859)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10de14426))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xda1ac32863)) (.fork (leaf 0x1b627c4d893) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021e434859) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x104159) (leaf 0x12781e))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e638c69873)) (.fork (leaf 0x102a03) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21a433849) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ba3544e895)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xd619c31843) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2102202402803004)) (.fork (leaf 0x16224447889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ca31452865)) (.fork (leaf 0x1e61ec39863) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc6d8623e)) (leaf 0x1da2c4568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1ba1742a84d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1922a444809) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be36c6b85f)) (.fork (leaf 0xfa1b435865) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb6565234)) (leaf 0x1c22844f899)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x15a29416825)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e23a472869)) (.fork (leaf 0x1ea1d432835) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0xd5da4246)) (leaf 0x10d1b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 6 4 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(inc h 10 6 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2023045f8b1)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2022043e861) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x107169) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xda1a432825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2744c895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21d439855) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe214427811) (leaf 0xce595242)) (leaf 0x1e22c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b63346588b)) (.fork (leaf 0x1021842f851) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023e478881)) (.fork (leaf 0x15a2744680d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da3a4728e3)) (.fork (leaf 0xf61dc3a873) (leaf 0x125643484))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xbf57723a)) (leaf 0x16a2b4548a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ce1dc33847) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1b62744d88b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x114a27)) (.fork (leaf 0x1021e43b859) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdc5b1360)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xbe16c2981b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021f42e83d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21a432849) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2844f897) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c69893)) (.fork (leaf 0xd219431825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x14620c11803)) (.fork (leaf 0x1a625c49883) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239c718c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xca58d240)) (leaf 0x1da2f4588ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a232463889)) (.fork (leaf 0xbe16c2781f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x110a1f)) (.fork (leaf 0x15a2444688b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ce394718c3)) (.fork (leaf 0xda1942682d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xba56d236)) (leaf 0x16629451883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xd219c23827) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xea1cc1a833)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1da394668ad)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd95ab248)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 2 7 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca324628c3)) (.fork (leaf 0xba16c2681d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746689d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1378be))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb255d2b8)) (leaf 0x2f85009f1342584701e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba35462895)) (.fork (leaf 0x1ca1b432845) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x13e25c0f817)) (.fork (leaf 0x10f195) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1d239c728a9)) (.fork (leaf 0xea1cc2a835) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd1d9c336)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0xce19431843) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x5702e)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ca38c52865)) (.fork (leaf 0x1e61d439853) (leaf 0x128649276))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc357f23c)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3746d89b)) (.fork (leaf 0xe21a433865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x102145) (leaf 0x2023c440871)) (.fork (leaf 0x1b627c4d81b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xf21642a819) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba36c6585b)) (.fork (leaf 0xd219c32829) (leaf 0x110619430))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19a3144684d)) (.fork (leaf 0xd619431823) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x6a054)) (.fork (leaf 0x11018f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ea3a472865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc4581300)) (leaf 0x1762b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ba1742d81d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13224444809) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11a804)) (leaf 0x14227c4e891)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ca19422825) (leaf 0x105603262))) (.fork (.fork (leaf 0x10ca17) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13e2644b893) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23a473869)) (.fork (leaf 0xf21d42a835) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x123816)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1141bf)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x128820))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d21a432849) (leaf 0x115623444))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2844f81f) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e635c69893)) (.fork (leaf 0xca18c22825) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1322240c809)) (.fork (leaf 0x16a2644a893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de3a473867)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcbd9031e)) (leaf 0x3b05e0b015a2a84602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d232462889)) (.fork (leaf 0x1be17c2781f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2744688b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021c436869) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xbcd722e2)) (leaf 0x388590aa14c29051822)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xee19c31847) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xba15426845)) (.fork (leaf 0x17627c4e89b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12589a)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 3 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xf61742d853) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x10817b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d21a433849) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x104147) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe619c31843) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x640a813024043084)) (.fork (leaf 0x16228448889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1e61ec39833) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc7d8830e)) (leaf 0x15a2ac5282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19623445883) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1da1b435865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xb7d68236)) (leaf 0x1c22844f891)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1b235c69897)) (.fork (leaf 0xee1a433863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa611421803) (leaf 0xee19c1b827)) (.fork (leaf 0x1422644b889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d239454869)) (.fork (leaf 0xf21dc39867) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x108153) (leaf 0x124818)) (leaf 0x1ea2d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x19631461883)) (.fork (leaf 0xc21742d81d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23d4728d5)) (.fork (leaf 0x20220438841) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf61b43584b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xd219422825) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x10a13d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1aa2d44e895) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1d439855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x122814)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x10f1cb)) (.fork (leaf 0x1021842c851) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7)) (.fork (leaf 0x10f18d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da394718c5)) (.fork (leaf 0xf61d439853) (leaf 0x126645274))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xc0d7a2f2)) (leaf 0x1ca2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1c23646b859)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd219c32863)) (.fork (leaf 0x17627c4d893) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021e43a859) (leaf 0x142854))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdd5b324a)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x10117b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b634c6585b)) (.fork (leaf 0x1d21c434867) (leaf 0x11161b434))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ba2744681d) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae354698c3)) (.fork (leaf 0xe61ac33863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x79072)) (.fork (leaf 0x14224447889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea39452865)) (.fork (leaf 0xf61cc31853) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xc658523e)) (leaf 0x1622b45588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca35462845)) (.fork (leaf 0xba1542681d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x19226444809) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21b43584d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xb5d64234)) (leaf 0x1822844f899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x390360680ca18822024) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x7a0d416825)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ea1d432855) (leaf 0x140850))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xd55a3246)) (leaf 0x3643c85b0b416628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 6 3 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 10 5 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2023045f8b9)) (.fork (leaf 0x1b616c2981b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea3cc72875)) (.fork (leaf 0x2022043e879) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x104169) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xda1a432845) (leaf 0x1308b0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee39c71867)) (.fork (leaf 0xf21d439865) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xcdd94242)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021842f859) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x125643274))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x11d88a)) (leaf 0x1ca2d4528a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ce19c31827) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762744d88b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1101ef)) (.fork (leaf 0x1021e43b869) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdc5b124a)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf617c2d853) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021f43a83d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d21c434865) (leaf 0x114621440))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2ec568ab)) (.fork (leaf 0x14227c4d897) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xd219431845) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x12620c09803)) (.fork (leaf 0x16625c49883) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61cc29833) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc9d8c240)) (leaf 0x17a2c4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x19231c62889)) (.fork (leaf 0xfe17c2d84f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x10ea1b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1da1b43584d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb9d6c236)) (leaf 0x14227448821)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ce1dc34867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x720dc1a833)) (.fork (leaf 0x1b22844c889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xee1cc33837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd8daa248)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 11 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1742d84d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18622c41803) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13783e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb1d5c2b6)) (leaf 0x3785009f1342584701e)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b23544a855)) (.fork (leaf 0xda19422825) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x10e195) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ea1d439865) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd1d9c244)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da3346584d)) (.fork (leaf 0xe619c32863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x5602c)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ca38c62865)) (.fork (leaf 0x1e61d439863) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc2d7e23c)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b23544c859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x134838))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xf61cc35863)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdedb624c)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b21642a819) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xf61cc3585b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be36c6585b)) (.fork (leaf 0xe21a433849) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2844e88d) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3344684d)) (.fork (leaf 0xe619431843) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x73066)) (.fork (leaf 0x11518f) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da39462865)) (.fork (leaf 0x1e61dc39863) (leaf 0x13c848))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11f80e)) (leaf 0x1762b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ca354648c5)) (.fork (leaf 0xc21742a81d) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19224444809) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb4d62234)) (leaf 0x1c22844f89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1422741081d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1d42a835) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd45a1246)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(filled h 50 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1171bf)) (.fork (leaf 0xf616c2981b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ca19431825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x19222424809)) (.fork (leaf 0x16a2744a893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c638a7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x121892)) (leaf 0x3b05e0b015a2a85202c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d236464889)) (.fork (leaf 0x10915f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023fc778bf)) (.fork (leaf 0x15a2744888d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e639471863)) (.fork (leaf 0x1021c434851) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xda17426845) (leaf 0xbdd742e6)) (leaf 0x16a2b4528a3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1338b6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xea1942a845)) (.fork (leaf 0x1762744d893) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x108177) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdbdb024a)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021f43d86d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21a432849) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x109147) (leaf 0x1da394568a5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b635469853)) (.fork (leaf 0xe61ac31843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x12e25449883) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1e61cc31853) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x120810)) (leaf 0x15a2ac4682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae31c61847)) (.fork (leaf 0xc217c2d84f) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19623c45883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023846e8d9)) (.fork (leaf 0xfa1b43582d) (leaf 0x139842))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb8d6a236)) (leaf 0x1c22844f821)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ce1a433863) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xda1ac1682b)) (.fork (leaf 0x1422644a889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e23b4728ad)) (.fork (leaf 0xf21dc33837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215429815) (leaf 0xd7da8248)) (leaf 0x1ea2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1742d855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x12622c41803) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61ac3182b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235462855)) (.fork (leaf 0x1ca1a432825) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x13a2540e815)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23a4738e5)) (.fork (leaf 0xea1cc32855) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd0d9a244)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19a32c6288d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x4e01c)) (.fork (leaf 0x13e2444788b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea39471865)) (.fork (leaf 0x1e61ec3a873) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11e80c)) (leaf 0x1ce2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646b859)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xea1cc32863)) (.fork (leaf 0x17627c4d88b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x2023c4768b1)) (.fork (leaf 0x1021e434839) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12681c)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 0 2 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x108159) (leaf 0x12789e))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e638c59873)) (.fork (leaf 0x10317b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21a433829) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1be35c4f897)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ae35469893)) (.fork (leaf 0xd619c31823) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x610a212422843084)) (.fork (leaf 0x14224446889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61cc29833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc758723e)) (leaf 0x17a2b4558a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x10f1c5)) (.fork (leaf 0xfa1742a81d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee39c6b877)) (.fork (leaf 0x11e23445883) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xda1ac3284d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb6d66234)) (leaf 0x14227c4c821)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xea1941a825)) (.fork (leaf 0x110197) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23a472869)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x101153) (leaf 0xd5da4346)) (leaf 0x1161b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2023045f8a1)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2022043c861) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61b435863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x17e27c4781f) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba3646a895)) (.fork (leaf 0xea1a432845) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1aa2744c895) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21d439835) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xced96242)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x1021842f821) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x5)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d2394718c5)) (.fork (leaf 0xee1d439863) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xbfd782ee)) (leaf 0x1ca2b4548a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ce19c23827) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1161ef)) (.fork (leaf 0x1021e43b839) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdcdb224a)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1b617c2d853) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21a432829) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17e2844f88f) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635c69853)) (.fork (leaf 0x1ca1a432863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x18620c21803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcad8e240)) (leaf 0x3b05e0b015a2904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b232463889)) (.fork (leaf 0xfe17c2d81f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023f47a8dd)) (.fork (leaf 0x19a2444688b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ce394718a3)) (.fork (leaf 0x1da1b42682d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xbbd702de)) (leaf 0x16629c51883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ce1a433847) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xee1cc1b833)) (.fork (leaf 0x13e2744d893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1da3946686d)) (.fork (leaf 0xfe1dc33837) (leaf 0x13be704de))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd9dac248)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ba1742d84d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f23dc798e7)) (.fork (leaf 0x18624c41803) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb2d5e2ba)) (leaf 0x3785f0a013e2684b08e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba35462855)) (.fork (leaf 0x1ca1b432825) (leaf 0x131832))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x4207c0e81b)) (.fork (leaf 0x111195) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239c72869)) (.fork (leaf 0x1ea1d439835) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd259d338)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3346288d)) (.fork (leaf 0xe61ac32863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x5b036)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1e61d439833) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc357f2fc)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21a433865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x103145) (leaf 0x2023e440879)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc718d3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdf5b736c)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa1a222ca7f0bb6110e04f826a888304ac096828a887f222c4478288886729fc13a8ad304e1107604f8a7e84c72a0c4638263119510661df83bb050d10561e183c1050d104e22e8463081f222448b440b87360e8414543e385360fa41ed807e87bf3c9c79b430f861e358a1ecc30f1ac10f5e1878d5e87a70c3c6ae43d1861e356a166c2cd18e10ebe1668c6e87570b3463643a5859a31aa1c5c2cd18d10b5616a8c6287130b54630438785aa317a1b8c2d518b90d7e16a8c5a85b30b64622435585b2310a1a9c2d918810d4616c8c3e865b0b6461e432b801630d2194c2eb17b90c9e1758bda864b0bac5ec432385d62f5a190c1d317750b7616e8baa863f0b745d442df85be2e72178c2df17350b4e5c682f105a62dfa18ec2f116f50bee53782fa82f729bc0bd431b90962a1218cc3350a890c5e53b804301ed0c56542884513762652189c845137621a2188c12114f10c3e6ab80011ab10be60fc8a7c85ef1bbc48842ef810e01fa02ec37700ba0dfa174cbb3176a0b6e35a809715050b6661c829d18750b5662b8c59032f29f40cb8a7e85a3311c5668c48859b31941588c6685971bc454041d5984a308c5fb8ac717f104166068105181d002e0058c1f181a303c164800b05ae0bac60f81d5179a2f745f7800b05d6074c60f81d5184230146038bf717f22fac5ed82f717950b265f08ac517c507566078c0d17862af45e2400b85f207541758bdf05ae2f441748bc105ba2ec416682cb05a20b5416c82c900163cd47998b408017002c5a742c985922d7216cc2d916cd0b5616a8b7485a30b445c242cb85962e52166c2db1745075617582d703a60b7416f8bf317ea2f845f18bdd179a2f3c5e18bc5177a2eac5ce82ef05a60b345be8b7f16f22db40ea8b6a85df2e345c38b8902160bba17cc2eb05ae074c6048c0b17ee2fe41798bef17ba2f3c17bcbbb17662adc5da42f397f22fdc5f08ac317c50bc61788b69052e2daa178c2cd16d90bbe3938a7885d72f4c1568bd485af074c1748bbe83a70bac17782d705a60b345c78b9117122df45bf8b7916da074c5b542ef85be2e7a175c2dd17590ba617482df05b62e82174c2dd175d0b7e5cb800317310b765d2829b174d0b6e16582d717250b2e16882cb17050b4616a82d116e50b5616c82d516c90b6616c82db1e663cc459f42db80162d3216cc2c916b50b5e16582d317010b2e16882cb16e10b4616a82d116c50b5616a82d71e623cbc59e42d780162d2a16ac2c916b10b4e16582cd16dd0b2e16882cb16c10b4616882d31e5e3cb459d42d380162d22168c2c916ad0b361658b5f059a0b447958f29166d0b460058b44859b0b245a942cb85960b347968f2b16710b360058b4685972d54164ca7316a1002e5378b4280130024581800a858f0024580800a858b002457f800a857f002457e800a856f0024578800a800f0024570800a800b00145538006856300145528006855b001455180068007001455080068003000454f8002853b000454e80028537000454d8002852f000454c8002852729d45388a92851729cc5378a90851329c453a8a8e850f29bc5398a8c8507255c005428190ce001a134c865000d099e431800684c72184003425b90be001a126c85d000d092e41c8002849320d400142479066000a122c77f000d090e3bd8006847f1de4003423b8ec2000a11ac6d9000d08ce36b800684571b5400342218da6001a10fc6d1000d087634a800683e71a4c00341ef8d22001a0f4c68b000d077632b800283af194c00141d58ca2000a0e9c64f00050746003864d0009073e00386490009073600386450009072e001864100010726001863f0001071e001863b000107160018639000106be0018637000106b60048635001506ae0048633001506a600486310015069e004862f00150696004862d0015068e31280088343188c004419f8c4200220cec61b0011066e30b800883331854004417d8bf200220bcc5f5001105d62f8800882e717bc00441718bda00220b6c5eb001105a62b3800882cb1594004415d8ac600220adc47500110566239800882af11bc004415588da00220a9c46b001105461968004827f0cac002413d8652001209bc327000904661928004821f0c8c002410986420012079c31f000903c618e800481df0c6c00240ed85be0002075c2dd0001039e16c800081c70b5400040e185a6000206ec2d10001036e166800881af0b2400440d3858e0022068c2c50011033e0d78004819b06b400240b98356001205bc1a9000902d60d380048167069400240b183460012057c1a1000902b60cf80048157067400240a982ae0002053c153000102960a88000814702e40024099816e0012041c0b5000901f6059800480f702c40024079815e001203bc0ad000901d6055800480e702a4002406f814e0012036c07d000101ae03d800080d301e4000406780ee0002032c0750001018e037800480c301b4002405f80d6001202ec06900090126033800480770194002402f80c60012016c061000900ae02f800480530174002402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1ccc53c460f8e7629e2286c73514f1141e39b8a7886a71fd454043258fe22a0216fc5070a1a2a52164c353059230b46178c251846075419282c9185a07546118c25185e1d246078c1317fa0b7c5f082cb17c50c9653b813314f230346098bfd05be2f8437e8be28593183c1928c0f181a0b241928c0d0c52183c31282df17fe2f9419185c905d20c7c17885eb063a2ddc5568b788c530c94606860f14ee2fe45fe862505bd0b265fb8bfd05920b7a312cbe101862f8a311ce1d0a02387a310ca811012146a0f1c1e314f518761a18349050d186e06580c9050d186653e81bf031e0be2258ca770cd612c230bc911164a245a244c48915091276031802f0939048e0918a788a872a242a18aeb0a8117ae2f58b8a864b0c9460b45dd8bba3bea30ac5dd1df1183e1928c1885d30ba45db45c98b922f1a2ffcdcb074637320fcc29b077e07e22fdce1d11da387a2fcc731023d17de04f85f5929629e22f9c92f0a12244c43682888be30ddc08783788bdf34f41608d3a8bdb342c6738cee8a8f29dc07b8abf01e914ee40187f2890b065427b43b186fe2aac1bd432b814e029417c43279512123c1794201840229f2190c19114f90bce2a18ae90a750bae22a891685b323a44728a9681ff29dc07f8aab01f50b5e52582d594fe09dc13942d1836a151a160ca8105a20b0453e42d1903e29e2166c1050a6d074e20088ed150505de14b865a820b05dc2428a7a8207372c1d88dcc81ab2454594891080170b442f682cd05aa0b7462a82d9064e0c8400581d305ae0bac61a8c23186e2f84179810317c62f846128c2317662ed406a870514ed040e5dd8bcf020a2f8c5f08c2518462f0c5e281030e3629e2082cbdd17962f6c5f88c05020a306a190c32117d60cac0ea8c00864f0cac0ea8327180a30740058c368bdb06f463f42d1992632442f68c8105a2320a2f6c2dd18a20e241d78355837a31f216ec3550bda0c9460e82dd064e301a2f6cc33064a305c6068c0f186230945648c22864b0b746018c0105e60b7e1698be685bb0b4c1908bec85a70c942f685ef05ba0b7c2f582d28bdf0ba45dc45ed8b922f222f5ca7d1712016c5c345e99a92001c6a545e79b0e00146c445e59b2a0d2c6cb45e39cb2253472b455f8abe2a1476689e11d9d157e53d8ecd0abe3b3a2eeca851dee28ac77a45d39e2e0b1c78c43299e3e0024790432786422fc419485c905ae2f32190c3270ba60ba419045d38b922f2a174cbb305d229dc0498bb4837b31cc0de8c7315021e1c63a41bd94f631d40de8a888b9b35ec6bc830c84d709ac53f45cb8316081410045c9978602845e241fd984630943ad8759052507e6044807e815b29f40fc80ad03f917160a0828a8b8324d44998a968b7f2a144ca8b21132d16ee2af805c8b7329fc0c6854e84eb09d453f45b780de01d412945b3814601f4129431986322a222d8ca2b150916b6205828b009e0e422d5c7a314f5169e3c38a808b4b29e439b85630b471d0c149457584ee09e413e828b076615d454a45a184460894143459f944e256c50d459d901a0a9c53d4597944e2a122cac54b0aaa2a522c7c71514ed095e55c82568b1709e40b782588aff03ec0808809008229ea2bcc5c304fa09522bac54b076a0dfa2b9c22500fd15be13c822302c609622b6c499092e0a1a2b4c393072e2ac44a98a788acf2a0c42489251126289c2a9434b86962a222b2ca8311962c84466456394f21cdc11087328abb102c1bc4553918e2a0a2a8c99115090a06471828111b1153e13c8272815f09ac13880af0a9b09ec145454985561fca29ecead137e3aba29cc40b072914de1298ab304ad14a61a585408a4b29fc2cd858904d50a3667d828d19f9148e6f988b11be914863da87b1152d147e3d987b9152d147653e839108de0e340fc80f1015a0a2a243c8a9090d146e54087830f8e1fca28cc47f14fd145e43582888a13229c43589128a0b1ba445489128a0720243f9450191f223d414944ff95a207fa27ec6e30fed13be2518a1289d708ec14444e5995e3312270ccfb04fe33f226fca4911422154268c8e3161e2372092c12514f1133e544848b098d13364678a8289972a2424584c689931da43b144c78a762a22262cedf057e3b82140c22b0501130e53c81278576049a260c12714f112fe4a58472824329e455d8120814302843658a78897b37bc70244bb9cca0adc73344b79e0212da25cca810dde1fda254c4a91e1512de2548f08896b26e44db8a968967291451f8a96896329dc40486e30e2112be522881d14d508fe53d87a3047e1e82256c6df0d3d12ae377891689533c141628f06894f1f243e382888947228c25144a594ee2024371870e8947228414444a19482291c54b449f91c22cbc46d428185020a4a142ccfb050a33f224ec1950405120653b88090901126e4ee8a8489132124513899084c7098c5414487914e0a22242c775150902860508a7e89070b1420285fa890329dc49786ef0e1d0cde19b8331050d11fe53e819505f10ce619f833884b7236412d88de88fb0654278447b94fe062413a44798f561ec4229447590aa2362239c8e11646237a238ca49111a2362237c1fd14f911b64b4896b051111ae3898a7688bf177453f445391ce114a22ac927123e2a5a1e3c3c5078e0a1a131c2631196114e4758292889f1c5c53b43398672) (ReplayFast.packedGroup 6 0x26f414946f1836a29ec2d385028dd312442458a851452285234aca7d0d4611fa2bdc57b0d29025604a82db85b629da370c2c10cb1049653d8209007e049227fca7d09fe11ba36fc5bd0d2b1a5450a46dd8676031c34846a3856a0af454a469f90361ffc33f469d806a031c0d986488d372a0c2de808907d908be118822f050d1a661608324892b1254249828683c3078456a81e28d2f0814104828a8d030214340469594562a12348c037038219221a6c34d069e0a1a347c09115051a364b1896505111a2e495844d150518466fc8e128c1b37e470645eb9ba2379a18fc31f1b7517a66d38dba8bcb369c6e045dd8bd217922e9cd011a2917366808d1a8b933354675456199aa33c21afc35f198906f60de8ca08abf321c650453b837a326a256cc87193511a61e8869f1c490f461e8869d1c1d0f461e8869b1bf50f461b886991bd10dc61b886971ba50dc618f86951b790c7e234831f06e20f446b644698b9a36a218fc38b063e1a44696438b87161a3c68b438b87161a34681438b87161a2c676438b871617ac66b438b86be174c663435f866e0e2c6584337837a0d7c64e42ef8536004c20a82ee837b0cb40de8c8880632a040da81c30a7629ea007c00f001a0a5c02a83370061119623184648587228c353829b0f8a1b2425641838586060a233c46908cd14b62b0852c86031584180417f8ac205fa295c6110a551036308840c85fb183417e42d385a61a8a178c2d318260bc42e48c2a865b0b4c196855f1829131626285dc8bc7178c2ee46db9d563af236ccea91d791b5e7558eba8dab3aa475d46d39d023a5a368ce811d291b3e72183d68d9b386c71846cb9c3238c2361ce1b1c5d1b0670c8e2e8d7f37bc70346bd9be2381235dcdc71bb91ae66e48ddc8d6f37246ef46b5875636ca2f3c5e71b650c3e690830e8d67348c18746939a461a4a358ccf71a191ab667c8d0e8d573334670400b801632f2352c00b19751a8e609832c85a71a8c1698be88d472f945ff43299e1e0ca21d7cf0d06510e267878f1286ab3c3478942c98592329218ec2c91945002e164800b194d0b7618e8c8a85931a8c1aa83af07120b2416e8c528d470c7464746a1863a3232194cf11065112a678184a88bbb3bc42ee46159dda1852262cecb0989178e76484c487b33b141ec43d79caa0f5a1e9ce5307a512ee72884bb0bc6397a25dc4bb1cd91a7e705869d9bee1a6e6f286999b9e1a5e6dc86958b9a36921d5cd750755179e6bb83aa874b35cc1d243879ade0e1a2f2cd6b06e117361e885e50bce35a42e68d7c8bcf179c6c545e58bca3662187cd37061d1a4e69c830e86a334d41a845ef9a660d42191cd2f064517a6695831e87a31a441e885e91a5217bc69f45e98bd23532348cd130d1f33fc346cce90d17334c2f5ccc30ba732b41c5cc9906bf06f4642432d98520bc20dec5c9037a0e2c1af8c4b184e0cb20dec1bd18ed1726608855f97ca2fea174cb7905d10f7e5bb82e886530f7c19485d31e390ca61948f2487bf0f7c2af85d31e35157e1948f22898b131476e855f1da913162628ee687b30f6476d855f1da50f662628ee487af0f5c2f18e6287af12ec73843d387a6178c73043d3897639ba1d5c3ab07a617346c243d38bce364a1d5c5e51b410e961d283ab0b9a360a1d5c5e71b210e962f28d9e870f0e1c1d285cd1b010e962f38d8e870f17946ce437186e20e1c2e68d7e870f179c6c643718bca366a187c30f06e217bc6a343718bd235521a8c3d906a217bc6a243518bd2354a191c3d7064617bc6a143238bd2354218fc3d3063e17bc6a0431f8bd2353a18ec31d07560b246278386863b06f463d42f185e20e941b8835118990bc60de8c7885d30c8c2e482e9063e0bc418e85ea8cdb19b40218a768d13392472386891c8e1134724468992562a0a231c95308c629e22bac27b0ae902be0578a7e89fb0b0427e45738536027c2b9415f853a06fc0c7815e8d0f0a6c352869e80ff0a6c042807e8d0b0a6c05e809f00fd1a0e5148a8484af09e40b782570b15132614e84c88d030a6c2b9454f94fe06242a746279492292c23e8a7e895f00242574313800a0c4a30fca2912c62852302c2f315110b1e004845b0c0a189a0f3ca770e222c3422741e588760b1c2aa86010c3d049653d81e51596079a090c121024919fe3fa8a8081770ab405d467d8f5229ea1f6c3ed150519ee000883a8ceb264c54242c5858a2962339c00510d119c6163861e81f703ec53b466f8e1e29da32dc71114ed19663fb8a808caf1fcc5404655855a1b72329c8c915050b8600082e08ca3232c541464f856e2562326c29d02bd0fae1f58a8287df0fbc54143f187e22a0a1fac3f5150511de15b847687e70fcc541464b853601fa07ac0f514ed03de07b8a7681f303e453b40fd81fa29da324c297006107fe0ff8a7c865f001419741b1856206c22b5c2bf0ad507ee0fd8a7c8c8f079453d4071800601c20f0c1e114f519162a08a888a7f14fc54442cf853a1d8a137c26f14fd09c61388a7e84db09b453f4007800e0b3a139c27314fd15162a28a888c8726545424641932e2a1231fc7a514f518f63cf8a7a8c771e9c53d46398f4229ea31bc999150918d61638a628c67002453546318ff22a02317c98f1509047e08f8a78823b047453c462d8e7229e2315c29b0d3d18a639e8a788c4b))) (q (ReplayFast.packedGroup 6 0x15dc2c685830b26164429a85330a5219342ac8a7b1502058c06886ef0e061bec38086ff14f2035c54086fb14f21bbc53b8703025e0a8407f40d7853a29dc0828a8513c21a9422583e107da0ffc1b5875881a3193444d816314f6035c0688a8481af226c32680d714fa18f4100832b005a0a2c1ff83f90b29035e53c80d7080a05e40be84f7104209ba06bc1650b2a054c1fc828b14fa01441c840d19502034439382c10c9a058c16b80d712b620c206bca81143a1c9c51482c10402036c06b825481a31efc53f82d504ee034412a4821814212fa406c049005207fa37cc80d101203d401e8a7682cb05640b28a948c7b0aec53f4529814a29fc0af8a7c87c329dc2a58595089620441fc80fd07bb00f414542f7950a0a2434686f8830b061453e4217814a057c53f40958a521564294853507ba0f8454085fd0c0616342c98a7b0f16085c5408a7b012a024424042178a962a144f0809114ee208410b8a7b14fe0bdc0c78a7c85ef2a0453f8a11140a283c3e486070f16024453b86ef0b1a160c2c9864d020a09042a8826f04e60b0455d835314f21c7c123894b05ed085e25c82c114fa085c0c78a7e842f29f453d864d04020be4082802d051604f41ff83f906ea2a5433682170c7920c653e82c10642064410084f1005a03cc145482f809a20b615d82f890471bec53c4529812a181c540858d104620b454081b9012229dc377892f113614a4489482d94f60244240ca770cd61202415c95b1053292450e46518dde1bec3288a76904f1fe453f4825805a0802411c58d0b260cd41ee83e106fe017409e828b104329fc0b1815f14f9207e04783f080e70c44039811c8dfb1c0424340c381861bf453c46f58dea1cd240bc5e11136285a2d1c7410b451c562ac8714902b094405a825490270bb41bf4811825e04c454a418782c6061c326480783aa0cb43bf8c0c86eb0dd4574837c8f2729f40c5820503fd1df6541877d0ca51cf65428ed71d4e1b6c3e9873c8d9f3b5c39e46898d121b3a25dc68909751a861ef86a08bbb1d342ee43878e9a0e1a1d2c74d07491ad63a686b4863b0f7c18e42dd87be0b720dec2e907be06f2164c3df05910c7e17483df0e9a0c7a1e8c2e90e9a0f7c1e8437185d20f7c3a683711bcd14ee17483df0a750e2e1ef82e907150cde1ef82e9066d0cb61ef82e9065907561ef82e903a91aae00586aa8bc73b5c2f144c59dae13121ecced707b11b4e3c986d28da31e4c36843d38d120f4a1ebc6891c8a0f5a3fec7931cf91bae3c98e7e8dcf1b9c37582888ff724f431a47f9832619323fbca77087a00ea3fac19504e51fce2708d088fe31ee423b8a948323064417c47ed94f619f458b85aa8fcb2a240e084c68d270c3447145e7874200f41be43518e9a1a243c98ed714fe339c27085c91a0a173468f83510d260e942f38daf0d76370c25e8dd90d8237b43678e010da2385436a8e2b0bc638fc25483d30f1e39fc25b8e910c2a3a9475b83d88fc330943a48c228fbf04143b982588fbb050c0a085948fb7256c38286408fb31a34144884313351f56149885105011a9634686a505111f4e75b8eb90a7a3a6c75047d1908e0a4a3e7cead0f023aba1afc2e907be325c1af46ed92521bb448947cd8d1610f448c47cb8f720de23e0c2a301ed1ee61ce839f15291ece13d82790b5a1ec62058307072d154e04880930aa51ebe4368925122503e653b80f9156603f232ec6770cba05da3d5ca890ab206d432247a99d5e25b47568eaf12e21e040f9863e8f4f022c13d82588f4b2a041a986310dee129a3d1c5ff1bb11e862ff8dd48f3f12a430a84b70f1d1e2e404809114ed1a965428a2710861542005c3df0d4a1e7c64a87970f16002a3cfc31d00151e5e1068c808f272a2473984911ce90f7e623810518910ba63c982e90cda0f7a3c9ca7b07be0114174478f9e2a0ca23c5c2dd0591012e02580330c911e1e6db8dbe8f03274c4e882928eff30940998c228df321042a842698dea1be4144424d84d209344714035806a19220f4c62d03d218923a2c7450e8e2a5a3becb0d09991dee18482e08ef300e432443a7874e0a2a3bbc5d715291dd62ed85a88103026c04042f19952086c65542d3992e12b20eac2d303aa0bc23b8cdd50edb36ac6df476799521ebc655403b81f600ec07b420d99520834655476588a6134423988530d8e0a4a3b1c8eb0d8e237a3b0ce8d1d4119460968a78845708ac10f86508ebf027405d475d809a07ea3acc44101f91d4e471822b11b1052e6128c23028b05140a5828a8ea308642b5464b9c2a38aa040c0810c951d366b282f51acd1a7602b869c86170c2c17041ef8c7207bc31d474b9d221cfe7528eb683a7074c145473d8bc60f64254861506aa12dc1d7473b99b233ba39cc7b70c791a9e353862a8487154412186368cbf197c0bb473794f21d04363862c8e6b1b2431540c7818a031c14342f586360bd454147338ab201041bb472d84de2b44138464794f617c434b86468e5306d4263414f829e053454a4727864a2c6c32c46638cc605da392c1b9050d1c7e3c2878305111c6e33281768e330b0405086248e2f064432645bb80ba16ec38ac9e114f513263c184c88e271bec53b89290d5e1d04404846a84cf190413385508e2325744af82888e1f210433d470d8092017c07e4707850e16840af47059376) (q (ReplayFast.packedGroup 6 0x254281844d053a181c054848708120294226829d0c0e02a42438095150215dc2c185930b2220ec0c28a8502c2210c42484a705121c9c160826b014218ac45e89130696102c430440994f605ac542867510921564204868b066a1cca281ca8307ea2ad41f7422b845619340df8a7c830b2a042bb858d0b2610340c285031006058c32b85a70c99140e41f8a7e881b1efc206444d812a15dc2c8831b144e2a12054c0950aee16342c880a9140a11340548a271509113618d8a77038e06bc1198a7b0ab2217c19a864486372a0c225809107e108ce540871f0a0502a6540858d0b2602a43df88390dda29ea054c1c7035e02543038a810bfa180c2c185930b2215dc2c6859d012a181c2bb858d0b2616445088a7f046602a4048870f063629ea054ca7f107e2a0c3d78335081621840544233866a1ecc53b81c7035e2a0438f88090cc20d4c413892903ce245c33782330e4229e442581670899212e2318a771502202419a8a8502c21fb442381f305260ac420583f714f9209e04b83f505ea05823d9ca7b03721564322459d8dda29ec393871f0cae16743d98a810e4e0b04052824104e51ece41381bf14f916763d988930f5e202453b859d0582094412a80a514fe0b5413e87b9066a2182204c9130696102241dca8308960fd241cc1c7035e212c54047b3901229dc541878b06351bb60dc8167104d19060af8a7c889b057c53e43f780b20e4204bca83089a2b8c337809707dd0c6e22583f707e20c6c0b0c85d15090566231894b0f6629e2054c15f14f902563038a810aee16342c98095107602a40ac8161141e1efc50284a714fe20e43038a81012a2a0c44980a902c2129c5028a0f02b21634376834b10c6029c0828a850c821c54322486394fe16342c9815f14f920e653b883f1506224c3d783350816218441c85350ff120e65418335107e102c4498839051600f41bd855d06361a2c47684cc90c3041454286750c820c6c38a83b082c3164c2c6816110c206fc53e48618456193242fc1bf14f9215e53c852994fa14a4418ca7d00a20e44031846e905f013c09045bb950a289c4ad885c881b20fc53f416182b220ec04a8a830c0e16342c188570d1624a4492816114ee2a0c5428a27081a20bc0b18a83150a289c2068a810e4e029c14585bb063621744ad883082c329ec53b81610ab201042ae4857950a2a0c51380a51126215c4ad8a491439215e48b846312260d2c27b8151016e085a417c335107116ee19a805c881b2a043938a85020a029c4f0864112b6058c418440982c20104205837a85b720240b38a7a842f252c2d68a7882b30254541889302b2280454282db012a164c2c6821708120564540883b141e164c2c1858d042e2a144ad80a70e4e058c418440994f615642048119150624944948a770d16058c145803d0ab9102604a8a83124a2a140ac895b0b26163410b80a5066a103216dc96f0811085e42781bf14f905662c68593042e0cd40ac80a50b1a164c53e815f14fd085e10b816714f5085e53d81b90c9a085c53e409381260b6a0f1ca7b0ab2078a2b1c78100060a2a115c21714f905662c6859302b219340df8a7c82b30564054883b0c0e02542c1859314922a0c4498a8102ce058c5428a27143a1f24253871f1506224c3d78a85137226dc47681051502158c5408a8311262a1451389b9136e041400187050b76244c48b84cd045615940eb81dd08c625fc119840b0c720e443f1804f0c51158e145811901e604f4417868b12520dfc1be8a770e2a010c31c863f0fc615a41cb839312222ac40ee85630a0e07cc382484b90061c7c32b482f8ad2245a2ddc68b125229dc01e85631066090411e85468ac7224c5408a790d3e11544a7881d122207742b143dd8f7e28b450e4179905e29f20acca85012a2a0c449858d0b06164c0ac831b10921034326853509e213dc07985150516000c02e87810d1623ec2b286af0816212c53b41599506289c44988570812058c54188ed150624944948a770d16289c00b84f7020a05440bc828b0aa200f438a85bb06f20bec0ac83dd05fd215e32681bf14f9212e01e837a881b20ec30380951506224c2c6858302c613c4079828b081a1a2c49485e714ed103648b84630b5a17d2204ca8311da13321eec40d081102a604a8a830b1a160c2c98a8510ae0f7405480a71095217633a8b170c6d0f7642e886b06962a0c5138843038e0724449829d020a1a9438a816307b921763268a7f031e29f21eeca8311da1df42668a770d1620e41ee485b8c8a1c542a88105109d215e42181c703921a34449829d0cf6215c054816490af215c08281c703921a9438a83350a81215e3268320909f0c8432641e38082078a426c03d0ab9212e2c685930c9a06fc53e43dd87ba157619a855c907f058c13c8536907702542c6858315021c0414e86ff05122a14346883b032629fa41dca831086224c47681651076240433d483b9506210c51384cc9073046409e83b0906f215433d40db9452287204ac0950b1a036a381c6ef0e06194416b40db866a036a41ac96307c1059642a8164906729fc1398abb04dd208602c8a788eb329f40ff8aaf04011c3e0b382a304a114ce377892f122514a602c851c87c321ac38742d794ee00f422580fc82cb215c27840db94fa06fc32240d78b4e1912068c2ab04a1025604a85fd0c06) (ReplayFast.packedGroup 6 0x29da28ec8310a3921c653b812d012e03f23edc7db15091a963528a8487bb224c1ee48178bb6205a437c7bf0c3d21a653f85e10fe921662d384ca8e531ca4544469f8d3e2a02348c33f0d2112162ed848485df003417745cf8b62173a25cc34310b100d602980348927124c25c46f5913a1bd241ac8a710691676247859c8e4f1c9c540486781e204fc27942fb85ea0bea2afc6a10abd219649486e5122d048e53c809d0245218e5248a1a90c328b450b485f891a2176247828690b71efc50a4859891a1dea42bce3f07a5213e2f08a1a887f10fc144824911c51dae53b803701f90b3e3b582ce90971ee41bf440f88ba10ba165c929081d030e06182cb14ed20ee34486d0806b02fc0d98034880f101c2fd8a8280b7016c53e483994f2048c55884c0905301bc03a825481ff29dc04580fe904f389c412c7fd1c7612ea3a4c02100320d4c16080af013a29fa396c021003229fc2a6809d0e5904e609c874914f1201e3968a7e8fa701f405182548b1f039c143407980f2020c12a446b94ee11ac582858e848b0914149468f8042007c00c854d0d1d1936050864c880f38742038e1e8f1f008400f8c251846052c09c8a770fc229e2013c027050d1b6e5428e831d1a3a9c36d85e309521e3c25b86150fa60f6238ac0790e291f6651b86348ebf0d4c16082708a6714cc28bc86d0a2d1d2e3d58a7c8e2b020c12946fd827a0a2a376ccef1a091b1653b8bf9100d1aa6375874a8b97172c53e428d92362c4c4884285851a0a1454a468f88821d7a2a6c2790a990c6e3dc831a8c9b02ec13d8a7e877b0ef42de85a88b3f13c408484f68b1b2a143b785508acf226444e828889730f04237c2e706621dea190c12f02620b7c22042db8df6085e44d894b0c2d064e524859e8323118c44d8616830b0dec5718378815314d423740a788da20a204bc0bd017e0a1a04aca851136160c2c68321012a283c0c240958b22164c2c1858d0aee181c5408095012e06440c9832109720b6c10b8105014e0b6c05483350aa21c543224217814a029c19a84f7016e144c145856705ea179c345891708c6085a2b3c33510b512e625c8335014a20cc05a840b14fa29fc15d805904d60e441c9889b14920284231885911b112e625c88931506112c04883f0897326fc59884b914f11426345891689732a0437d8335020a029c16d8a491296287448b840d0d16102c0b38a7b0c8a27842a882f50a06179c455828b065e216426844098dd63a42190c5930b1a29f40af8a7e846b29ec0dc81e28327064404a85770b22064c11a82db02ce04145428a7b13ba154424484b8846b16342c986a8832716442c1858d0aee181c5408095012e06440c983210a1228345048409053a21b414486ed014a2a144ad84f7016e144c278828b061a000c3c086c511ba08d431544098642181c50685910aee02540c884091225142619085910aee181c04a819108121422190ca810dfe0a74380828910d616442c1858d0aee025405486fd0642258c54243218cf605941904193941e284453f84090ace1c0405484a710d619ec0b281928813249434784088acf1424489886d094d12e617a8502889302442b3431b8a961654408844908b211da16dca270635064604b80950c0e15dc2c685830b2616443268191140a2a1441380a7020a059c53d82db13c2209216dc16714f62a0453b82db014e1bbc2a887d90971209e2c6859314fe057c53e48258b1a0cd432247d98f0a1ece33086388e2f2b8c1f8422b8d5e0a4a0c8ca85032229f40af8a7e83232a0453b86ef10be029416d8659058206445018a2702c61c5c115868b07e209041394717858229f453b86ef05161ecc255891308c60d2c28e8059129629e20c8c64d0e2e1f645408a770dde0b6c32c82c1014a217c0c847d982c60a2a115c6ef0956244c231822a8f672a0c34582ed07e9064653e882503211c5e052851309ee226c5248a1c8c9b2a0453b86ef141e193442f80a505b619645428a7d0582256c0c884f70402144c05b802d0515193642f864c8e1f1c0437f82888c9b0c8432646ed8b1a164c354ca7d02be29fa33ac11d157e047a320c0a111b116760df871688131a2c49283f086572a04380883882d704143174097812e283c2c6858302d6061654081850e021bfc3468a84830b06144ad8a84830b02940538a8109ee13c405b81090516061439382c1104a0caa0c2c16714f505ae0b581bf14f905ae2c68593109d025e2c88583012a2a0414e80970dfa1c0437f858d0aee02a43778a77030a05ac18d41858b26163453f815f14f905ae14e8289014e02940b2867b069619145428105144e1c543ec40a98e020a7437f82890dde29dc17a850310862a1204bc0950c0e15dc2c685930b2202a40b5809710be12e4204409782d602542bb858d0b06164c2c881850b3a2a0453b82db014a058450287270cae0b045428a27020a190c3ca809707e20904139459d82ce29ea25cca8114ee0b6c14e848705ea2a1425c82f5012616741f744b9866a190453b8a811252210c48b84b908d519061fa868b1226245c23582470973129c25c459d8d52210c14444b988c612e4160872110ad113634583f4881329f40af8a7e830b190453f416b889a061420482f502d629ec0b044098b1a164c42781bf14f908ae1a5883082d705ac33a41858b1a164c11585910aee)))) (q (q (ReplayFast.packedGroup 6 0x1a4e3c4630846246a4e2c39b065d270e153825893832b6c13649bb84a62b2c12a49b58142201a32ac6af0ca9250e27285c88bd7250c2f549b39b5a36fa4d8c5c9128126be6ea89871bf91e863d08986935b384441343239a320c8a4d5c8570daa10244cecea51d6e0f643cf437d866610ec3dc837c90970ccc42547718ee2261a1c5c38b0bb91cfe36a84090e7e1b3a4cdcead0e323aba4ccc053017e1a42228c2b90621003e01b800e874f0aa422883a6863f0c7c2ff85ea8bd317a42f546758cea29e242dca2d10b5265e2208120932b14843d682929327027414549918cce1d0c0f3498f84fa09dc21d805c931b1d140f348c384f6230a4c5c2c104e526262d181e68ee336dc6d185ff0ee1256635188cd04e9229e44688a68f4336dc6d68dbf0f41255613b8274845703ac115492382ce1fe247dc5e10bb6286a314cb0f0c51230e04e8274913f0ab414940478066011a30acdff1c21055621d8a9506fe055421744b78c2a12da432c88912962192354c89f12b21aa239ec95910e61cf447d42e9913e255449182e88db7256436d4351913e25641a8435f92aa248c1af46cf92b21b3a2f5c89f0bd51afe44f86be897b227c25e41bd924606f218fc92312aa0c7a1e8c89f12aa248c46183d08a77248c29d438b924625541c5433792460cda0eac92303a913964aa84e48d572554355400b92aa002c6668ce28953256425444b792b212da4c3c89f1bd526164aa8cca930725546644981913e37b202ec37f00ba04fc2a64047808e1922425c43b109525fe04e811e92fb00e4035497b887a1cca1b8c955113e248c6db83708f3f2564262879e92ef1384672471992120ab43c0418d94fe063453f82790b721c641374975921a25be5138091150525b648484f28cbf19dc32f45cd8b9a0c8a4b3ca2910b50b8e145840b05c60df24b0c151019e0a2a04cc09900c21bf246ac84911a9256677e82ab1dfd227e6f0889f1bc5255e160865892ab32fc1148cc092a72a242ac85448fe729fc6738cf30fe508a61148a7e92a30a9c1a9403f807e15724a6c0d10cfd242e4858903099925262048ea4928f2a144dd86368e4b06ec392493b84ae24ea4a1c5e91283174c2ee493f80660612022c66d008a29ea49ec3350f720e5a49dc54d0516023c12c493599a2138466c86ec91bb248c53c8c0f0efe0cda46dc8dd165a236a499c55b0a7d24c614485670cf524b619a838c8d8b153413a432d92460cb4362492397c2030c5f148fd99b633bc47e49218ffa370a3dec7bb0f7a0a22148c40b05221ee2196c32d03aa1f8460748d595062494266474d8ab214fa283c811029e141a329c0930122194a25dc45311aa235c0f44469837e07041e3443b886210ea1efc3231a0a346205cc0b9051501f61f6807d07e90ba646184bb07be1d3417484691c790c8e46183228bbb230c2ee45ef918617ba359c8c30d650c3e461830e863f230c18f437191860dc248cc6e5125e247248ac5b11435032e2258a8280d7032c029864880cf019c035826a9227016c17c46bd94ee24dc335866e8d5336ac6e287a30d6e37b435e8e010d82385441d8e2b0daa215c35486ce8f4737143d1490f9136284a486c5b114520942484c5130a2a0a2a248c4911511241e2ad85be8f6f32a43db8caa91fb138468248fb9d063a322dac55b0c5d158e28a8562848b07bc122863a843f23ac10f88e0874f16d433841039b96373408183a6914f289c41544cf9512229c56b84ce8cfb19f4584863a91e31ffc4058a96919f2334166487b8d16249439940a7814e29f2115c22b15051ebe0eb87ec8d1f001414945638a26158a2bec08b020114e638087ae878302841374263894e20aa115c22b04c503b6045868e81d72a0c473887a814f29fc544859101da03ac2a280e7002e00441e383c11506000444f859b0afa16240538a85144e156c23e8a811492256c26383dd119e118c4a5853914f1233e165891714ee065427d89bf0b7e18dc16688ab04f609e446f840b0142233c1c948ef88160e4a469c19509e1233e0fb826a814f2a0437f8701094e11f40538a271509233613e82771529232e04e88388a7329fc15d80590e5a153c29c48c994fe09e40c688328f8b0e5c55883928f871f0c3e28288918f01641c640ff94ee04ac07f48c58a9a0b32461cd27054e3492164c2c9192e327a45ec62f11772cc42a847558b62289c1f8474f8e9e1d5414940d384a2034c12948b98dc629e23fcc223091e1fe245bc0910546094456d824e916b03bc07983f29167054409b83f288fb176c23e48a78916151244bc09705dd1bce37986f70511225602c845d0719224610582071529223e46c8b2711b520a6145854d011e01e603c87d3105202ea015c02b00be07ea445cc830abe29ec6598cb5041a32542564883914211d2440c5fb1c4d21fe5138a8490f7211c3be46798cf20e323edc679072110ee21d8a948fa32a1451387050fb616ec3b787d090ef226c4a589108f972a0c1f98ab907e91ab63568ce719e51bae5428a290aa11b4e492889312391b462ca87ca8d131a2436943d787ae1b4a1c3c3d70da10c8e1918386863b0c7465b42c9859232e2369c6eb0da521ce3758e92875712ec7118e3c874b0e943a683ab1b6920661d28db08ffb0e946d744bb89761ff21e9ce4107a50aae2f08a7e854f0a9c53d82ab1032) (q (ReplayFast.packedGroup 6 0x15c653b8929122e118c1fb83570a89149653f82270a9e176a1e5c9e10a890bfe53c805908820a2c2058311007a208420982cb0d1603e2036c0ef021e1f1201dc00903a229e431e8893066a164c2c185910e5a153c04a803b14fe0cd453c8a251332102c143806581ba1f1201dca77125212ac231840b07ed002619a80090b22115400485890b360f6c07081d111261bec53f803b03a20bfa01dc485032a04dc432894b122e1a2c17d82fd079e0f2c034806d00ca201c292854d0582254401d44558b4e131a140c7e505c6131a004c1d111261bec19a82f50012160c2bb859314fe11540e8800914fe164c2c18893066a0bfc06b835710420a0222ac48508fa04dc186886505b6252c53b89170d162a1451384551636169c06b855b03ea1b845078a0b0f7e05842a88763059a09ec2b14455929629fc0ca85930b06224c22a827b100e14ac1394455950a289c4a585930b06224c1928a0f141611540b041f594fe065413981f508fd14ae05086991416236222ac7630ac50c9653f86990a9e0a2c028803d08fe14d42ae42ff950a0bd42dd89b71372256c51386fb11261a7c1928a0b05fe11544a7881d0c66268a259c79d0f36154217fc9b713721bec48b8945129e12d447885708013074444986fb066a0bd43f284c70a8a06fc2d38a7f0d3e089c5428a2700122a142d382f50b761702004c48508fa176c3ba813702ea057418680dd07ce0a1c17d886512960bfc53b89170a56021448f89270c6a273c4e68a9709420024349876311b223b425985628c6b29fc11381610a4e283c34c854e89671f7432643258df61a7c4498657064a2874405881d0966251417545c18df626dc4dc869f1126252c17584af134507d6028854c83a3122c0fa8a770dde20243038345098e15142d386f10cfe283c50282c114fe17042ad8a770dde202417a871313221f4454281d10c6d170653c845d00b20cf406e8894867b29e40e081bf050e186c19e41d18f0212120e7ca85039e07443b782450c5d0b8e0df828683eb122c3038345098e15140df846905c60d142e086070a8a0d5c410843d098e11a41b5855b037e2a1451382f50b76256c52489bd0aa20f740fa842f018e03741cb457193b618d2171ca7f044e10f43038345090a11f42ed81950eea05d406e82d5018e10bc22d84570b2907d60828a7f044e10f41a2860708d2103c53c85550a961ed4446845b08ae23343b282cd000616bc2b885950d460a8416a854f0f4e1f7c0fa82e3010a29fc30c828693530a8412c47b580ae1b722e0c48b068a181c1b6854489f7083c10a828a85032a140ca82f5149216ec4df89a9137a13ec238828101de0284001854d100d08763da852103e6087416c85c094ab1efc401863094a729e409581228c63195c58a863094a31bbc32b4a4f9a0a17ba4d5cdd91b561afc1c486c1145e26aa51cc7fd1471237653b8bf911b91a2642b868893ef376435f41e394f60a8c0f146b580b60e421e2ce83130a3854365883b0d690e266db85ff13ed0d061a083c486530e2419444c1888213024c0ce2b1bfa0e1c70886d5130127962ac804113c9292e71383d292a70cec4a9440f8182103a522c8191b8528fe71483d28d0b089c24c856d078e2892118c2310d090f8638883e10511248e30d840e91a31abc47588d0837306e4491497b8e021bfc3878711108620da1d7c33b12f503fe06186fb01fe29e21aac355075d0cce199840e82b7056c54a4a3b83aa12b251ccdc3146b37644c24a319c1218324becdc31bb21afc360897c93f316f4048825493e330940a78c2293031b3c71389f91d6d25f66df8985130e38544f84897809e01c23c3ce171c5517062e0864e876f1e1c4c343b391d62382148c8cd076e0eca147c291051e1ee2222ca7f0576111235acdfd12f90f161e2877a8d67004c00a8896874b1acc1d244a98d661ad2187c30f0d690e26254838886ab12a41aa46bf93021afa517c9811c0526164c08e00863b0c744c242c9859226122f7cd1f0bdd260e65a89828637155418d42639136098a2bfc2a70afd26464c88a769043118c4a588210721064622e8190881b08a4206457b892215ea157c2a7055d003e05f800e92af030c4ab417b820a05ea4b0c0a312c123f647e8a7e88a329e44088451152920be53c812d105d28b604f8286945708b40428250944b0214342474f984a308c3a7814a935738544bf4939860a0b8219ec09f023906ce19e81b28ae702242b947d992721f624bece2b1c22279a0d9c1b312f925fe41d8e2b135504e653c813912fd2886135807504e5284668285cc87670ecc2a64a0d9c123842500c4530e0a28041494629894e229a1cac40b05160c141ca45a594f2168c31485a48c2b27f430a4a0389ca15822b2c92b08961592500c853108e19ca445c88b1305279621e83808277309409d8c228bbb309461189e50295174e2e985dc8e9f00143a7499d8daa26724ffc8731d49174e4a185d293fb368c6db85ff0bd127e675283d30811278e6418a7b14fa325c10689e293ef36fc4c349f58b2615dc12849f3902203e216aca7f056a0b524f8ce2b1bfa215c70883d7104e1cf24f7cd1d0bdd27b675689091d5d0636464818c80c7018c37e49eb9966260a4f4c39b1025279e42b8e270812209436d49879baa261a4f2c2b10e9d0ece1d988cc93c712b427249df856a) (ReplayFast.packedGroup 6 0xb8c3838645020a156c2da89f3139a23c2181c07f100e09ac38382410a9a08f41608a5d0fed06b66888cd10d5613842fd8e091dd213647568ebf0f56320467382dd0d620b241878cdd19e634244f787fd0d7212f4360883b0daa178c19484b707b23adc752840910ae38ac70a89851bb236dc6e1417f863205fc1ce839682ff2a14004888d144e189c50d8963142e1f1c37987c90d1a1eac53f819509e2175c52f81a501c218043da8a730632299c127843d05ea252c49e876302fe0d5c2cb8059073105fe0d58645037e0b8c0bf808507ce0b1a0d2c0e10c0200244468a7f0f6a2a145138a730632299c127819505ea000400b80dd05ce189c52f84f1142e175c4a587ab094e1d8c0bf839d072d05fe4a586fb127a06ac13b82a10306028412d817f0116154c52d890305621974149417f893609642e880b702fe05ea0c1c2b512a9038618c80e1018a2512070c009111a29fc3da8a85144e29cc18c8a67049e10f421780e107b60bec17e83cf0792004c14d808500d229fc53382fb06021744181818300121bec4a58a8507960b441b4819505ea06b41868633034a069c2e781a9100e09ac13c82c102f62532319ca85144e065441c84f705aa201c317879a835b299c0ca87b3073a18141cc805103ee1b120d4c39d035a069c0d281a9144e223415588fb0d261a342a288ed0fb61fc43ee850702920a2c16086328f3709ec13c879a8633109453f8d1108ba30340ea845b08ae002444687b5150a289c539843d08460c622cbc2f50a6a156c1b5854b0b2a233435182751226028412d86250c1e1f8c0a681cf0b4603e218cc3691b46334435586a105923374356830f08c600245428a2714fe06542ff82f505a20f2c64082d319b233d42f689ef0ffa1ae418c8a850796289c74181951d3622342fd8e091dd20374173862714be13c46f98a1b0ec6175c25e8ebf0a8a1654360836b19ce0a8449a8597064636ac3d189851c2a38ac1c386d50d9e3adc752840907a6389c70883891bf90c663d9830d107213dc16a83190c5f15542a585950a1623340ba82cd0c5d20e60ca85d70556223c2a280a10aaa152c4ac47b387960b440048a27032a223431384f1142e286c2eb854505021f242ca836b010a1a3413b82a10eca03dc3ef87b28b2f3abc3e789710ac607bc04587dd101203d224dc5cf058d0da653f8009111a0db41ad859705b61ed41b4849101c6123c24d8a85050e122414d87690da5165e53c899904ca20e449288210322246c38086ff0a2e1f1c53184910b2e2852531c64514c62a12132ca79057601640ca80c108ba19d40e88399013e037417182870406123c06680b309ee09940af4a61861a23821b7c14905150da6542800905b60dbc1b4836d14c21f1c3e486d294c3289c4468a1714ea189c32280c514c119de0e782930b5619dc0f9860e951706540b088fb09ee0b54285c5110a162a52543c2e30c8929d6513888d0c62285c3b286270c8a02145304a738452168450b80dd0c4d1b4e37d894b0da5148647284530cd21482538c90914df03bc2794a6d88c6117425546d38a2e1b4a430c7bf10c129a6534864494d70b8c32242118422083e1078a9492ff0c8c6d587a31b8a261435b8e150d7e1b344bf4a69813e0b8a0c9c88d0325299e09b80ef14bd299649b888d150a1224513876f11a20a4a43fca1510fd298e4468a27142a285c34686270536298606e82e2858f2a5446682a104a9093e2ef82bd058d0366611814b01b209e405b824e94bf065427a4a5d90121b8c33f48bb950a19142ad88bb0b69296e145840b00a20e6252cc0c7087a10ba453c7bf114d295e15d847e946f252c37d861685c707041714759816203343ac42999006034214ac299052a0a2a0b9c16d02e606c241cc35b07ed0ae653c8811152a0ae441c49a782d2143c22849a194f229fc40384c3025a15323ffc2d30f2e27aa17fca790576019417f4263851e098c3dc47e993ae2a5a3f3cebf07b118ce2a6847a899326dc3ff87e70fd213244d389a111c618cc16c49f391ce23ac54281ef0c760914229862f0f5a28dc16c49cf842607ea4e3c9db152d148629085aa845b08b403f49b994ee0dac2a589f287c31c0437f83e093472a143b789bd0c850ede1c18dcb076d01e604580788feb1fd419149978542098a4a7c65d051125162a2828106ae03741cb48cb82321532441c55b0aa11fd649a8c8105a51f463b789068f3b016c02c86248e9b06d43a6479b909a15323b2c2a7101203da389c30d07251bb617e83ce8d330c34477463594fe176c0ca826a8b3729fc2ed87f48b13200c3de86568ae3089c53f456586be1722292ccd90dda0c8a168c55905a10e9e2aa83a685a7157c1698982898316542b54263841e001a004c0090915087e231851c8077249428b89c6801300ec37780c30e021bfc19a8a77001229e402c889305ea29fc15d80650a4a102c4108a85144e087c53c8a4904c6220c050806d0981087e346848508fa058409b830d1212158c220803d043e23ac2b280f883a329e44cb80ef021e0e62032ca790256232a01dc03b001229e40e88893066a15c401d800914f218f4449833500b229fc11380650e5a04ac04e80ed0bc2047c476846311c60c343e283570a8901960048a79066a01b40e8800914f20cd431e852505fe002453c8335017a1514140835700c9))) (q (ReplayFast.packedGroup 6 0xd5c0d3854b06d615542ad87ab122e1a2c2eb85df137202f40e88280834f16e413583f7021a0bfa0d0c645037e0b8c04b809f144a0f8c1e686ed05f5059642d87bf10de2594387803108fd03665428a2714f20aec02c8195111a030c38086ff00ca1a340b08a15143623ec253886909ee26840b281590ac602841d940d18012223407086fb150a3afc513886517f20cb435082c900160da46d18a7f1d3617fc77484e101a2124450d885b19ce29045238cd10d6233746db8cf31a1212a435d8db7150a289c17a81611d0621945fc832d129638cc44685fb1c12344434f89ef05d61ff44eb89cd1b8615447568dd9020a1afc360883b0daa178c19484b707b23adc752840910ae38ac70a8985145e37cc1c483e7116e1fd46d540d194aa29fc53380e1111a1bec4a589170d1621940ca81a1010a089406882bd0bbe09cc033854d00a21c340fd40d194fe068411283691b460384004886517f20cb435082c90016223437d894b150a1eac64082d319be1ab46688cd919ea17b42548a67144e245c3458927123e06542ff82f501b2234c27b8ce7126a17bc3fe86b906060da46d180e1001221945fc832d0d420b24005888d0df6252c54287ab19020b4c66f86ad19a2336467a85ed095217fc53f80d919ce24d42f787fd0d720684112819505aa13dc14d8e3301aa245c0d28a67144e249c48f82f50ab615542a5862f034e034417e8a8512961a7c30484a10c26273429681610a4e1a340ee818c85fb0a6c5428a2712961bec06a888d14361a340eb82fc81a30d5c2ad83691b460384004886517f20cb435082c90016223437d894b150a1eac64082d319be1ab46688cd919ea17b425485ff14fe339c49a85ef0ffa1ae40ca84f7034208940428a671d7e289c7418917124e247c7198e9b0bf6382477482f51a221a7c191826509422734757816102d61aa45038df30c620f9c06843038a8a344434f83231b561e8c35f83010942275c4e6816102d6281c19285490f4d0c0644686fb12963afc48b8e330bf6382477486930a460e241e24265844a1bec4a589171c663ba413240d994fe0684112808506d2368c070800910ca2fe419686a10592002c44686fb12961eac64082d319be1ab46688cd919ea17b425485ff1c66245c53384e11d7e3a0c2fd8e091dd20aac6738db7126a1aec2f787fd1b86376435f86c1107634441918dab071228bc1e28e151be6148c71583e707b6237c3498857144a028452f8409181a01fc36d80d9104a0d7c71385c91c2225044fe8dfe85fb0894042888d0df6252c3d58a67122e1a2c4328e330bf63ba42ad855506ae0dac2a5826505fa0f9c45882c70d260e5c1c9815700a203d42a682a706010bf617d82fd0c161822180c2cd0c7109966db8ebf0bfe38243028d11064636ac4be852311be1a4c050839300a207dc2a684328343002453f85ff06d2368c0708e3310ca22340d28a850f56299c51382e3050219141ab8265057a06840cf830100ae0e42180c2e314e607d2132c54b06d6156c0cd8a6700122a14513888d0df6252c48b8927123e0354432819505ea074446984f7061a0c0c14b869f0c12184c18082fb1162134447084a10d92273413243038ab6066c0048a85144e223437d894b122e249c48f82f50e0e05ac4e6869f0c1212843098693060222c417d42658d1a0582122c7dd029224220e8ca85122e1a2c2eb88fb102e258c253829703ba075c38381050c720a9c3f186090a0e184c07a830101220bea0d2cbf9065a1a84164800b19a2337435685fb1c123ba41738df31d7e1eac6408ce705a636dc3f98935095217bc35d87fd097a370c6ec83c5071236ac688832281c329fc00487b5049e0744004888d01c2124442d80e109220bd40048a85144e0584071848f018e1ed41438a7f049e10f41b48195111a16840428a1b11f60b540d286010a5e05fc434880710660b04050809b07920c3437d894b0d3e0d4c0f4862d11c2202c2bf84530eae272c25041a5911a03842488a7f032a0da421e87b5091e2a140718287018e289c2d088fb010a0bd40b0824500d2201c135817f05820dac3b281a4848b29fc68883691b46138466886ab0012223407084911c1217ec74d8195087a1ed4127848f150a3a0c0718287018e289c2d08ce70d620c3c2ff8a1b11f61d3464082dd059233746798d0913de1ff435c8ebf05aa021417a81611dd20ccc52c807f181a118c22b86fb0142026c0ea82d3126a0c8c6d587a30d7e1b041228ead09e60c341db88e1145e385471583870daa1b3c75b8ea508120f4c7138e111bfa37cc1f3830302fe21a418c825483a329e413280590576030422e8357073e0e740e881210cea04bc04f83cf150a289c4468a730a8a18043bb88c8879f038c42e43c989e604dc28a850b08ae296a18cc2c112a10c0e2aa854b0b2a233424142458a22145448485951099069637d867e82ff09ec13c855d007a29c42a640e194aa038421680e10c0200244468a7f0f6a2a145138a730632299c21e8369032a0bd40d2817f061a1bec4a584290d3e0c0c4a586fb144e093c3da843d032a22342eb82ab11f6205c2688763111e258c3d588e711da0284253807f03060b8c38387b90c8a04143ed855b0a9616d43f882450fc6141a181c4f70606028444788e11482291c47583c901360c942b18a0702c10f2647287ab150a) (q (ReplayFast.packedGroup 6 0x285a1e7c0090682222449286fb12962474140886b05360a2406843cd8ece1edc149422191d629dc494888914fe089c15686af08d608841e4c47308c62084496840b061a236c22f854e87672a143b789bd0b7d0a56239847511d2239416c828911e211e43d7428f852a0a3a1b5c0590be90da616082f88623025c1884367911228cc47488d486670aec30c412994ee1b8c5428a2710121e0c094871e864b23a45428849039e1482094c6a510861dbc3c8816102fe0bac0f340e581ca04a218cce1513010c0e186889485ff29dc3718809047e05fa17dc187060e0a2a17bc7b90b2a0dfa0bfca7710122622004c335001101e62a68079051505663078b150a19037640482fa81a32a144ee876912ca1222004c0d10b4e002453c805901b903f628c82bb14fd037652b8a7e801303f424880d10f0a002406e8a7f0f7e1fac3e487ef04521e0c2d38b1b111a0bd45428a270326286c0b08a41148e17840ca813703ea0aec15e82ff10ca05644328a85144e124444682f50ab615541ab854b0d4a163408284bb0efa0f9c1f482530a9a233402884570721056629f860102fe17840ca813705ea2a145138161111a0d6c4ee82f7126e163408288d109761df41f3815904f609f42a6856300a21d4418c869482ff0c0c4ed89d70f2a1d140f3843d02fe201c050894b0c590c0e5428a27111a0bd4352858d020a12ec3be83e707ca0fa4129827904f61534406855c85ff002406e87bf19a229fc1148a85032603442d3888d01fa12445138a1b0bc2065409b81f5057630340ea86a10592337464b8c9f0ffe1fcc67386ab09c21ac468889ef074a17fc49a832310321ae415e82f502c21e1425380010fd61f243f78ebf0f0617ec7048ee914ee0bfc18180d10b4e002477487850f063afc64b80dd04521efc3f787c90fd63444253800101fa2a140c9888d0922289c50d8a7f0bc2065409b81f505760af417f853f14ee334460681d50d420b2466e8c9f0ffe1fcc67386ab09c21ac44f783a50bfe24d419188190d720b5474d82f502c23a0c2fd8e09087a1ed430083cf0da6368c0bf8dab100e1e8c04d86bf07921b0418684d50cf63ab419287990f1a320465584ad09ca17244a085e5130e28bc70a8e2b070e1b542f18329096e0f6475b8ea508120f4c30a8e26864b0bd45428a270d4a163416684bb07ce242a181ce3305b621dc4a58da30492245c6d5868b0f460e240bf86bf078a201c29183028633115c1c843038142238217fccd1181a075435082c919ba327c3ff87f319ce1aac53f84e10d6227bc1d285ff126a0c8c40c86b90bc2124417a8a85144e0584741888d0bf63824297855b06da15541b3836b0a961564352858d1b4632040828789097636ac2568cab0f46139435f85c90d8225042f28987145e3854715838705fe29dc53f8195026e0b5424782f50f6a031c1e780f9048a14dc40383e70142026c26683c911fe298217fce3305fb215c4fe873d1bfe26b2122c54d0292233207ec5ff0012037467387bf19a21aac53f84e10d6203443c284a7000234443f587c90fde08a464b8ebf0f06169c44685fb1c123ba417a80d70e96156c1b6855506ae0d9c1b58a851d0632043528da3144e064c34682dd020a1dbc3c4830f1436058453382c9193e057c65585e1032a07d466e89eb05aa13dc15d82bd0fe624d428889d10a16303425d89ef064607543fe8dab095a1ae43d184e50d7e172436089410bca261c5178e151c560e1c07e88650b4a115c35a40fd9d06152c2aa8a7717f2194c4f8824506e203f46ff80c71c2238cc4f341598a6e094c04986bc81bb03443c187850b4e2c6c004888d02b2037454242eb93921d120acc49110fd03be0ca84f681bb22345138a17142a189c15589630d1a29fc06e80ef0de60a6c37081f50446038e171828700ae11fa068c0d114fe00244468a85144e064c0ca80e314fe00245428193032a289c0688a77111a0bd44328165034e124450a88fb04521f1c3e4813703a1038e53c82bb02b212440718a1b142a23ec11481370a9e21a4135872d0a9a027c20583cf05c6011c08683f682b329e415d819514ee2024446815900122a140c98a6714f20aec02c8195111a1174175862701ba0cf428c41598dde24a448b8a6d10420564463835701ba195c1148a6904e90bee5138a1512ca258c373865685d729e422e82bb00b2289c53b88091436285c3d5896512c61b9c25386610fda079c09c81fb0436084e109828a8597115c23b41d1832a09cc2a6805104fa09ec2a782d5049e07d429886d303f60864024843b0ab904de09b8a6e834f29dc0b286e3101226445428193032a289c3188229034a1784503886909ee09ac0b0827f01421e0447587410ca906964468a7710122a1431887c90dc626445138a1b0f561a3452e869f0cc220743f681e70e821d1c390871d0e46237c12d88e908a619dc3d689c683430aec221416585822972068c00901a2064c54240e180a20e42068ca7f111a06540688a7905762664070849101c60f3c542809f144e168447d826a81c329fc0688a7905760164004888d01c2059454240e181a229e453f82bb00b2038423188210cea0e341ab85f701ba29aa070c2f5001229fc07080d114ce223453c8999150a289c53980d91c660da46d185ff059606940d0888d01aa2a141658a791332289c53982bb032a) (ReplayFast.packedGroup 6 0x72453c8a7f057622244cc80590012041c57d8497093215b434283a7012e027c30b8917098619d41d9868b025e04c423082f6820f004c53f81c914f20aec11382951112016400481070c0e180c2fe8617122e1a2c0d588ed01da035438983b10a9611c4050867508b223342c18806835717f43018a7914fe0aec11380590792028433a83b308b20bdc0d5827703060ae4403818f012e16042214107839229e453f82bb044e016408380a10cea0ecc22c846106820a840978277000e060c0f684c6820f072453f8a79074e0a544448059079223b4076827114fe23b407683a700b20b84230845914fe0aec113839f08160a442a7847b0baa041c54a82a104c50b86389847084e303541c841338bfa0e9a06aca7f0576089c24d40138026072453c8a7f05760a544448059150a00240618905120209c43018afb0bfa0354050867509860ecc1b38459025e04cc15c85950f720afc06b87130762238c3d589dd07c221d443e8a4d14861da432788f10c71035614a81c914f229fc444899900b20f241b3809f079e072453c8a7f06ce027c13885fd15f6180c14a86ff150a1c0438882bb018601940098905044e22244cc805900120a7414380d5073e0e74205844514fe089c205838305c2153a222c54f0baa114206ac783150a1eac06a855b13ba0ec21e7c70f00020ccc14342e18b020b821b3c2710bfa2bec3018295039229e437f8a850e021c440098905018629fc15d888900b2002433a84c30766116409787b90b2a1c4c1d880d713ba0f843d580d484e30a540e48a790dfe2a1438087110026240448280c314fe0aec11388891332016400483a704e2028433a84c308b21184097813307660ae43dc859506820afc38983b10ada27741f0887510fa1acc3a687830ed20354327863906ce13344714271839229e44cc82950026241437f8a850e021c440618a7f0576089c444805900120f2447683cf0ada027c5128675098616142308651025e02bc138839b04fa1c4c18d83b113ba0f843a6878301a90f3e37f8a850e021c44482888908aa0f2c16880d50e1e215423843b394fe089c2ea83ce868316542a240d58766114c47288e9150a1da42df81ef136e202c26684c88027072453c8a7f0576089c02c8013150a0a54444870112f6072c3144013888a19d404e80130c0e180c2fe80d510420e7c20582910a9e17541a0401394fe0aec1138889074e004c410849b873e0e841cd840b0a9a153c2ea85d906831ee44088996802726640098340888b118c22e80d4879329e453f82bb00b20f24239812b013a118c08f443f9d06249443d8da319021ff41af88fd1d7e25fa1e7c27d04e10f2653f82270791004e009801709350d0606a87cd078e103a14ac1c914f2122c53f822708fa0aec2ed8195088a0c1c18482e303e90a3e1cd83a1051d08b61b080f88393122c542849d045a06bc0e48628845b0d04444849d07c6002437d894b122e21ec1e785fd0c061a2c2f38571150a29fc14a80a1087e169c38f80011086137c45688bb020a1dcc2c885830aee201c2ba8375006e1c1c11680df145510fe1a080090df622244a5891710f60f3c24e8a8507c61a2c2f38a7f052a02842fe8603124e247c2b8843f11da22ac456895b114e1a7c2c185770b7612d440389bf103a153413d8575138a0d4c04a83b106ea0c1415384b30ab619b401b82870a1a28aa21fc49d150a256c1a088890df6252c1f18917123e249c004887b079e127454280d50d16179c30185fd14fe0a5405084e5095e15c44538a490b22160c268843f0616201c14b827b0aea02541d88375050e241c042822d020a037c4fa450d820a18fa257ca8514921a7c26884af096913ae46088bf02c113960e281cb150a18a214ac94b052a1c7c42a8470852b222425f86fb1296245c455892701aa0a5454281c5039618a214ac5bb150a26dc5248471052a12be4cf84ae893b0d0437d88891296245c24e86c914fe11f418688e1115e1cd43e4449d86820f8c00486fb1112252c48b868b0bce03542b88a8514fe11f424285db032a0c34183854d1066166c40382c101421c9c0f4862511c21c640ee88ab115a058412584ea879f0d0437d888912962a1406a83cf098e127425f80a10ae2292426f84d10c520c340ee8a7f0bb618d4403818d03ee09ec47744cd949a23c224ec455150a1bec444894b122e22ac456895b150a05842e043cf88aa0d041f180090df622244a589170d16179c2b8849c8683122c3038009079e15c426381bf08d229fc30383a7087a0d042ed8195049e1dd452c82d50b5e115c17b449d94fe11f42ed830d060e15342cd852b100d0f3e3da8889079e15b414d89250df6252c48e851701a10f3e4448607124a1bec4a583cf10da247224dc49905010c465428a27111a29fc53c82bb00b224940c981951092117c1868309060e20d438784a70512104c40b829b0cea13dc17180a1013a080c3438563019a05ac22087f90621120e04d8806864329e402c81210262297c1cc89a7064111e653f82290b421c9c0e082c10a3105760fb86a302ba150a235ca170e4e0b04434445f94fe234c31388fb142e1f2434644438616117c47143e994fe0aec113805908fa0c241838195088a166c171854d0406127410c839108b223321f2c1b50d2e080a1f1c889146d0f6e44486d305361f2417183090c4e))))) (q (q (q (ReplayFast.packedGroup 6 0x29dc3da81350c02093c21e808501ee108c216894b0df6004c5428a27111a29fc53b87b5026a10f40ca8009020e152c07b842d0df6004c5428a27111a29fc53b87b5026a1804127843d01a2001c1b986d3060e03e43e4824508d5041e2f38107061a0c1c26c854d106611ac403827301420b04447849f03d212ec50387190fa1041e37d81ec810b035c52a854305c602140408107150a289c06883da820f03541d8805d073a102c05b850f020e096209cc4f714be0aac47d88170bae0c3418384d10476258c3e4888f11da1b4c144871f014203540c181f30f721fc43f187db0a0d041e1508a9481f729dc1c48397078a0a3c3dc83611be60a840488259020e03d2003c013111a2a1431387ab10c2289c53f8193032a13c452f816d08be1bdc3c28a770f6a04d407b8601049e00244248665112a001c3328a8513ba21240b6860114fe093c53b843d032a2234513846308ae108420d8763097203ec543808500fe020405082610ac6096c0b589c30ced001e1cb892d0cf20e741b1828f0f7205740bb8543054221e40f88553000e0964083c141020d03ee53f8a770a9614d41b985950d4603e40c1814d1226072207bca850026289c4468a7f09c22fe419686a10592002c67386b103263a6c2fd8e0914ee3ba42ff8e8300121bec4a580f71c660f8c43b89171b46247c493868b10f63afc2f38c8105a6337c3f984a901f6124442d8a15143623ec49a82290f9217bc3fe8db70d72370c6ec86bf0d8220ec68883231b560e245178e151c56053c2fd8e091a220c8c6d5897d0a4629fc4468a85144e04e438f88430492058448488e104f626d209cc5fb150a344434f8323094236ac4e6813912f9053e42b8ead0e7d03ee07b83e31b462a140098a27111a29fc2708bf9065a1a84164800b19ce1ac40048a770df6252c48b887b19020b4c66f87f309521a2c2f38ebf124e247c06a8e33032606542fd8e090bfe3a0c22a87e50c0a151452a869f1a2204d42aa8cd1126a27bc19187fd1b561ae43d186bf0d8220ec0a78e8301ee38cc70485fb07c6368c5428013144e223453f84e117f20cb435082c90016339c358800914ee1bec4a5891710f632041698cdf0fe612a42ff8d1113de1ff435c845514aa24d41918dab0f461afc360883b19a215142aa8605037e064c3f281350d3e1a2c2f38ebf124e247c06a815501f60c1c18483830a9a0a1c13280690556201a07dc55514fe13840ca8a7714be13c407d816d0bbe303440887c5022608b20aace831c6638242fd8da3150a289c4468a7f09c22fe419686a10592002c67386b105a6337c3f984a90bfe34444f787fd0d721afc360883b032604d40ca8a771dd2002425c8287144a303407d8301060e0edc15584a10a9a0f1427b89cd08d637cc50384ea829f053c183854d08d60c0415584a110d2281c16a84f7139a0af40fb8175073a0e420a7c0fb118e303209cc4eb1be503ee7198a7f032a339c5fc8a771dd2297c278816d0bbe0e244f88a2f06be38542e48e2b12820bf207bc94b14ee1bec5428013144e223453f8193032a002421e87b5049e03dc248848f091a216c50a8a1b11f6168414380c70f8e1f2416a86d301aa179c07d843d0bce0214127819508ba115c20f807f0102028409c843d0bce035448481750762263c20580b70a1e14dc12c819d02a904e6279830d060e127c2a6828b10d20ac416084ba81f706ac034880704d609ec13e82790a9a0b04205830707620e6427985550b2a016c4b0822081ef2a140098a27111a29fc1278a770f6a10f44a586fb032a002422a8135035229dc5428013144e223453f8d1117f20cb435082c908aa29546688cdd05a2320416987f313de339c49a83231032138400586b1074a336467781930f6a04d41e5824f087a252c37d8e9b0bf638247748e830012117422b841f084a04e425c8ebf0a8a0a042aa854b010a01fc04088cd0fee0c5c07d80f7014227b423587df0c720d841b987e31b461e743168393029e08ac2bc8df28457115c22d8383050a372c6db8d050d72370c19184bd1bb236ac3608985076e0c620d4c6050a8a06fc2aa854b035610ac0f6830d060e0c24140829b010a01a40f9857f048a201c0d488388443141c23b41758aaa165448388cd02ea0b320f9ca7f0a360d4c36982c10bce1b120f6c54b0aaa289c446819314fe29dc3da8135049e10f44a581950012117c52f84f10cf207140d7816d0da607b41b0839683db03e41be8811029e060c0e4c0a10c1d06ae25c8a5882732a14513888d14fe1ed409a824f032a0a9c15082a906a60b042a2854b0b2a23342eb8272826b08a42d08a170612189a097c4bd0d8103ae3788134802703ac2fe86030c0e004c53b86ef111224a448b882107460e741cf886514f201642098afb150a29fc09783e90576102c11082b1140229e415d805914ee1bbc494841310122a1433381e703e604e43d587ed0816169c056413586d21c9a099c9db0fb104be53f8a790576089c396809d0baa047c09a8a9481d729fc113801314ee1bbc49480eb14f2104c15d83f707420e6c2a6859a81d7004c53b892911121bbc4328809132229fc1138a85091621642ed8a2707960b441de80eb0456073c31882ff108619842534107816e102a06ac54b073e0ec2009c1330392004c53c8a7f08c6016415d867507ee027406a40138026) (q (ReplayFast.packedGroup 6 0x5842df88470ede05fa06ec74509e60afc4eb8307087603744c88a85144e29dc335884903ce05841758a6481bb15341bf837500a214c4024820281b319b4335837b06ea10c42ca4085950a004c51380d10922223450a8229143629fc2f08193032a0b54127848d091e1f2400386e3101204cc3da80c7050e036416082bb02ca1c7c421816101d2274c25d80850efa0aa406e40e989e60c344a58a471482289c07488d7097603ac31640e98efa03a424f40d980262a1451380d10922223453f8193091a123c3da8287018e10f450a8229143617840ca82d5049e1f243e3800910d2153c135827b04fa01a420581d1060e13cc289816110920ec429780d90b2903ae4e5874481d302840fc40dd8b8e079206cc457085d03460038865111a034400386e3150a20240998013144e03e406c830d060e03a41558a41148e03742d3878501ae07d42ad84fd0f92281c09440dd8026001c068888d01b20c340748a4714822a141838a270dc603e453f8195101204cc06e81a702ca1f1c3e48843108e21a4144827b0a9a198402881e702fe0f943a289d7047d03a65428a2714fe286c50b84d10f56258c3e484a711ce1c7c33082ff12e6069a06cc013150a064c44680d1000e2024513845f0c4e1e143308a1b034a1eac4b989790c710346446843d000e1b8c4048a850026289c004819314fe065407c80d101b203445428013144e223453f8193049e065421e80070dc62024099800904ee09ec13f827d04f2153420580050b3e0c1c4f282ab08be297c3c2851302a2297434f881d01d2198454287ed1092277449b81cf064a23442b48293058a0872074c3b106ea165407482ca81b311ac3e4894b0f560364186830701d60aac503886909ee20cc40382c102ca028438f81e910861c640b040eb9296289c50d88d912c6028438f81f281b3289c53f8193032a1b8c404813308be189c3c2866102ca297434f87ed04ea2074050876311be096c47488e5132a0b62068c0070dc6004c5428a27111a29fc0c9824f01f2065421e88090012000c00c801b00a20e8401e85e701d627941c0884913ba1f242aa88ef0722118c22b8a8b12c6281c38f8693039e114a003ca77000e29e44cc8a85144e223453f819505760344248848f091a23ec2d08107050d03465428013144e223453f84e1032606547048a77000e29e43bf8999181e2fe42ff8009026a03dc0688a85144e223453f8193003a0e8441080fb0742208400e8a85111a29fc0c9884901b2185a07dc5e71256245c38080d90dfe210c07d40d1823a223454289dd01a214e4188411d9b46047413b827b04fa09e42a6840b0b3e0c1c1d885df14be258418d411d865a1a840de87ff0592337c542888d0fe6002c35684a91c6629fc15d8193032a339c74d85fb1dd23a0c434827510c2027475f87ab19a224d44f68c810bde0d7c3fe85c91b6e1ae42e68dc31355041e20e826a81f71a342538a1481ef289c4468a791332064c09a82bb00b2030422e824f00ca20bc08e809f01f629e422e82bb00b20c1c184828b067a03da07dc3210c0215542a240f7830e0a1a02ec1530b29001e53b8a850026289c004888d14fe065407b800707c61bec4a58877122e1a2c2f3805d092214bc247848d142a23ec1bb83b1045200dc1cd82870a9a201c41982730142026c160840b03d2189415881dd08a6041c253405d800e0f8c37d8013111a252c48b8da31c662a1453f8193032a3a6c2ff8e830272004c5428a27111a064c00386fb01f20f8c6d18a7f09c22fe419686a10592002c67386b1001229dc4a5891710f632041698cdf0fe612a434585e71c66065474d85fb1c123ba402e830d060e13642a68807106609cc0508c0d0582127c0f48d1111ce148c4cd89ef0bba10fa02ec013150a289c4468193000e1bec07c83e31b4629fc2708bf9065a1a84164800b19ce1ac40048a771296245c43d8c8105a6337c3f984a90d16179c75f887701aa38cc07b81951d3617ec7048ee90bfe117c2788627035e1e140ee81d7033e23ec2eb88610ec636dc49a86bb0bde1ff46e18dd90d7e017453f84e117f20cb435082c90016339c3588c8105a6337c3f984a90bfe36dc35d89350bde1ff46e18dd90d7e33440ca8e0914ee066c4f880fb1d06382453f84e117f20cb435082c90016339c3588c8105a6337c3f984a90bfe36dc35d85ef0ffa370c6ec86bf0d8220ec53b814119ce0cb464082d319b233bc35082c919be1fcc53f84e100161ac47048e83150a028408d88df181a183c291835f0f520d420a0c1830f7216543e2815302ae30341af85c90b9a36ac1c48a2f078a38546f985231c56024446f88570c9a10244f6899c81f703ec4638dab181a15942e6405d876201741cd8d11064636ac1c483c51be6148c04888df0142060c0f987b9054e066412a413989ee297c15588610d26148c0d641078492238207cca7f026a004402b8478800f03dc5428013144e223453f8193032a29dc00487b5049e180400384910a5e123c2468a15143623ec14380c70b421f1c3e482d50df6252c21486d3010201fc51280d50762212c20580a10562143c2a784f305820c3425d849e810b1354288850b0f72115c1cb400781ee18045428013144e223453f8193049e29dc3da843d032a002409a86fb1296108c09c800900262a1407b8429097210b4513888d14fe) (ReplayFast.packedGroup 6 0x1c0c14540558f8a0e44027805505160c14143404b91362a0430386ef035a29ec02587c9140a20242c185930bfa180c57d810d11362a0430386ef035a29ec02588090b06164c2fe86030fd61d2404a8a810dde29ec31088090fd61d24057875f0dde1f242f98335058202bc1358a7f03a209e413b83b301521a2c3e281cf060e13742d68459119a1b442ca8049028104361a985a70e3e29f431e872d066a02941f48463051a091c45d40e9950206b453d810714f902be53f8a0b0142027c19c849311920a1c20587c500aa0c341c8846311b102a61608a6d14fa02962a7840b07ed012e0258a7e80cb023c03d817700ee10ca025ca7d00b22a040d68a7b01ba169c53e8a56806708c41f883ed050e0464145803310e1011e15d8064801f160c2c980a9001e02ac05a8832801f02bc0258a77015207b42c885830b2629fc512800f0152012c0fa80e8801f02941438055001e011c0c8813d01e60e3a023ca77014a025c2c9859114fe28942c18046814b160c2c98095014a028c419404794fe29f40bf872d05c60a1c30e8047051503a653f8a77012216442bb85830b262a042258703033e0aec53e40bf80061402057c04b14ee02440fa85910aee05da025c0bf015207b4057804b1502181c37781ad14f6202405481f503da226c2c885770b26185c48b828d0d160d2c0bb87cb0482022404782f505da0254205828b050e05ec29a855b008e154450289570b3629f2057c46314fe160c2c98a7d0c7a0164396818105160cd4074404b817e02a40f68a7f015e181c44d85930032025453e863d0302118c146834b0412027c086804a841318d453e40af94fa02bc44d858315f6028404f809d012a0a2c143813d02a203cc200805309f211cc231838e815f016431e85830b2607dc0574203880a16520fcc05903ef04f407983350725012e14382e30095060653e804d0302027c08f8061066a0fda0c0ca7d05c60cd4418417b867224fc143411b843e12aa05fc60715021bec44d894b122e1a2c19a8a7f015207d42c885770b06164c53e82bb0e5a02cc02683a10722046c31a40b38a9e067c145824105da201c43483f50142100446f40a99502181c53c889b146e06b453d8a8114f21bec53f81ed1136160c2c983350152202453e80bf04820224047880705c60254050828700ae13fc059840b11de0e44186846311b2282c3708868817f06b453d8a79015229f454083350c0e1bec0fa889b0b2215dc2c985fd0c062bec0bb817b0b2215dc0fa81ad14fa2a0430386fb1136164c57d823d017e1a2c4a58916817f0fb405f417b9296245c34583ed05ea05843e98095066a29fc53c86fb023202fc05a828f0a9a05ec02881810722119c06f41f38dea08cc53b419f82ee0fb408c81f7051505865408a550dd6156c06b40df82a6119205fca7b10120cd417a859b0dc20594502888301ad02a60fa81ad14f62a0453c86fb0b2215dc2c1859314ee0244225817707da046405481f50b2202442bb844b07da05dc08c82f5066a06b453d8a8114f229fc0f6889b0b06164c2fe8603140a1efc50581610aa2156c05f823d0542067c53f85910b06164c01e803701be07cc0408077050e029413741f3950229e437d8a7f1136160c2c98afb012a0a2c4848287056202ac27b82ef04e602842fb82c103e612fa0cfc37907421ee420184050516252c05583c111bd02a639382c114fa153c0fb80a915021bec3938a7d058208f42cd40a994fa0b0453b83350516102c0cf803d01ea0de402f80a883ef006403b80ae83e707a428040bf902a1f4c4268078801f29dc05f8091089607cc01b800f0ed608f429a812b106602ac2ae41f5835a29ec540800714f905d60ba8a8083e729dc22580370a8d07c653e846310420e1428e835d00f907b62c88afb05ce075a0f3c017002a18743bd41d7802a005c19c877a83a309e413d8291076a0ee414541cf91920726145840b060e1f120d6cafb035229f201fc5590032006c01f41ab83120f920d4c3350f55069e20e86b2834b28a444d882a833f0b04028854f0515067653e81b50251066e37780c30f8229da0c3c2a30a9a01e40b785368307245c45888e282ff29f402c8332828729dc0468447028603d20bbca830e2e0fba03dca8301461c5c051807b07dd05d60838a7c82db123c24680c682bb0f643cf4157912628520aac439081d053e53f85a10a9a120a0a6c7450cb501ae143834d00d505061d6856a827332a46558a7d05e2084a09aca49121d04ce23186168253082402884fe823b334453f8ce709c226c2003c335000d041e19a800681f71c7c52a40f98a2e246207bc94113fa1832074c0e907ed03ae1c880e981e20e3206ec80914a1036637786f081a30c341c64013817e1922004c189139d001e5428013000e0344003800910c9034653c805912521bbc4498a6d0c7a0fdc49683a1073601645138a7f032a0c242a6808512c6034411484a704ea0a5c04f809d050e0b8c24882fa81a31bc428c4085942a286c114886880132a140098a2701a212444468a150f92286c00386e3101204cc5208a47010a00240b287850252275c3ca898c801302145428013144e0344248888d142a08a450d8a7f0bc2064c0ca82d5049e291c52080070dc62024099800910d2153c13d827d081603640f380dd10121b8c4c88a8503ce1d043a2878113ae))) (q (ReplayFast.packedGroup 6 0x226c4a58916806f06b453d85910aee160c2c98a7d14fe09ec540880700ee01bc0838176804f009c53e403394fe15341458537015620ca013c1ad14f62a0401381071505009e540800f004e1c0437f868d1509009e0d68a7b0b2215dc5408027089602440258037012a009c2258999035a29ec2c88577150200cc14d828705ce041c1f64033801e00cc02a8037004e112c0078a0f035a29ec2bb859315021e141958657054e20542a3803d03f20a2a02ac68d1509012e08383f0806f009c04681ad14f62a0408385910aee160c2c9817700f601dc4034027835a29ec31e800f141e226c2c885771502181c57d8a7702ea037406c80330096160c2c980270e5a0252013c00f14ee1a2c01b82e7035a29ec507802715020364143805314ae29fa025c4ab0a0a118c1a583f700b20e3406b835703e100de01985770b2206b453d889b001e283c0ba863d0b260fb4049862b014218d2019c1ad14f6003c5078a8101ba1e143468a84804f2a0450780dd0f0a0a6c3468a84801f003c082889b035a29ec2bb85830b262a043038a850ee605040198a79006e012c5408037066a00cc53c81ad14f6226c2fe860315f60a3c02a80930122023c0448481012a017453f827704fa0cd453684590d16165417b86d10c8a0b9c013405d87ee29f202ac603035a29ec0078577020a2a143b985fd051e2a0401b8335006629e42c9859115f6034c02a80e914fe17f42bb8603051e0cd40198a790b2205dc02e81ad14f6003c5428a7f04f6282c30185fd051e00cc53c876f1136013c05f405d8a9a03cc3e2405582ea03740bb8a7d0b4e05f41fb805d0c89012e129808f012a019453d8a8114161f2402a8463051a012c38f8a7d04921904403405580aa29f2032c0dd14fa169c02c80fc80ab29fc19a82bb0149012e54086ef015e1d7a01bc03314f206b453d800f0aee041454287730b2629dc04882cd01a629fc30185fd051e164c53b81a70122164457d827d04f609e404a80a903ce0152019c593001e04140d68a7b1502181c37d8a7f15f629f40af8577150a1dcc0a0889b0b22160c2fe860300ca003c0828a7d035a29ec2bb8a850ee616442c98a81020e00cc047807b0e2a16cc2db80ba8067003c0828a7d15f606b453d8a81020e0cd43e48a0b0b26181c37d8a7f0aee2a143b9876f0ed2226c2c885fd0c06036c007810514fa06b453d8a81020e0cd453f8577150a1dcc2c885930bfa180c02b8033001e041453e8057035a29ec540860714fe070414b84a70022003457d8107066a1f245058a050b26057c2bb8a850ee61da444d85910bfa180c299803714fa2a0408383350df62c5c3b780930122012c09880df06a60bd43c880d70c6e113c1ab87430e820e4423187d481bf02440498a810df61dbc345813107ea0d4c3c8844f10ee252c3a187410b46092412385010faa0934339404b8df619bc08d879102c900de0bb825301a609f413c81d103ee0a2c0bd805d072100ce53b809108960b3401b817701a6012c13e81d100661b4206dc0db14ee037c04980890e0e0004173830b05121c7c330867f089e252c38e88d881bf29f40d68a7b1502041c19a860714fe226c2c885770b2617f4301817704a627d406981d1055e0acc23380bf00b2014409e4065866a041c31886e10b4e035c032854f0a96036c53b80df021a0224145817704a60fe44664141854e1e2c12840bf84f20cd44778391061a03cc23188e3017e153206dc335020a024422582cd02ee034c1f6827d04f20744176828b00a200f41c882db02a61b42019c1530721003e2c8859315f6003c53f8a7d02be036c044803305ce075a019c28705c60a5c02b8a8115f6181c2c985830aee16440d68a7b113600cc53c800f14fe29f40af80db0f16023c044809114ee037c50284a715021bec19a813106a6035c2ad8551048e21da098ca7f058211fa06fc335150229f408386fb14fe1b8406c854f021a0a2c1768939050e015c477811b01e6113206dc0db14ee003c0198a7914fa06b453d8a81020e181c53f889b0b2215dc2c185930bfa180c19a817702621efc12989f501a6074415782b308ce04f402880df072104c65408a7d020e202437d8a7f0dc2036408681410d1604c20a0c94b095504f62a680f307f211941cb41318a9e067a086ca7d00a211fa06dc00f006629e453e8afb035a29ec54081070df629fc2c885770b2617f4301829901b6169c225833502ee0fb406b82f505da156c2a581610aa214dc502854d119a1b840a9883081b72a042c98577035a29ec0078299006629e453e81070c0e1bec2c885830bfa180c32b867f14aa281416085370a9e112c19a828f033e0fb401e82f50aa20b6c2ad837880972a04303889b146d00ce0258a770b2600cc04880db14fa29fc15d886881b7036c13d8a7e81b7164c0258a77034e16442fe860315f6025453f827704f209f40e8805505ce079a054ca7705ce0bb404b828b08820b5a02ac33914ee112c04b82870ed600dc09884410b2a00ee17683808067012c007859314ee15dc540889b150a00ec29b803304f629fa01dc7bf01b500ce53f809514ee02442258577150a226c2c88593150217f43018607046200ec1f682e7006609e412986830f7e287201dc091066a112c51383dd143a14dc06987c90f8e09e413e81d10f8a0154186846308b200ec0c185951026) (q (ReplayFast.packedGroup 6 0x2ca18bc3bf0ae50c5633e8a7a819f033c29b43118c222202185c2c10e4d0c1653e821b0609021e53e819505e20aec02c8086860b29f415d875c86030bd442483ae85ff13844a042099bea184410442fd8b4e11fa17dc5a70a7d0bde1068a7c819716f4007848b0b5102be06580ae85e329f402c829885df0c2423e4049877e289c5414029809200a40fd42a587fe0fe444840a98b8e0a9421b80a885d7075c032427f8546162a0fbc0910af106be53d81c7035e277433281f6824709fc53f408394f2048c04e808285cb2a2419a84ce85c336dc2ff86ba85bb1e846fe412b89221ca2078c12b0af902ae055834508ba0164078839085b301042ac843d067617c216bca89039e2bec0d440b9817229f2169c4910556161c50d42d19002203c54b42cb92662a22083c107017d0b1653d86610fd9042653e848508fa042403a42bf8d6e36dc6e142b9865a12b2159c19505f10abe54485590c890a6653e819510590a5e64f89ea852b223447d4291812209544fc8914826b256c09a428f9452205a146c09308910a1645e8a848503214441e893084eb33cc684416b82d62a120b4c7b702d109ce2258a830d16224c48b4271901e1fea0e7c1cf151109be2d8896f07d9073e19a81ce82d704140b58b330c8509b6542895b108a0c544a38105121902e60c48205040101d653f8195005a166c31a80750171095e12b8559007e27a4145426b8612231a132c7530525098e08281670c71094e20c846e84a30b9449c424d8512145c12642399c3a0ff470f4237929603e20ffc40b01c208b20f9c40b060e0e4a0e5c7c7026905de44d86e882830e6c1d08828819b085454a40b1819a02c41004129866a29f40e5845514f5047615d819503f503ee07d8a80812b2a14113822904a201945418225044602541438001023a094453e8339044e08a421a889b035a243c36f8a2703e5025644d8251044e2a041148a15144e29f437d811d0b62015c53e8195150610d40e08223044a0ce411486dd08fe07fc53b82bd0dc220241538a7b03ca156401c87790282191c2158129012a0fec4484129846e08e40bb411d9c66094453e822715021bec1148da3113606b4487813512ce289c1558df50bfe0474184848d11a5047668884e119ce325c0a78cd119ba33cc68489ef0ffa002c358830f0d7212f453e82271dd2089411182290b420b8c071805300ae0b0460684ff0e4e075453d89e311163afc094820511fa047405f83231b5a17943d189871c120f120f9ca8315021bec24682e70c4e1eac0738a7b07da024c04881f284a329f4111822506722a0437d82290922256c59988170f56234c53d872705820c24112822301c5075e248854080a729f40e0805303ad07e60108023066a102c18387c4837706ec19f877882b706bc28b81f880c3018409f85c502b5020e041826c82d31d9c44f813882b705a40ad418b8c46000c05f40b98172062c14541e394f606d40f1424d8ace0092124c46d026909063468a29035900d61a78034847f12641e3423d8ab201042f8423b814209ba116c7b1051508ae00381cb14f5088643488d8843f10d4284421d938209aa101c2290405084e4128209946238a2101c599142507e63c2871a83ef29ec38f863883eb001c53d41f188d2132a07ec5db01f906de32b865914fa0b0402c82f90b4e06dc53d41ed89c229fa0a7c31d19520b2416e8c8319022b646554015802a053a071c0e314f901ae171806a83cf0a0454441e190122a020ebca5714f904a60948a7c808f011c53c402592ba00920e9ca551501035619a80d48013002453e40dd81ba2a020e8ca5d1501073e3a68a8883970cd416840ff8dde03fa0d8c953151106b650c8b2f142901561e18054835306a454440d188c603420acc15914f1069e1a3869c830718c45404181844a289205fc0bf1c3905f60e381cb149213ba0bdc01d003204e20bac023003e04e20b0c2bb10461b82017c397005e0e320abca89098e2b5c2a2414183c229ea09ec3d31c4e38a42fd8df50c1904c650a8491098d02be0578a828237256c431410d87fa080a083c2b10c4503f62f088171666284a05cc201005a02e2074ca810e3e162206fca8301220fb41f88815023201e206dc4f915a613d2051c8cd0b860b3203bc0a300ee09b206cc2c105761e9453c40d384f208140d840bf9c3e101c0e940bb94f2168c14986c70c1d02ce0da8a7a815f0b9c1f640ab868a2252039ca7908ba016403940a98c0219c2052c8b3116a13d204aca830b86100c40f408f85ce12e2046c559030900b6100802d05f1021e56a81fa80c701f403183f480f71b1453f406f95120c9c246828680cb289c0ab405d951206fc24c860480ab021c118404b860e11f201bc08f1375009e4f08a84804b210441b400f835a29ec540800f1506041c53e400f9502009c53c86fb035a29ec02a800f1502181c0138a790df60d2c43b400f804a283c00740258582164c0138a790b0629f42a7804b0d1600dc44d894b001e2824012805111de0c3446c80a10c6900960138a790c0e2a0437d887705b6003c12582c10b2606b453d858314fa153c01b840b1296001c53f889b0b2215dc57d828b0166009453f8a810536022434d82330e3e05dc08c8a7714aa1524414402585da0fd449c837503ee009438340558e4e283c007404b9502181c0138a790df6) (ReplayFast.packedGroup 6 0x6c414040d781ae15aa107c94306fe0d72086ce1d021a387a0f8c269129d074e4e283f907fe2a520e1c3cf0c19004e0098a84837f29e40608372832f03940cb415d824218341c38a3f0daa252475b815c82f304843068387147e05e20d8c797052d03360668003036100d60ea8797006906f6054835482633a3409841838b4e060a0d8ce1d1c3e02fc20283fd041d065e1948eb702ed05e636a894901ca3adc1aa817787b202a20b0c3d11c520ba20adce270755055e43986d682ab21cc753413388121b5a098c4091d4d04a670b8e2c8243385436540fb8d561ac2005c00b0d5903a635586ac81cb3ba42f140b19dd21312054cee9096d029623182c10bf1020e1558368802f020c53f40118022005a00ac1f115110036006801480ef087453f404380860c92037c55701510156380815a80870a04144401380262a2201ac1bd13d500c61608a208027004c01a86070f7e28a40d684910352004c01a86070f7e28a40d6895b092229fc0ca896312ca29ec02186f301f6074c018830b11460bf40168a170792015c15580ef06ae02c414585a11441010e0038a7f14f20aec00980c1150600d4303809108721efc51481ad12b6065424884290846010c14780a514a601d40774035806a1efc0bb404b913603f201ac0130362004c53d833b006a29e422a81d2806b012c01a8055068a004a01ac01300de00d453f82bb018201dc24b8499047e15b404f8231068a117402c80e5124501de0378157068a004a037c04b000e29ea02ac88d0f7e28f41e5813080972a0c009804b00aa0efc4cc806f0c09015654181550025012e00981c1037e10640aa404391360f2a01dc39b0075004e0098a7900960b6a009ca7f010e012c0bc8a7b0096200c3b981af00ee0c740748a7b1006012c3b981af00ee0c743de8a7f02c22a240038a8300b201540bf861d0026070c3c183210ace1c3c30b84630cea0274294401394f62a240038a8314fe01540bf861d00b2200c0258773035e01dc18e87bd02c2277418a8639076e002402180130ada10541438251088204a419085670e1e04cc09040e994f21bec51b889d01d105e644d82db14fe0f2c1788a788253016400483b7059e065c18281830213011c145407794f62a240038a830096200c3b981af14fe01dc53c83210f061eec0c1401380b207041a4801280ef014c03b40d794f619a439c407782fe015403b404b80962a2203bc49505de0a1a025c1a5009601dc16b80d680ef1efc514889b14fe05dc1e58195102e0aec07783c900ea29fc03b80ec81af035c53f4027804e191206bca7b034a122c025800705de2a0c02a82e305e101d60bc87590515012e0d28a790df608bc16b81a509160cd453c86fb129629ec4018773000e2a0c53f8493009601d42d381d280eb042409480d70f061e142ad856705f601d437087bd0496091c3eb8550821329fc53d880309161bec1a9822705820422117c7bf1452226c53f8177006203f40ca81a909ee0f2453d830b005a02c41ee407594fe0acc03a8057045d0f7614580951441026e04d807a87b7156c321404d809a0f920aec00f1dd23afc0ae43c58ece1edc1e243d3984a1d6c61143cf8bfe17a2091ccfd024633ea081c0190036040a1e5ca8914521efc0188a150c3e259438743c9942e1ba4155859e878f228c12043c58d1e04e21e0c1750e9d0bfe5fc82b912860bfa0aac34502a90dd653d8c810ece0dd21afcc9f06bd0ef60dd8286834b1efc0d241ab83560a2a1dccdf514690cf64c3833c80e70d1403943b78186195a1daca45071d0ece70e84051c3d0ebe6d583ae819b387470f8107080a0ff4066434199b20d021d8cc0f0e5e30321d7c333067d0eb6544885f0f550e9e2ff8a3885e72a2424582f2859f257c16743a394fe1534434439994fe339c27085d2871f17fc51a438589c21492104c20910490e0e6d68db70f4236fc6fe833d1c2e1b341c385fb1c5506860d08a7e86ff1e3c09c432b9b560caa188c6e5042d0826188820885f7181c48840d79512035c57d82fa86fb29fc4c9807a86f7070c53e412594f606d42ac812486ef1b8c3788a7c86eb28ec4a1403784f600da19fc33f1b6e36fa1b9ca7908ba20ba093c3170bd502f653c809f00b2110405e812686d71bec43b4369934a25b2140c2811306325c15c4367992e28ea1b1c8b3116a13ca152ca7d05f213fc15e82a50d2d01ce53c845d14f229f40398528869b13841a6436194f230343f0853a86bf27ac3cb81d486bb250c3cb831686af123418484f083eb2a240d481f486a30dac3ce434f882a032e2ed822701950d366728942868f29fc67384e1068333bc52741d583aa260c64b8a3a85ef0bdc64041bd863606f219fcddb13090cf66ed8a2e8673376c35f42bf90320afa199c8191b890cb63fe82be86571ff46e243279a0e17ba164c2c919b9002e164800a864b0d7c2b0431786be1722144c35f19b50a06196855e84e70cb435041d583aa157a129c281051104260848a7e80eb01d453e4017802e094a0f8caef03e1005600c8014823b047453e426f944e09ba0e2c43d04e5056e0e2815a8193032418b42038922080a191c887110a18e2190c567146d0c76435889900490c6e0ea86a0829f3444187831b192e053a13aca7f19ce138413a431b99ce29fc00584e10d6106060c082868633110408040b3800e)))) (q (q (ReplayFast.packedGroup 6 0x8aa00bc02904822a145408a770dde29fc270801714f2085c4328df517ee09cc66882c904ea09a46d184a90fc2303401a8cd9068e0cb425e8ce706ca33bc50883af062a38cc75f87711bfa04a41b0821313fa34444a04053943e290450d4017950a2a0453f8a770dde226c5448a7d00a6065415d801704822fdc1398cd105922a14540802904ea09a453e8c97036233641a383a519ce33bc75f8a8914fe138453b86ef113638cc3e387c90be636dc0fc82e11b4617fc1788087124202cc6408d1113ee37d415c83df064e1dc403a80b905f6250a00bc0fd0de201dc14c809f022a045c085885f002d01d618a8df51d7e29fc2708a110ee237f40948361042627f46888940805300a45418a8114fa01d453d8007151101d654280291506223453f8a2714fa06540698a8906761eac03a82d3044a0682069c24117ee09cc66882c915022a140148a8304ea09a453e8c97036233641a383a519ce33bc53f820d09c217ec6f98a7714f230341b287e114220afc25e8a891d7e344474189411b5a0ccc19f8db707061e840038dfd19061e1c18f8611149605540ad8e090c1900a60148a8881730c546fe812906c2209c7048e10810738240b0407583660eb200bc2bb032a005c2cf807501dd01165fb8c810572339c66881fc8073077c0ed893a800b001403d83a30142096a014ca7d06622a04741819f0f921f1c53f834d007229ec0038ebf005209046688a7d17ee09cc64b81b119b20b243f9834704d20e946738cef14fe13841b28a11057e37d425e8a7714f23a6c68889411b5a0ccc19f8315071237f40948387008a007c4f686d501ca0a5c19489fd064a02a2022cdf5067e0c541c48dfd02520e1c05f8e09150a29dc53c829713fa0e246ff86110c1a09c2014cebf0482334453e8bf704e6325c0d88cd905921fcc5408e83033e0d1c13483a519ce33bc53f84e106620d341b28a11057e00e453d80071bea12f46408a7714f21f846068195049e1f1c3e48435150a3a6c00c801b02f601441c58d111b5a0ccc19f8315071237f409483871c12384414b8da306e218340228a3f0582055401481fb02b6157410a810c808b000c53e80071bea29e437183050f9e05740bc403994ee2a041988241033e29fc1a68a790dc629f40ca824f04520cec21a8a850ab201bc0da81b9033a075c1578083111a289c14a8a1b05aa291c52080450071020e53e819f14fe0cc40ce81b9036a01bc0ca824f045210d444d8083067629f40da82af00de29dc540833114fe0d3453c86e3032a093c11482b50172034c3c9850f09a6135402d818c817329f453f82b504820cc41a6833b036a0abc0ce81b900de29e40ca824f045210d454280b90bae0b4c27184d30f7216c41688037050e0a2c02b82ed054a0cba05cca8114fe0b040e781b914ee1b8c0ca87c70f9208a419881ac810702e410080e30416081c04483bf0376026a022ca2714ee1b8c010839b060e0bb44f484f301060e040cb8849126e0b7c0228637056e27540a641bb91660c1c0e9418d8f7215a40c641ad8ab229fc19d843514ee10b414b89e90a9a06b414540398a9a00e411d80d30a1e087426a87b90ad100e653f828b006e00341f385c300720a1a0d6c23b001a0d441de419f8662067c1208a7d06620cec21a8a850ab206d40eb81ad144e29fc0dc819d05a20a1c02b81bb085a0eaa0cfca7b05de2a0453e800714ee20241988435150a1b8c0c18a7f032a0da417c802d00ae168431086570f0a128c1a482ab074616e42cf848f10be15ec20c8089033d0bbe53c834d14fd0b462d8804901120894168424194fa2a1453b8a81100a1efc5148a89035a12444b189650dce0cd43d58a7b0cae1efc51481ad12c6259437387850e3e0f1c12086a714fe0d2453c80a1032a0aec17743ab95121564392853e86d70d2c19d836a858722844b18a1a83a70bb40e9421d94fa1e4c10e85ca84831f0c161824086630b9c198439380a223ba192c32507b100d601a8a7c86ff217c15743259d6e1844192894886e7028403b4369857622e43704365992e29f453b8a790fc2091a1a4c34914250d8642b83d71d060552138ca3f02b60552026c01d0099065e51189d904e105de75f8e8302ab3a340aa8197046214f40728e9b02ed0d560c480d286a729244ad8a27111a286a1a6ca7d057603240bf80e286932ccc50b4331877612e2193c5ff14690c965188a3e864314f454242138c22084a094ca0d02510c56704812081a705bc06942d193760fc446583ec8387070c51f414d85a20532182ca7912961cda0fec941041e00140fe424797ee3034123835c85f7101c09c404d80320132177c2ab00ed0a063e488a31425083e6688a7f19ce138410741fd99022fdc53b837503f9083e1078940847f0dec0e8404384e633441648c8105021fcc66c8a7b047e293c1e2878f0085026e53f809b05150ba674d8948859f0c24198839283e707cc14542b397ee09cc64b81b083db3344640804303da0f7a14bc94b113603e2147ccd1181e0a3a11fccd1140608fa147c1d519b233bc09183de85130d941c842698592002a01cc0390f720e02128c5ff0bd1092e1cc89fc848f2fdc1b08a76847f293c1a68326827704ec1e98106832f055c0cb423182661b6429e8e9a83fb07f418b41779d420ca475c8176845f056c0b0817b017d0876160879c8363) (q (ReplayFast.packedGroup 6 0x3c12440cb801e032a0efc00f1435021600780848327003c0c941d9801e243a0e5c00f1425044e0078a1482230444089838c839306946688bf7192e0554673873a804f009c13141c18e3e07c2069c32d0656034a0dcce09037106fe708885707ae06b641381ac80bb0174077417399a229fc67384e102e5050e3258142836736dc0d9418d81ca3a6c0c641b98bfe04f20d6c9ff0db206b407241b39b460e9a090c13104620484072404f8752013c22c83908357303418f40d188e6034446d41a7881620820cbc463129601bc53c40d39c12034a08ac33d0279034e06981150bf60ee20c4c00b1c6503be6fa8e0901dd05f653f8ce7070905ce39d817281c30e84070407f832201fa030c80701420ac40c48293106601820b9cd1107bd05b60f981ff084a1fda0b3c3231b45058e1a1826a82c3010415181b5066a1564323414594f60a8c0b3823481eb051438480f482bf09dc4ef414390761b540cb80e481630cd40ef40998132003c05840e58132003c072413f8a8606cc3224045834a0112095c14314ed048e009820e80df006c037411992de0462087c5db109d042e0d2828e820325ac0e540cb92d205f2062c01302c6057c41f85b105a5025e04b80168133026419440a980ae1a42053c1a519a22fdc13982c8814b005c29e8a84813302a4007409786a62a12007c00f1511020604b831880ff0724037c019003a16b2007ca7f001d01264108099014900be22582a3005d003e0378a830196029c245800f07860cd4024407994fa05fc15d80e280df01bc53d8a81000e29f2037c00f05c901864c581e8807300e4113889b045204d407e8195002e0894111835713320a1a01cc227113608a409a80fd032a08941118a790df6252c04a8617007229ec185804b86ae038a024c1e714f900ee09181608017002c54040399502002e0058a7c805f00dc12b400d84522322005ca7f150a0034113889b0452002c09a8349055606540d383570b410036005801305460d1401c889b005e006400f802101161e9c03c85b1001a002c009801900420a8c00f80790b6206e40d38195068a1094211841f0256020447d810a801b003412781950372002c0d38345054606d4143885f06ae0c242eb88fb01b60e5c0eb812b03b2155c216841700c100be005803b00de002c01d8039034e226c0ca8345036a0b64542828d0096124442f802f02da01240828013001600ec01c81a7150a0b641468307113606541a282a3121a096403f80c5060e226c1a284910916217c1698a15053613cc03b813710ce1f1c0a88069072e1b4c20883f2818b11f410580db025604fc21183968093108c20f84110596046424488fb06c500be1838023072e00bc087886705a616c451380490a0501be0ce801300160a2c13f816f00de2a12006c0c5010210a409588fb00190186030810082170d5c143404b860e06541a284f101b6012c09f87c70f920e5c369841f082222ca03fc307068a097c12e84f110ce217c1cb841f00fd01be14681c0807729e40df80c10156016415d8047035500e601d8039150900ee005801305462a1400a800b008210f42ac8345054601bc01d8a8305ae0d4a037c1b50d2e07ac0b7819d051500e62d882070b62002c30385bd15060c0400381e3068a06d408282cb0509005600c801f004201e2005ca7717ee005c0d28a8504e60cec2ac8cd10592002c00a895b1492226c53e820d036a2a043778353026a072c0ed8a1b150637d453f8ce704ea08a42d8806f086a138401b8d1113de0e942ff8db705c200e419d845d01560fdc02c82bb074206aa01cca79181a1f844a580f90566368c01f89e904ae1cec490854d05161a5c14f8acb07be0e3c0c4876d021626bc0948c9706ca080427f894105820af44fe835102ba184411d83d702e61ee404681770072085a00ac6070029085e64180828383010416c81c1054615640da81eb0d2e1e9c04a4213866a179a05dc7670f6e005c0ba830d10a60f3405d82ad00b623ba08cc755023209ba105ca1b0c4e0c1a103c89b023507f615686990ea5050e223814306de03d20fdc5ff135d077e1c9828a83b722a43e48a1282e329fc2708ce719a20c6c164827502e1004e00981a4805f0e5c01786fc82e307541a040cf816e033a0a9c0910552171c12a401380262a02014c1710346054a00aca89067600a400a8a7c80532a0453e8a8900522a240658a7e805300a454141a59502069205dca7714f2252c05d41a5802e2a140d241d38bfe034a0e0ca81002629f20dec9b30bfe26ba0a9c153152906c60d88a88837704b401e83a1112d048608b81210a7a3a6c3b04035981a320451d8375006906ce1a58910806b303453c8943078200d20d8c33506fd067e098832102ae067a0d6c1211d061d820cfc0e5022e06f20cbc857031b252408b415d9c1202ca09ec64b025217ec0ae40b3816604a4708813c82f305d411740b98e561cc423a405d8bf602e200bc0171512003c0bc8017151229fc53e82f300ba07041a7417995022a0c00b8a89091607d453e415d9bea26ba085ce090215055613981b114f9053653e831b06bd048675c87e681633adc05841179d6e1f9a072cebf01c904564fb812082170ce409040ef897a0482069c9f70d8102e619c86c28167261c6ff4087854e195a03ac24714f900d61ae8a7c801b008400640298916) (ReplayFast.packedGroup 6 0xe5201dca7d004a29e415d8a89006e003c54180c902fe186c1718072806f00dc6d18a811136005c542895b149229dc10081d90f8e14ca01bcd11034a334405387f31c6603a41878057006e36dc3b685ff0d7627bc49080530d120cf402e40379b6e00dc53e8017150a029c01d8c810fe627bc0c98df5008a1db41d781b8806f00dc0078df4806f00dc2708a7e806f339c64b8e3310ae00dc17b81c907be1db40d28cd1004a303c53c8bf714ee17fc4d78063041217a44a089430a7604ec4138e091c21018e052815701ca045c0988e8280af0114640803b14f9014e2ff833d0371011601281c907be25dc085403b9136009453c8017150a256c5248a89066a01640d4820309d2139c0e5800d0e5a23ba01bc0a5006e055c072811702623a0a01bc1c907be1db47198025181e29e40d28cd115122fdc01b817b02ea07e42ff828b135e1e3c0938208806f2fdc15c81c907be06946688943128206f41288208804b069466880a701d209d40e48a7f09c2293c1d28bf7192e05540b982bf1d062a1400b8053032637d46db83b501de009401d80371076011201bc0251b6e29f454485ff066a06945fb8c9702aa00dc0b98a85002e014c0c98df5150629fc53b89af037a1db410b8da3181a0c440bf80c900b2117421383bb08320b8c1448648808b014c012803b034a029c13a81c914fe13845278bf7192e05540b98a85002e064c6fa8db7076a04a442b8053004a00ec74180a50266039408b8131008a3824708404594fe00946db8bf7192e00dc64082b9150a005c0c98df5150606942708ce714ee1f846688a890412209c70e8e1f080e100409c8943008a29fc2708d11128101164fe831107760d3468881aa807710a47194025950a005c0c98a7f14fa2a2419a8a8314ee00941888095007630340ca808f00f215cc0d084ed022100ee0528e83150a005c0c981a519a2029c0748275039229fc2708a4f074a2fdc64b8155006e05cc15f8df51b6e0ed407780251c6620ec2ff8a770622368c3b689af0252215c099821713fa082409881170131009654280170326069466880a701d209d40e48a7f09c2293c1d28bf7192e055401b8173057e37d46db83b501de17fc7418a83086a2a040228025002e29245428a89008a08342d8800103262a0c21a8a7d066a29fc0bf82bb0192016422e83f700d60b8c27f80ad06b2018a012cc0d042e06f4094803b002e2924542820d10aa228401b8a7b12b629dc012866b13ba210443a8879134612c425285a301260c4c47a875480770e1c5428017032637d40d28bf7192e055401b81731b6e368c3b689af1a22085c4fe86111c1200ea022ca85002e064c0d28cd1014e03a413a81c914fe138452783a517ee325c0aa8173057e37d46db83b501de3a0c2ff8a89008a04a41c38d1115060cc41a68c0d1c12384401d8a77006e29ec54086e30c42005c542895b14920804041403b834a2fdc64b8155006e32040b98db7042e26cc0538275039229fc2708a4f150a005c0c98df5076a3a0c6738a770fc233440528da313fa02cc306813301ca045c09881790075011601b8a7b14ee2a0400b8a8512b62924100871f03a2015c25386e31a2206945fb8c9702aa05cc0c98df514fa29fc27089af037a1db40228da3181a0ec4331872310f212c2013c85f05c60a1c013870680af005c542895b14922a041008a770dc600dc53d80cb046500de00b8a49150a00dc114889b041500de5428017006e16c41034037950a005c0c98a8314fe069401b8cd1014e03a413a81c909c2293c1d28d1107be0afc54481891d0637d464b8a7d19ce29dc3f08db7033a0ed4077883b017201d454280170326069453f8a7d151206d45418279040a26ec27f808900ae06c203ac0bf051602ac70480750c96250442b81bd1c22209c0bb40b9950a005c0c98a7f15120674540836b14ee1b8c2ac8a8314fa0c4444d894b043e27a40d4828b06aa135a029ca811d06014a041c89b046d014e53e8a771512073c53d821d047e20741bb86e30c4229fc1bd8a85002e064c0d28cd1014e03a413a81c909c2293c1d28bf7192e05540b982bf1bea36dc1da80ef12b6292410081e10bfe0cd40ca889b1296081c07c80531446368c3b689af02520e1c04180590e56047405c80d111b2129c18182c5122e0a0c28f4083950a005c0c98df50bfe06945fb8c9702aa29f40e78c8102e636dc4a5889b14ee256c52482010dc629ec544821d0c4203e46d1876d135e0ddc1148d1114fe0dec0b280a704ea07242708a4f076a0cd467387e119a2303410b89fd0c2205740cf808302f61edc3b380bb000a099210eca7d1d062a2430283350a7e2a1400b8193034a334405380e904ea072453f84e1149e0e945fb8c9702aa073c0b982bf1bea36dc1da80ef12b629241008a770bfe226c4a58101007203e46d1876d135e04a41c3821d14fe0bc210ecc0d042e17a40ae819f041238cc53e8a7f032a069400b84e705aa37d42ff8bf7192e05540b9876d135e18445448a83049e04340ad8e090c19085e64b8a7d14fe13846888044833f005c0cf8e82812f0dcc46c400f801e025a0edc00f03b5081e0078206841f003c103419f801e067a0bbc00f02ed014e0078052841b003c161420b801e0d22100c00f050107ae00782ea8237003c08d4135801e04d2032c00f00c90406007810083cf))) (q (q (ReplayFast.packedGroup 6 0x340018c0d14f2006c0108307045a107c08c88b30236043c279401b990228ec3e4868d0f8e121c2538a7b1512001c6fa81951a22339c114801309c2334414582ad1c12252c30685e912820e64091837519561edc0b48bf9107a00140b2878d0f12099c32189fb0fa900663c783171c1203da007c0011d06007c13c89ed052204cc524818c801b0004009800919a2000c606831b059209d453c86fb09c2339c07d8a890032006c00e817b020600f40928029032a003415e8d1113de0e94704894b038a36dc05882e1000e0c345418df5150a3a0c007800100262a240928007150602440018a790df600f41b5889b12960e840118051038a065400682bd058200a400e801b0032002411481c70f0a1e940b282a703ee04ac0b686170da1003e25388351b4606cc01f855d01de320408681d50c9605f41c3876d135e3844525812102b618342f483670731003600e801b00322a2400680b1066a0c3427681971136292404b400d9512049400380011506112c6fa8e9b151200f4081801d00360064009800919a2000c606831b059209d453c86fb09c2339c07d82291b6e02c419a80510742382418681ff032e0f9444d8c8102e207541d282e1001a008c13b800f08b6068c719861700ee368c2ae8213036602847418d111242156c17a80ef11b220ec0be8a0713f61db412189af022a062c012400f800208a400c801b003a02c4186800d002613846688ce701f6303418d82c904ea01441f28c8102e20e94170833503fe38241d08a831bea3a6c01e800f04520034130802b0002007400c805107ca049417e83a10896024401e801b0df201c410d8219119a115c30b89170aba156c31d85ab020a1c2c2ce870d00ce012a007c07709b23ab4007807104320334466812f08ae38cc30b81b31d06050a014c001054208540a3815e804b384442b81ac8047000422585550b8e0aa41bc81e50c2d003e000827d003a052402f84c10489003621980a10441000e00080090452004c54482bb001e2a0c048844b0006065444d81f9066a01640068019003600f4092812d009a01bc02787030df206ec1d0807f05fa118427d821b043206142ad85550b2a028c31d400d800201640fc8195002602444cc82bb045200341be854d091a058c1848357059e054c23080db0bae02dc4d487b8800700040078a830896000a007c89300122a240078001133207e40038125001b00040ca82bb04520df403d800d013e0314143400f951212340fa4009913600040118013151200240a28a85066a29ec2ac81b503d62a0c22581e302de0494145808b0546010407f87ab091a020453c81d700161b7c0c380951296185a004c195151200240128001151200240ca80c30df61c0437f80a914f2226c15d81e7001e0d5c2d0854e804b00940148135150900a6185854f0446089402540259136003e07e8a8480130004544800715060244011800901861bec381810880130004011814b1512001c541844b1bea0cd42ff819500261384704889b1b6e0024000830b1512001c541844b0122065401e805105fa021c012800f14f100262a6828b017e0ab4688872700120c2c44d8a89000e00a4541400994f2303c05e80471332002402c809d01da06dc06083ad1d3601244048e330c2e32045fc88dd1b4607b4021814f01a61db41d7813d135e06fa014c0290446089404a80e3066228da014c86904162a12012c0dd0a8d008e44d8195150a04d400080fd0b3e008c248844b00ca2a0a011c0010b3e04dc2488065022616c44b783eb02a203cc279401780022a2400589110c2e0d2c11e400f80561be40c1802c801329f4001c00900022a245408a85066a01b44cc82f51136064c08d8135150616c41738039006e000c00082bb003203b41be83d5031e0602001c00f055200045408a850072226c08d896f0b62064c54181011492256c19a8059002625d41488015102a153400b81a70282000c01e81fd0e0a06142ad816a801f00045408a850072226c08d85b103262a0c0808a4912b60cd402c80130516102c00b81a7000606ec01e80e1043207f4382818508b2118446783da80132a24542803b02fe00045408009001e001c01288a515060aa415080d50426024415d8059023600e42d883eb00461534014809d086500a6000805900462664009828b006611ec01480690b1e24b201dc0010012003c012821312b62a040038a830122229402c80131492046c01c82910b62153401183ea806f000415d827908f610345164023866a008c01080f311dd0096000895b1502001c5418335114a01640098025054e0a8c524811b02020c740ec80390b621c3c2538191035e03ac07088c4804b000454088a50122266415d8013004a0a740c782230ade230c00b40258002256c19a88a500261064524811b02020c7401c829112ea1c3c05a827b034e185a00bc33500b2102c1fb871307c20642007c001066a2a0415d805914f6078c0a2855900820a8c399816f150a0e04146839b0816066c2208081013a03c40c880e70222047a004c001150a09bc1034001802e2a040078009150a256c52481db14fe1c7c000803a801f2a2401b800b14f500265408a77101200dc544802514f229f4540800f150610d419d8017150a256c5248a7708ba016453f82bb0016076410385b1007600041dd82e7094e01f416280e10012) (ReplayFast.packedGroup 5 0xc53c8db70da6368c606801302e20cac3b685ff0229001e6fa801c800b001454488571496062464b801314f62a2400380090006303464081d519a234440be87c70f92002c28b8018801700040018c0d190229ec544800714f2252c44d81d500263344688817d0df6339c270891d0016250401a8bf9125e0062005cdb7000e37d40de8e091c2100161eb801f000a000c53c8015002600246068a89001632040ea8cd11a2205f47418a7b0676003467387c70f92001c6fa80211512002c64081d519a234440be8175192e28ec704839905ba3842010c5ff1296226c00984e119a236dc010878f1c1238444d781bd0eda25046d1831701f22fe2010c001113610f44f6828b03fe04cc20f80e50232045c08d82e8800b209c0ad8a8903120014719401f82423a0a00bc001001a004c0018a790df600241148a891902320c2ac80410546002c0da80071506112c0fb889b12960dac16d8017011a00bc2a6839f073a073c0eb85b103321a8c042401d80263344688817d003736dc1da40199b6e37d46d1876d03f638247084015802a004c0018a79181a334454480071bea382416d8e111b6e368c2ff89af0eda34440be8c970299005600081951512004c0f18a7b02de06d415180410ab2000c53c86fb001208a444d894b06d60b6c48b81c5027e058411e849104f6022c00a80f50b62043c018823b0c59003e00082290026334413f8c8103aa34440be40058002004c0018a79032a3a0c5448d11190229ec19d800d0df630340048ce70f8e1f2411484e119a236dc00387b5150637d404883310036071c3c2800f003e00843c78e091136252c306801d17f2006428b89dd192e197c18f899b02d204cc00280e501b2045c153894904da3a6a007ca7b0036004c0018a791512001c5418df51a22320419d800d181a00243e387c90452008c0008e8313da04cc072811712923a6c4ad8a7b0f0a2a242ff8db719020cec37d8cd10a2e015464b805b1476252c0f98e0902ea09e444d811b0c1a0e6448e800f0b6217a415382cd02cd008e0008e8313da04cc072811712923a6c21e889b0236008c0098cd102ea382464b860d1476092a011c28b045a107c08c401d8f0a06540b286611012026c013401b8026000c53c8a8914f6001c6fa8db71d0634440068c0d0012339c3e387c90036007453d85170d1a121c64084e119a200843c78e091296094c30680f902d22fe464b831e803b27b409980e5022e25241268e9a8037325c6d18a7b1512001c6fa8d111902000c606801319a228ec00d8175073227f4704860c8037000400487c90d1a1f1c2438a7b1512001c54180910bfe36dc0ca833b087a)) (q (ReplayFast.packedGroup 4 0x2467380fb0006303418d82c904ea005c0b883a514f21f1c3e48e090bf61b4c6db8da3065a24840e940059bea0b8400e80ee800300142fd8001001a001405f80090452004c541809104fe29ec0008e091bea17fc00487c90f8e000c53c8c0d002e2a0c0028e1d1c3e100447a85dd1b6e2a2437d800d0026024405f894b001e001c4a5889b0eda26cc6d180f917f2344419b8122800f26bc70882291d0609e40a9840702720ecc11c88f900c20aac47b88f3020e226c4f68171003606e41c3800b00022a0c009800904523a0c048827f1bea226c54480c5055609e40e6800314f21bec4a581c5002e003467387c70f9233443da84191a22001c0008a89001208a4009827902a6024413f800314f21bec4a581c511361f1c3e4851713ba07044b1820d052216c413782a7049e0b1c16680cf06b60db406b40079b46001c10381df05a6083474d868d00221c7c0f886d503ba0a1c06380e50d02045c050894902b2070c64b85a305fd002e71988570266177c0728211022e252474d895b041e136c14885b105420b1c3dc84c0800f00045418419012229e411485b11446037c05782cd054e0a1c0638681014207a43f5881d10361fa40f74005802e00140018c0d03aa004c0b88e090c96001c7048003181a07540098cd11a2205f400487c90f8e) (ReplayFast.packedGroup 1 0x2a0453e8a7f150a004c6688003181a0c6c164827509c2339c07d801702e207541d28001000a000400984e119a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4080400088040000040400000000000000040900040a0000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4080400088040000040400000000000000040900040a0000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4080400088040000040400000000000000040900040a0000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 77, 79, 86, 100, 103, 110, 174, 182, 206, 215, 219, 234, 243, 250] 0x4080400088040000040400000000000000040900040a0000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 55 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j8.mp hpred)
