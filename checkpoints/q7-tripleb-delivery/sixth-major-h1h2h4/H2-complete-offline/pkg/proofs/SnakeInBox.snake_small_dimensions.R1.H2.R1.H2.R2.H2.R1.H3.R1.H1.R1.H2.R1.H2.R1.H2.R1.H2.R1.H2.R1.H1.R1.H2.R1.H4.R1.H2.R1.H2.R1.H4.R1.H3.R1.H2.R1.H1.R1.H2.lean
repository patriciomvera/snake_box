import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d236464889)) (.fork (leaf 0xe61ac31823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023c470881)) (.fork (leaf 0x1ae2644b893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce39471863)) (.fork (leaf 0xf61cc29833) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xbf57723a)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf61bc3686b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xa611421803) (leaf 0xda1ac32863)) (.fork (leaf 0x1822844e821) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x20220438841) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdcdb2362)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce1bc33827) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xba1540e815)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xce595242)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe21bc3384f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x10c147) (leaf 0x1be36c6b8d3)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2444788b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e234466891)) (.fork (leaf 0xee1a433863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22644a889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1d439865) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc6d8623e)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646a859)) (.fork (leaf 0xe21b43582d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de39c578a7)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e634c59873)) (.fork (leaf 0x19623c45883) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a433829) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd5da4346)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3746689d)) (.fork (leaf 0xf61dc3a873) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb6565234)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1a625449883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12b826)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ca19422825) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x72064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea39471865)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc357f23c)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61ac3182b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15224444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe05b924c)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3646a895)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x14227c1081f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e43b875) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd259d338)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x108a0f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb255d2b8)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16224447889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12a824)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x15222414809)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf21d432835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xca58d240)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be36c6985b)) (.fork (leaf 0x1da1b43584d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ba354668c5)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15a2744888d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe5dc4250)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1be3646b897)) (.fork (leaf 0xe21a432829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10ca17) (leaf 0xba15426845)) (.fork (leaf 0x1c22844f891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239454869)) (.fork (leaf 0x1021f43d875) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd9dac248)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xba56d236)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14a864))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12c8a8)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xca18c22825) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x87)) (.fork (leaf 0x16e27c4b893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc157b2f4)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61b43582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023e440879)) (.fork (leaf 0x16629451883) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x2023c4748b1)) (.fork (leaf 0x14624c41803) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdf5b724c)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105603262))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee1cc33837) (leaf 0x140850))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x122894)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x138840))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc738e3)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x15069928c))) (.fork (.fork (leaf 0x10815d) (leaf 0xe9dcc252)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1a433847) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x14620c11803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xea1cc32835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc8589310)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1da1b435865) (leaf 0x13683c))) (.fork (.fork (leaf 0x102145) (leaf 0x17a2ec5a8b3)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2444688b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe45c124e)) (leaf 0x17a2ec4e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21e434867) (leaf 0x133836))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822844f89d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1cc31853) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb8569236)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13a2644a893) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf15db256)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19a3144684d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2102202402803004)) (.fork (leaf 0x1722644b889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc4d82302)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c64859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1922a444809) (leaf 0x144858))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12781e)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea35462895)) (.fork (leaf 0xd219c32849) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e434859) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd45a1246)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021c436851) (leaf 0x1398c2))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb4561234)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a22c448889) (leaf 0x148860))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xeddd4254)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 17 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1dc33863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xda1341680d)) (.fork (leaf 0x1ba2f44e895) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1d239c638a7)) (.fork (leaf 0xea1942a835) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x121812)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1b42682d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1ba36c668cb)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2744680d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be35c63897)) (.fork (leaf 0x1d21e434865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xea1cc2a853)) (.fork (leaf 0x1422744c821) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021fc3b86f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdbdb035e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61dc39833) (leaf 0x13b846))) (.fork (.fork (leaf 0xde14427847) (leaf 0xbd5732e4)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf55e3258)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b6334658c3)) (.fork (leaf 0xd219431825) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x85)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec39833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc05792f0)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf61b435863) (leaf 0x110619268))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xf61cc35863)) (.fork (leaf 0x14e29451883) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14622c41803) (leaf 0x143856))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12681c)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c23827) (leaf 0x131832))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xea1541a815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x13866927e))) (.fork (.fork (leaf 0x103153) (leaf 0xcf597242)) (leaf 0x1722d459895)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde1ac3384f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d239c728e3)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1298a2)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 16 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1a233448851)) (.fork (leaf 0xd219c31827) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11620c05803)) (.fork (leaf 0x1b22844c889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea39452865)) (.fork (leaf 0xfa1d439835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc758730c)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23646a859)) (.fork (leaf 0xda1ac3284d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x17e2ec578ab)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe35bf37c)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a433849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4e899) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x124818)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61d439853) (leaf 0x13a844))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x11b806)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1a625c49883) (leaf 0x149862))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf05d9256)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x7506a)) (.fork (leaf 0x13225c4a889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc3d802fe)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c23646b899)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13583a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15226444809) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b23544a855)) (.fork (leaf 0xe21a433865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x15a29416825)) (.fork (leaf 0x1be27c4b81f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e43a869) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x123816)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021c437851) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb355f2bc)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16224446889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xecdd2254)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b635469853)) (.fork (leaf 0x1ce1a433827) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1d432835) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb615429813) (leaf 0xcb58f240)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1b43282d) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3946a8c5)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19a2b44888d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe65c5388)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21a432849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xea1942a845)) (.fork (leaf 0x1822844e899) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdb5af24a)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2023846f8a1)) (.fork (leaf 0x1e61dc39863) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbc5712e0)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16a2744c895) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf45e1258)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1181cb)) (.fork (leaf 0x1ca1a432845) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x5b036)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d2394718c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11e88c)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde1ac3182b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c62cc51883) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x18628c41803) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xba16c0e81b)) (.fork (leaf 0x1be2844f897) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc33837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd159b244)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb155b2b4)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x12223c46889) (leaf 0x14785e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xeadce252)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 16 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x12222408809)) (.fork (leaf 0x17a2844e88d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1cc2a835) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x120890)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1b43582d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17e2ec5b8b3)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19a2744688b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x128820)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d21a433829) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c4e821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23a472869)) (.fork (leaf 0x102a03) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61d439853) (leaf 0x125643484))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb956b236)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1aa2644a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf25dd256)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2402803004003004)) (.fork (leaf 0x1422644a889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3a472865)) (.fork (leaf 0xf21d439855) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11f88e)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23646b859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11462126a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e638c69873)) (.fork (leaf 0x15623445883) (leaf 0x147e88288))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d21a433865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021e42c839) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd55a3246)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c428831) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb5563234)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x12e25449883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xee5d53a8)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce19c31847) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2744681d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ea1d432835) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcd593242)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21bc35867) (leaf 0x1378be))) (.fork (.fork (leaf 0x104147) (leaf 0x1ba36c6a8d3)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe75c738c)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d21a432829) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x20238440861)) (.fork (leaf 0x1c22844e891) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1da3946686d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdc5b1360)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61cc31833) (leaf 0x128649276))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x11d80a)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2744a815) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12d82a)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd219431845) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x5)) (.fork (leaf 0x16e27c4c897) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbfd782ee)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xde1b43582b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc611421803) (leaf 0xde1ac33863)) (.fork (leaf 0x1c22844e821) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1e23bc738af)) (.fork (leaf 0x12622c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdd5b324a)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ce38c53867)) (.fork (leaf 0xf21dc33837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x101153) (leaf 0xced96242)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1bc35867) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e27c4888f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x129822)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e234466851)) (.fork (leaf 0xd219c31847) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722844c889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da39462865)) (.fork (leaf 0xfa1d439855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc758723e)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b435865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x17a2ec568ab)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1962ac45883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe35bf24e)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21c434867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23a473869)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xd65a5348)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xb6d66234)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16625c49883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12b8a6)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da3346584d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x73066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ca38c62865)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc357f2fc)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19224444809) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe05b9370)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea3646a855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7a0d416825)) (.fork (leaf 0x17e27c4b81f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43b869) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xd2d9e33a)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021c437869) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb2d5e2ba)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14224446889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12a8a4)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1a433847) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x19222424809)) (.fork (leaf 0x17a2844e81d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21d42a835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xcad8e240)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6585b)) (.fork (leaf 0xe21b43282d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da394668c5)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2744888d) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe65c5250)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b235c63897)) (.fork (leaf 0x1d21c434865) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xda19426845)) (.fork (leaf 0x1c22844f821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021f42e83d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12589a)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2023846f8d9)) (.fork (leaf 0xee1cc31853) (leaf 0x126645274))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbbd702de)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1aa25449815) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf3de0258)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x10f1cb)) (.fork (leaf 0x1ca1d434865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61cc29833) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11e80c)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61bc35863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023f44087d)) (.fork (leaf 0x15629c51883) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023c4688b1)) (.fork (leaf 0x18624c41803) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdf5b736c)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2844f897) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd0d9a244)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde1ac2782f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb0d5a2b2)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x11018f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xea5cd252)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 16 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1a433827) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x18620c21803)) (.fork (leaf 0x17a2844e895) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ea1d439865) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe214426849) (leaf 0x120810)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xfa1b43584d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2744688b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe45c1380)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a433849) (leaf 0x1338b6))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c22844f89d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a472869)) (.fork (leaf 0xf61cc3585b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd85a9248)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1e61d439863) (leaf 0x125643274))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb8d6a236)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2644a893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf1ddc256)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3344684d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22644b889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xf21d439865) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11f80e)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23646b899)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc59873)) (.fork (leaf 0x11e23445883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x12789e)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea35462855)) (.fork (leaf 0xd219c32829) (leaf 0x10960b414))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e434839) (leaf 0x13be70280))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd4da2246)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021c434851) (leaf 0x12163b272))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb4d62234)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x340580a012223846010) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xee5d5254)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b635c698c3)) (.fork (leaf 0xce18c23827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2744a81d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de39c71867)) (.fork (leaf 0x1ea1d432855) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x121892)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1da1b42682d) (leaf 0x13783e))) (.fork (.fork (leaf 0x101147) (leaf 0x1b235c6a8d3)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19a2744680d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe75c7250)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1d21a432849) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822844e891) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1da394668ad)) (.fork (leaf 0x1021fc3783f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdc5b124a)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e639c728e3)) (.fork (leaf 0xf61cc31853) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbdd742e6)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xf5de4258)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b63346588b)) (.fork (leaf 0xea19431845) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e639471863)) (.fork (leaf 0x1e61cc31853) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc0d7a2f2)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xda1ac3182b) (leaf 0x110619430))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023c440871)) (.fork (leaf 0x15629451883) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1de39c5786f)) (.fork (leaf 0x18622c41803) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdedb624c)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e635c69853)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1318b2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb215429845) (leaf 0x122814)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1c23746d89d)) (.fork (leaf 0xde1ac3382f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc728e3)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xe95cb252)) (leaf 0x2023045f8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ce1a433863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12620c09803)) (.fork (leaf 0x1b22e44c889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xea1cc32855) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc7d8830e)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b23544c859)) (.fork (leaf 0xda1ac3282d) (leaf 0x115623444))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1722dc5a8b3)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13a2444688b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe3dc037e)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a433829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x720dc1a833)) (.fork (leaf 0x14227c4e891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x124898)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb7d68236)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1498e2))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf0dda256)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a23344684d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x79072)) (.fork (leaf 0x1422644b889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c23646b859)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ba3544e895)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19226444809) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe0dba372)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21a433865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xea1941a825)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e43a859) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x123896)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021c437831) (leaf 0x139842))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11a804)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16228448889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xed5d3254)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 17 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340880d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x13a2340e80d)) (.fork (leaf 0x13a2544681d) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1d42a835) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcbd9031e)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xda1942682d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ee39c6b8c7)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe6dc6250)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be35c69897)) (.fork (leaf 0xf21a432829) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xde19c27847)) (.fork (leaf 0x1c22844e899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdbdb024a)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023846c8a1)) (.fork (leaf 0x1e61dc39853) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xbcd722e2)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2744c895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xf4de2258)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 38, 70] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a23346584d)) (.fork (leaf 0x1ca1d432845) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x6a054)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da39471865)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc2d7e23c)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61bc3582b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee3d479873)) (.fork (leaf 0x13224444809) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdfdb836e)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1b235462895)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x106605262))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4781f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd1d9c244)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde19c2782f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb1d5c2b6)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14224447889) (leaf 0x1478de))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xeb5cf252)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1a433847) (leaf 0x130830))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ea1d439835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc9d8c240)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c698cb)) (.fork (leaf 0xda1ac2682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc5b8b3)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x14585a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1288a0)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21a432849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x20230440841)) (.fork (leaf 0x1822844f891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239464869)) (.fork (leaf 0x104a07) (leaf 0x142854))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61dc39853) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb9d6c236)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1aa2744a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12c828)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233464851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x640a813024043084)) (.fork (leaf 0x1722644a889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239462865)) (.fork (leaf 0xf21d439835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc658523e)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21b43584d) (leaf 0x114621440))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da394568a5)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e638c59873)) (.fork (leaf 0x19623445883) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21a433849) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xda1ac1682b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a473869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x141852))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd5da4246)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb5d64234)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16625449883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x10218428821) (leaf 0xeedd63aa)) (leaf 0x19a31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce19c31827) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce38c638a7)) (.fork (leaf 0xf21dc39867) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcdd94242)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21bc3584f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x107147) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x11718d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe7dc8250)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xde1b435863) (leaf 0x134838))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd219c32863)) (.fork (leaf 0x14227448821) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da3945686d)) (.fork (leaf 0x2022043c841) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdcdb224a)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11d88a)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023f470881)) (.fork (leaf 0x13e2644b893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12d8aa)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xad21a0c6cd0e821e2a168c7a105a10cfe3d086c90f761e32193c7390e6e0c9640281568647212440288b886031e8418043218f6a1cec3c7431d898a126218cc89f1132056a180c6c90f6e1e32161c2c313450bfe315866285fb30d462542f998fe08c464040ff81fe282a174ca1507ea131417142e790d2283a172c4c705c7124c50a42e19c8a05a472341018202282a07dca0b148e03ea04fc09f0c22282a16fcd6d1b010b766ec81671bb50b5673382d485b729e428a42d789960c12168c6c905710b3e31582d1059d05f60be8e7085ab05f473742d38cba0b46549865e859f18ac32e42cd898a0c1a165c4cb060d05f6735817d1cd90b263a1874102ad0b0e42282c2858f282c318865c858b1e8432042c39086055a160c12b02b50afe4e789d514450af64428ac310fd0aee3f489b7125104fe09f8a0e85731edc3c642b59092055a155c30914ee0c12154c73b142d027e04f861314190a9e2888a16854b21f409e88828543054c223429f942e1cd44de89a483a728340a4822683771fbc43e41b7837628840e681b70e0506ee0dd81d30e050a764eb8a1685331524286429791c6239c51142958a9627ac506428f911a0a3a148c33b067a052a09fc13f10ca0a3e448815a851328342a4809d04390a1e354890b0d1d0a163858aa10e090a0e082810702b10a06506822714b6088a09fca0f10c204fc432427f866a0cc40a5427b86720cdc0a5427987a60f6413bc827117909d6187831502b109ce7468e9c83c7078c671427183c63382134c1e319bd098e0f18cdc84c3078c66d418f831e2fea12ac18f17f1093e0c78bf6847f063c5fa423d831e2fca0d1c1a317d908e60d18bea846f068c5f4421b83462f9a10cc1a317c906be0d78bce842f06bc5e64213835e2f2a108c1af1791083e0d78bc6841b002c5df41e583ca2dba105c1e516d9081e0f28b6a840b07945b440eb81d62d3a0e0c1c1167d080e0e08b3c83bf077c598419783be2cba0c8cb210322065c58941fd83222c3a0fdc7eb1421079e07d8a0a83c7335c0008cd880470bac01182f2837f2d1c5a480958bfa025450741af978605845e241a397c22f8c0aac6af141a05520cacbd114aa2f4a0c7cbef02ca2fc20c0cbaf175a293c5c2400b96e6002c0d681e5175206045af8b6f16fe002c0f280eb175206045d58b9117262e145bd8b6d03ce2d720c0cb9b17322d545248b56801707ec0fe81e516e206b45b181e316a607045a281bf031e06540d181af0302002c74d8e9915a9002e0058ae28303060457841af835e2bea0d1c1a3161106560ca8b18831f063c59441bf837e2cda0fecb73170507ee0f281ad01d62e545cb8b8516e62dfc5b78b6103cf2d3c5a38a43169106460c88afd02ba2bfa0c8c191160107965b2816316cd06b607581e316a103ae0f281e7035a065c0c88b23164a2c745888b13161a2c040758afe83cf077c59941e583822d020f1c1e303be06fc59a41e383822d0a0efcb2b00062cb20e0cb3902be2cea0dfc18f035a2c9a0c7c195031e2c5a0cac1a3032a2c1a0d1c1af03462be20d7c1af037e3a6474b8ad2837f002c57041af83022bba0d6c18f032e2c520c7c195031e2c120cac1a3032a2bda0d1c1a3035a3a5c74a8ad0835b002c56f41a383022bb20cbc18f03222c0a0c7c195031e2bd20cac195032e3a547498ace832f002c56e419583022baa0c8c18f15e606440ca8e911d1e2b2a0cac00b15b106460c08ae6831f063c0c88e931d222b320c8c00b15b5063e5748181940e2b92005ca0315ad00260048a8d001505fe0048a8b001505f60048a89001505a60048a870015059e0048a7d0015001e0048a6f001500160028a33000d05960028a31000d058e0028a2f000d000e0028a2d000d00060008a2b000505860008a290005057e0008a27000505760008a250005056e5048a05143d05665038a031439055e5028a091435052e5018a07143105064fa800a827f1fec003413d8fee001a09cc7d5000504de3e9800282671f3c001412b8c4a001a094c621000d049e30d8006824b185c00341238bc6000a090c5dd0005044e2e98006821f173c00341038b46000a077c5a1000503b62cf800281d7166c00140e9800e165c00240e7800e165400240e5800e164c00240e1800e164400240df800e163c00240db8006163400040d98006162c00040d78006161c00040d58006161400040d38006160c00040d18ae20022067c55d001103362ab80088197137400440c989b60022063c3df001103161ee800881670b5400240b185a60012057c2d1000902b6167800481570b3400240a985960012053c2c900090296163800481470b1400240a185860012043c2850001020e140800080f709fc000407984ea002203bc169000901d60b2800480e7058c002407182c20012037c15f000901b60ae800480d7056c002406782b20012032c1570009018e059800480c302c4002405f815e001202ec0ad0009016e055800480b302a40024057814e001202ac0a50009013e051800480830284002403f80ea000201bc06d000100a60338004804b0194002402380c20012010c05b0009007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x107e67b824e847f33cc11f423799de08da20acceb04351036130841f082a33a42068cfc882b1054685441f9a2a345a0f1ccb903c5084665b8210840b32cc1024417995e080a130c4c104c2105c656841f197d105e20b8ccc8983325c25fcc83097731b425ccc5708333124208cc33047b307c10cc1751819083e5d981be82eb101c0ba823d04322f545d8820e82eb05d46004407973a09ce5ba8b86832f2c340cb420b9616065a0f2c27303ca082c74141e583ca3a2a139c273080e082c740440783ca3a22170c2e11c86104471c42e185c23932138c2711c82104471b427185c2392a134c2690826375a134c2dd1bc5098e13184131ba9098e16e8de0849f093c131840d1a09098e20a8d12849f345468f423f847e093c2068d02849f1054688423f9a2a347211bc237047e1034680423f882a343a11bcd151a35086e10d8237081a33fa11bc4151a19086e68a8d1883c7078c10d841f198d086e20b8cd4842309c4108841f1989084620b8cd2840b09a4102841f1985081620b8cd08407098c101841f1981080e20b8cce83fb07f412781df17b208da0fec175180906fe0df823f043608445eb41bf82ea300a0cbc205080e06fc101819703fa106225bce3b099a38f225acdc31b8212d46e083c11b8512d64678a0e87b323c41ec8a0a80d701ac506438182be02741c0412d82c205dc0a7812c80fb057c042807c89671edc3c444a982be02dc04e807c87df057c1f744a782be0fba1d0c22b02760e841ca43e7806a0f9a1e8c15f07010ede1db8a16859f0b3c50543b393ae276c4ee82a114190a1e0b082868013132400483d10ad215f20bfc3b302fe12ac2b28574833f0674529819e81f703ec07f40b582c602d2252c50d142d128e3b48a0c86e30dc450744a180021f6224ec92b1421126e0028802893305fc2ba449790c6283a145c001051512564328a0e87c30584096436f86de283a1b9c373141d0dd61ba8a0e86f30de4507416782ce0f821bbc377141d124e0af807c89230574013416b82ca05aa246c00300d1122e24a8a148913126450a4487892e285213ec1610d1d08861108a0c8447088c506421f843e2832003c00704f908961128a0c890b126c50a4483925a2842240c17f13ed11fe4d48a1688fb00244fe447b9346285a23cc927142111de4d58a1688eb269c50b4473934a285a07cc0f9141503de07b8a0a88e3143c50b446f8cba282a232c15f0bcd118e3308a0a88bf1964505445d8cb6282a109c0090af9081e22f84651441077e1098207176e06045d68baf177219b45cd8b9f17122dcc0ef4207840e11741038b7303be2e2c5ba8205080e06fc1018197083207f45858a37161911765c28b8916e6077a22dccab04b632a218ccd990632366a22cc78b154a1e3a1a0c7a10681115e06180c10295115645b8ab91179114e617871518610aee15d8a1081fb03f450544458932285220cc419163d103e2078e608887103c72f4207840e2e920dfc1bf1695101e2038b58805300d401482ec88831fa4434443f9a920c5c6a5440382be0cd4201443598fe1de464044339b32224c6cd443191d2282a217c8d3064622e44038156885b22e4099835688570bac05482ec88531c8c0e8815b084f00140ac441f997a1eec65d441d991a323c63f8c8118e629b4635441b8ece28321c2c7b70f110a661798a3505dd08361e983c8835f223c4458a22835b0a6450b41a38c1e19620cac1430695063e1c28893141d03ae0ae85a48017065420d818f034607045ef81af00162dcc0758b7b041a06045c6400b841a06040d68b91174e002c5e0441b82ea30220cacc1b1832106c0ca8c0a883707045ed823904aa085e0ba8c068383085c20d8207174e07040d68b9288372ef41038ba317322e6c5dd8baf14a22eb2103c1c1171e2dcc0efc19116ed07060c880eb16f90646103841b083a07040ef8419032110760df8b4c8837101c5ad44198832282c58e85c71635106658d80531639105e66480071995105668380051a11104e6e788eb1b99104671884bb1c65103e5088e5d0786396a105ce7d02fe39fa0f2ce8500123a1a0d6c0eb1702079420381ad16bd03ae105840f037e03aa207c40716b905d65fe8bff02ea2852206ccfb19f20ada205c22d03ea102604788cd141d087610e8a0c880f2d5404f8b56880b2eb45d7867f0cf2056a201c08900f90fce2d5864087e31f9c434411b823605621f7c8390bde179a1f6ce1508c6385a1f5ca11125a2ad449743e990be283a1a9ca0d029a0d4a1f3c1d10331089e1138a0c87cb010402a81f287c72854262849a87bf0f0c50843dd8a26285a1edca0b079b1edc32c43c984ea05641e3c04505550f0e4dd852f142d0496505865b024a0ef6333815a877307540eb814a876f26dc47d89aa8757127c2558a2087532854257817109290e9e1da88cf0c8d0e8652281f6873b05bc09d81b503410e56115813b03f10e2601c80e287070a0c0ac803301c50e060eb807c86fb08ac0ea813103f10dee20083ff02950d9e25084ad14410d96183830b147623c45054363941e1fa4464883106bf26dc1ab435d941e219455a8866824b282c32d81250cb10d6613a82ec86af21845074355925228421a9c22b044901ae10e822300d60d461168158869b38544ad8e16869707cc51f81f6868b1a043418a22868717bc32042b59096)) (q (ReplayFast.packedGroup 6 0x1936263844689af024404a84d68c9703dc52580f88c93050c23c46438e76276c4d64637941e0de452083728c571ccc39d862a88371ed420d463180a20b5a2ebc3d911d2175c505462f808a03ea315c621141918a63ce85fb0c81188e25786228c4f16cc00181588c4b0d9445e46238072066a310c13104560d2a30fca0f0fc226dc173461d8fde128230dca0d044a291c110461980a2282a30bc13504ae07c230ac8d31171184e1df857084bf097c0f845e78f7609ac2f3855e8c231b2415c460991f6275c4d644d58f661352303c08f06e9013e0f3804f01ed181650b854f107a11d2301c9d908f507466178c31039207440ac43bd8cca0ef2037c19b00de06722e5c1f100e207d22dfc29b05e5169e084810b1441051e098814707c11456296837089ef13641ec838d1181137650785a7092d12de25b85be896b12d428a42dd896a0b7226dc4b709b510562c38414846f161c11b423f8b0e08fa0fec58709ed077e25b81fc832f12dc0ef4175832e12dc0ba41c1896e0702101c197096e161c101423d896e065c11e421b832e161c25b821a881b065c25b840c880f065c25b8407193103fe25b819701fd086625b81970431083e25b8197041d060625b81970301104e00584dc8417082c20942e184160b82138c20b04e1146e2e5851a8a2f172c28b4263896a098a134c4b51b7e09a2300c5cb1bd517fe2e58dec87ab153426183d504de15a410945fd82a20f822fcc153044917ce17c8c8c824b282c07285c3024917b624b8ab1092916a646685a88bd731fc1268c808bd3285c39d89db08f5179e39d8a0c8bcb2ebc3368bac8bc7050c34e81f886431cec19087b515461e222f0ce1d1c3e0d347028e088bbf38542d98e168bbb122c54184868bb70bb42ecc311062628822ebc22d04560f241b6c27505620c2a0fdc1fb06da02541ab40938122024c1ab45d5900e232445c45d3942a12bc0b784888ba3022c11681f88b9f10fc6ab45cd887e354a12ac17d08860b542e4400b896e095400581bd1839002e0fe800a8b9728546f283fb1bcd12de5e8814317a5082e25b8a14832f082c01e81968b9339ec0f245bf83be07022dec60908c916e62298c0a8b6b131422345b392e225bc0ad45b187620e922d7c04b092300ac248410f88de043c22f45ab941e07ec2d4c5fb06ad169e54b82e68b4b0acc14543c18782237c50745a3805e12422d0c09900fd06fe386815a832331fc3bd8c80830306440c081be8b3f354c2cecd291a79166e70a89711c2d06f661781bd186116660ae814a8897112c53b844e8b2f37dc7044595985e1c8c618459398aa31722c8cc7f0efa32022c7c09b01691636617871b1861049e443812710f9162e13e81568b1336446d3407f80fe124a2c3cce50546339a2c2c4c5090914e602685388b07063c0ac458198ba31ca160ca0b0c1e220c15282c108dd15fe2318a9b08b915f650586650c0a11ba2bdc52d08e115e650787e913960d5a2bbc60b08c915d650686ad0c1e279420d4573817a02fc0a542a383f60a8c5074571895e00e4175456f8442296411140eb82ae156c075456d885614d40ce42e582de0b922acc3fb0ab1158e36b87888abf1e24551878e8abb16b4075455b8daa1b4c0ab45598dae122a2abc171029515563dd809f08bd154e50787e909ad154647e88ff02ad152e4ab895902b513ae1fd83f5142226e423943c389d60f0a29ec1b9006a067a29dc52d07870f0c2394539805602fc0b684908a6b06d40dc815887a302141e843c387862842298c257026a066a297c02d02f21242295c903120a055a26cc8cf0782283a26bca0f11920d5a26ac6c90f361e42269c6d50f1113466ba8d8e898335d46c444bf9a9e3592101c2031a7112ee6928d38882f349469f4415882e105225ccc85193110a66428c9e88333164637441198b231d207fc0ff189505d60ba8c26881f303c613440d82ea3082130cc0f1841086e10d84d91b15086e10d84d71aed086e10d84d51acd086e10d84d31aa1086e10184d11a75080e206820304360984676440d881a349a101c40f04061304658440f880e12fc64d4407847a12ec643423d847a12e4638423d847a106462d423d81fe104462640ff843208f461b4069802e00640018a0b0506011407f82f700d108660ba8219184505d610781751821009e0ae804b004d09ce38d81c9085108e636a87b70f1106460c88238837f06445cf81bf080e2ed2107c191041e09cc5d042e185c2103a209c413081d14a67098e228a4f384471145239c263882290ce111c41146e6f78e008a2f37bc6ff45159b7a09a2289cd971b5914466ca8dac8a1f365c6d5450d9b2a36aa27fcd6d1b0513f66a28d5a89f3351c6ae44f7849e34c220fc41f1a65078e65281e289e7329c0f144e998fa3242271cc7b1921137e63e8c9289bb314c632400b8016310a12ac00b188108e65cf820e832308e40c88b7884732dd45c541e59cea079210bce751cf107060e08c2a83fb0704614400b8382002c61641df83fa304a0e0c4dd042e095411c81df03822f7226ec1fd182d136e0fe8c1483cb39dc0f2417d9cd205f2207ce57081d110e729844285c338bc17044139c5a0b82138ce2904e109a66e5826884c7372413142dd9b8e0b742098dd285bb0b746ef44d99ae6135e6b184d59a9a134e69b84d1881a348a127ccf5049d) (ReplayFast.packedGroup 6 0x1b440ca46e389b223242b8413f827e283a36fc00502b5189e23586268c9f022c071406d80da114209fc64f027d1b7639d86ba8d17022c34546ab941e223435546db82aa16d2165c27505951b660aa861a8da308bc1148a208203026c08046cf941a08ac0a6861a8d9b0c2c51d83068d97133c02883028cbb0f1432e46c7942e211c23d45879956096c65441c18b0e07043628c248383070461e46c5985e30c45328c1c8d8714ac2c5447988f22b141aa46c187be26dc1ba45fd83aa0fe42fe46bf94ce07ba35ec60f021d1aee3d986d70f111ae605080a506ed1ade05980ad06ed0a862a482a08b0b0fd42c245af82e616ba35ac05107a60c0a05ac5ef08c901660ac8351011e010602c805f008202d2359cc0b081e30e461d81bd183a0982358c62d0b8f10cc6d140538b8e014c50546af812207c2355c7e709b913a641884e88d5320f447488b68bff31fc1248c808bb7283c1bb8a4506f113a64db851689bf13a426f8c7f190231dc6358a6d18d1146e46488311185145e50b8473155e11da1d5c3ab0bb512d625a851a84d309a428d423784d2145a102c205046d077e0ef8c3c8b0f070461f451b8bfe146a16ec5ff1bf9093e16e8d9f1b6d08fe11f8587049e34ca352c23f1a5d180611f8d2c85bb0b7430042639b76098a34fc9eb0a9e2832162c0e10589113e00e844e8c0b152430245f993b628342a785f8824b038409245af817216ba172c2e5142919d650b89b711f626921fec3fd0ce911a641f857687db385470b83ed08d117b62f68a0e8d37028c0588448881f136c2074691919a22f207eca0b013603f2346c9d708ed14a64de847489f7276c23a44b787ee0fe40a54471942e0dec238449d936e285a22dc3f70b49107e6dc82628813153c23b42c59422152c34d849c84ef0f4c1d2416d919a09da07fc4b50a2d016e27d805b142a05cc25784890989016e50a8e2500b60b146f88a7b1b5e04d46c285e104f635bc4208d6108b631542808c45096e314463085c91816102445c816d0d3e30745b988bd11d22e6c0c082611876313c62e8c79083a17ac2728a5300b2017c07f8c891946084411f8c95193a081411b8d2f082613a4279841f1a6a350427c82df0a1a12d428b84ef1cc6140c72885290d1a2014354468d80b60b146f88a7b1b5e04d46c285e104f635bc4208d6108b631542808c45096e314463085c91816102445c816d0d3e30745b988bd11d22e6c0c082611876313c62e8c79083a17ac2728a5300b2017c07f8c891946084411f8c95193a081411b8d2f082613a4279841f1a6a350427c82df0a1a12d428b86a48a53016c1628df114f636bc09a8d850bc209ec6b788411ac2116c62a8501188a12dc6288c610b92302c204816d0d3e30745b988bd11d22e6c0c082611876313c62e8c79083a17ac2728a5300b2017c07f8c891946084411f8c9d040a08dc697841309d213cc20f8d351a8213e416f850d096a145c2778e630a0639445068c6b0d22022c5c286a30a5210643468d2a8d5314a46908d288d4b29ec2f088411ac213bc7318daf0a06394427d84af1c4a1aa4294868f1a52201c69040ff8b923154639841118d203fc35286908d531ecc2b1848909891a960458b848d3f13ec50a84cb0ba505b60cb8b73184a103c60e8181041e2e6c5cc8b850d3e012c05c816d092112de60584b7032e30f461f81bd183a3092351c21901fe0bf40de8c1c88131404272805b14a610240fa8243049604d446988cd141e09ec0178a150ace158425785d90cc917862f08433141d1a7e420827b141e23a434ec8cd1179040650580fd14760402020c04100aa07d2162c50109de1b2416287a10815191e6d1862d8c0236d416e440b803a00543c6878b0f762ab4035809b14190f963d083e4858b1b2402d801d002a13bc27285011416294c16287b50f421e32162ca0d06a2102c0fa80950116010432382c50c5a088a34bc68f0f1115be00e8015141a0d4404d856e8d2b25ac70b46938ade283202fc05d00c607d202cc05900be07d2323c645151e191a0dfc711037d1a4600e801506a202d404d84308d1f1ce439b81568d1b12e420a45299be234d42e7843f1a7a35ac6a98d7d1ad236446bc8da71b1a36e46d182631b6a17fc16e8dfb0c0214a2345c01d003600541a8844e8bc336641c58d9a8b932ebc5d681110bca282a294ca111be237dc7078529041605f42e482d5088617841384689938a1202342c25b07cb1e34556878a80b7140427284ef09f61a1402d81f704b60f941118a150d061312342c50109ca07c40f9822d141a096c22c8aad0f1a13ec3424683942a12bc34142238f1a1e2c3dd8aad04451a1e30a8325900e0c92342ca15095e1314341c6d709111a0605781588cfb283463484350cf731cc644404f809e14d22d4c9bd0b51163e2d48a0e889f0a0c2c7435184560d42053c447014e113a33bc83b107e055a33ac3370ce70a4c2d2467185921e22084c1090216081c141441d991e10746348c728647232441885d50646055a337c83d11d21152169c2d314150ede4eb83b68cd70f6441e84548cd306442c8815a88d311a4510466585de29c417646618396073c510465f816e02e40a5465d87762882014c42b0052056232dc4d9117919662ff8dfa8caf05c43114655864622e440382c88ca702441b1465194e20dd2327c5f702b5))) (q (q (ReplayFast.packedGroup 6 0x116238bc5ef06ad19f633e820483231c5c38c8a22822b1cac0c885eb0e362ebc5d68405022a001423140c7818e28823edc18104c11f666a087d79aae1d823eacd85098106b614881ac8fa714b404881f48fa3285426246b189a21ac2246c0450919192e6c98da6839b30bc0e68c308b67315411e872b0b660952196c09b0c950ca6077868e800f099c0e2800684871b4419683288483090c12085d88f9f00743aec09b00d504fe07380df027d1c6e605872b04aa1644139c273185d161670a85851c2d13ce617871b186108fe279823e83c7078c11f41fd89e607f210bc1e303f905f60be821689ff1d7427f47cd8eba35fa3b0c75d1af9077e0ef8760838307043b04211994608423afcc3b0ebd0e2612d83888ea71d4c50746c78d8e285a30cc3d911d2186418246db8daa1b6a162c0e7058913a62748a168cd70f4c335444f8036113a315c1db0c550f0e1fd83c2804f02e401347278e4e283a2aec8070ab91f2e31684d11b4518be50581070c5d1f2604e814a8f8f078404281f08953021425441e7808a04540f3441b941a183c20d4689813a025424944159b4e36146c842ad855a0a2a07bc09d01ed0e0604483808103025c040440791ba1a2212ac4070829089607f8da704a9015610e8055044911f64ef847c8f8b1ecc394878887830f041774429991210a2086c10d14150ca619483508f8736146c6449b851e152c24d815a877b1aac2cf40e5941603941de47c1874214b402c47bd85fa10422d4c9cb0b511c062e2870089371fb43f3849a8d671acc3af47639aaa1d8a3dcc7b50f4503463d98788819b03440668a208f630f7c1ab4119975e04545d64117975a045c08c44b989721052092c12502b51ebe01782ee8c4f189c506479585ba383225cc72d0971161e5c28c0b0f2a0bf400285868c83348469a843f0ed5044e08986408f57141427381f08f5305940ac47a5994208423d1c7290f3a1e3a3cfc7b30d1e1e221a9c6cf06a51e5e61c875e8cd316543344795970a302c17e84bf0b1a10123c9c30f0b7d09ce1398c308f0b354c3b14783811609d2194c3290da11e060ee81e102951dfe533821e8ef307cc52981f48eef0bf462f472d85fa1062126c72d04991dd66958d3c8ee7106439547719aa61d8c6bc4145828a1d8a3a9c9b70ea51dbe23180050cd1167e6178c3103a2058c38d4555800a1012297cd8d0c8d081664e8204810302042494035806a0c541774255883e148432c8e0d1c3a09c412a4119823228821c9c39305d514962cf8762809338542aa8e16805b012405c852e804f00b401343c584ba0f14292476d8f6e0e14554878c8407080c21f824c8ed712ec126464b8c96282a23ec7b908f91da604d81588e2708b438947678dfe1bd205ac7390169173660e85cc8227044c322459f9a6a348421f859e8c1b233432040b58c1a02d22e6c40d0b9917de14785f706b91c9e2fd87268ecb02540fc45cd85fa16e425f41459a6a34ac69e85cc825f051409747538fd20d5a391c6ab027d1c6e38d872302b517f609a85fc8e7b153c2a4847688c731fc1248c80877b0ef409285c31536118a389c09b044d1a8e47488c28af7285c199857a8b1f0adc14544438fc2163a16ac44305a91a4641388e90d21161e39e8712897f1cf45b986a2849b093425f44ff849a13fa16fc24d05bd05d65b9817484072dcc39e8202847b2dcc39e823c8437093439e8b730b0e086a206cb730819101e5b9873d080d08665b9821883032dcc0c042fd8e7a0bf2209c73d0825002e39e800b18a6319a0bec75302f90b563a982d48ec709346b447618e7a31423afc73d189d1d761268d6a8b77026c10f40fb80a603ea1e0c5bb07820bca2ddc8db0b761902393c8db0af10f061e087268eb7076c22c47598296115c0178026818700bc0618026821b099c08680fc8dcf0ed42b842558ea60b8412a45b385f231a22aac6e702c616ca1a9ca0d029a283411583530aaa08823abc2a305311d5637486fd936e0244507442988520812363c475158e1b1a030c061004a1a021f0c7e90df904be09783e08a53285c41885288ea7398c34f8e64849b357c4208d608493093412481588e9f283c41388cd09291cf662281db188d17ce5068c6b18ee17ca0edc73d03b628323a6c03505d91d2e01a83150cc91d2601a83588e8b19647064735807a0baa2abc1730aad1c561d087148e5b12ec395c4b908291c9e01e86408e2b0d440ac808f03f11c4e5b981d10b921a8a388cc5505f2317433d470f84ae1742386c4b1090d1c2626583028e0f2dcc5058b990bca0862382c351044d083e5b9820e8e0718046a043e9941e236c2fd83e88dff1cbc3988156848709d412185d8841f083c0c085e517351bf650788c905cd1bee25784868df30254048849686ab050c1aa4575941a1efc2ba46f58f3a1162379c205191232722d4c8cd0de50de62d48a0e80bb0dc402e83788de717ec43542058b0e081220ac587082908462c3821089e7161c27941e38b0e078a101c58704051bc646988c28ddf0f7c23b46ed8da612ca375ca1507ea1222193c807064d173e6a185ce8b27285c41e847a883b323420e84350b251ba61ef89b903e11b9e235846d02b10fee1fd8a148db717142ae462785f232222c2c46d0c4d1496292849889ab1ca426a4287942a161452f82e884fb0a1c36d827c832b) (ReplayFast.packedGroup 6 0xf7c4dc86fd0c2d0086185802106051b6636782c1141a1d7410642e3942a0b8c52f848486bf0a8c149835f141d1ad635a8a0e8d1b23ec34646d1902e285a2dfc1650631153e2a78605158e11ea184c309147a0c2a226c7f1142d06d60a58053065d018e2288a5b0899015e0318057043d05ae11581b502d5160e6cd85e10b050f3650585c5079902be507829b0b7e02bc2ed46b585260dc2303c4cb0d6912662b28498870f283c29983870c0d1abe149845a8c3b12bc3324447942a155c22344f189e2285a30ac1db0e761ccc1ca8a0c8bbb1c1450645bd942e141641e84f1815a2b1c2f444e7936e1b92261ca15095e158c2ee448b84ea0904047c08f0ef10d961ec8365147a0c22223ca150962122a036c06d088d12f625e84c30b4d124e3ee861c891f1cfc2de43c182ee0c3c14c432f898a0acc181432b886635c2129c5eb03a10916129824503e909f6506826b0bf1090e14d82f4820309ac08041bb91d206ea0fdc6cf079100de5088037095e2a1424487d081030a641e0407b919a07ea025c22b048500de2b5827d009612bc38c807b0a06139c27885050ac2159c542855702e2123c34186dd141a027430a8081006e1de4116832b031206143d5432b84860bbc176866509b2283c41888bd02ee0f640ac80450609090e116824306560cbc0ac4081941a027440c80810926283c41889b7119a07ec01a858a8c2b04ec11581f704b6088a2c5c6cf078f056413a82b10d9909f650584c50ad6012c1e38a85095e1c6403d84e70a0a15842b384890d06155c04482b90ef2096c120827d0f550f1e3488a0e852f12bc00a80170e9109f60c2866482d3025c259404b80f6012c0af84c50aae12bc375404b8ad61abc30a871900f6139c27885050ac2159c5428ab9009620f445e404b82d226cc4d788af05ee282c4038805064a14ac0254169915e201c40282c90a5626b432189cf141a131422c825b0f321e9c14b89731022175c1aa81f6809713141ec81610592034422c855b141a1b3c12d8799052e05a402581430b1609f411682b102b21b441e3404b83e207dc044814b00960c0c18282b10da11abe2b58615100e20141648ab9141e0d8c41889b70fd20b9c22a85ef0a5621bc4d646158ad620f430a458b81a21b642c546098fbe05622e9c2570d5d05260a488088b4b132c2e940978dae122203fc09700fd08ee4dc85a4846b113c11a823b1441169641e860880f701ec50782930a062a142d243798ab612ca03dc4e70a0a15ac2b085671062207c151807b052628444db8821103e0a4c151883106f120864668357012a208431284c4904309043bc425184a207da40fc50308b5207626385d28e13095c1a8804102760d2a328c709142d0dce507865106e5107662e85f318f21072322c5fb119a19121fcc3f907ee15ca068c55b01a11b9650b883108e516de2db897b0dc9206e1d887e4813328341dc83510131095663582548687236c1a14819801a09ec04484928c07285c39d8602902f1cec23d481383b61ccc3bc480b942e275c2c9477398aa283463582f90ee50b0600a80170032083214aca0b052a1524506860f05811e2e1ec83d30af91c262a482a68d47285c4db86a28d7f0c9437846a38a5611ca2f3c8270d45089e0a587810cbe02020bcc7a10f15051e508880b142e1e841808a0b00a2233441886bf0bce18c43848315061e285c4db80ad141a054c1598351101e240c22c81db0592089c0ae809d0136052c0bc83fb028d203e50b847308ee076c2fc480d85be1432405c80b150a132c2e9440792f2101a405c4cb0df5127e24f831305310f162b083c48d270ed414887e484830c3c18a8240861b0ac4187830c8583043c160409981321a4a368c351063e1b42404c16f0a6a06ca123c5af029509061238240886301442184547904e270444783e08427151c1eb82129007166c2fb85de84bf096c12f468f941a1a3c20d4147828e2006158815880830d44020815889f71e843c540ad942e1cec27d40a1815a0282196c7bb06591fd602383048dff23a41db40a18142112235fc3d907a622f21dbc3250a35089669485cf1a861d8427c8d9109fe144c112425f8d7e097a136ca1710560eda004c54d04da0022196c7a10f1908ce11985d885ef23a422a424b900a1bfa0bcc1790fe9091e125824702b1059e50582f7065a09d2085c10b02cd1ffe71282708d2b1a5470a47fd83c201f22d5c9cb0b55010604580408ff702ac1a8445f80a6014422f46fb82de1bea3fcc2b7059519ee62e867b04090f1625583c48fef103c22987968203282c082810082ef028405486cc81ef282c0bc81770296115c07b47f582ee052a3f9c25303f11fc623a8ac908e51fbe505810501f91fb63ce878a8dbf322410842498ef61b7c12447eb83021ee45cd47d98c021f62390c66d01c5017e02f8158899b133450a43e995760fa2311c41f096916ce6ab84fe86531cac21a85b2827304e4194459184ae188a0f2c5910bd609ca0d7c28f0e4206ba08aca0b173604520bec17d03c9045e08b8bae81cb155c24540e181c203923f3cda304c51f9605d82768e031edc38047e38d4a35023efc031033d162e2ad858a8bfb18ec22c413d827a056a08acc69141a315460e8c0b170a083c1308114868b2ebc1a28bac8b0f05c42fe41158b0e106408a471b80a6124238cc7330f3a)) (q (ReplayFast.packedGroup 6 0x10dc0dd41c787ea071a13bcd35087e13f20ddc43d060506de09d81ba82730efc0db413382661e8460541338f5604e40998a170f4209dc19d833d091e285213bc1390266285c13b856b142911a608383a78062038a13bc1390f5606045cc820f170a18cc31e81330c76285c05d87f704ee0e9c50743a5941e1d4c4db85da85cb0fec17242d7900e1b6a099c7ab041e2e1431d863f02720b5c50a8181173220f41808719074a04cc274880706f20b24234435f86be2842274c0bb0dce10ac01183b5054613a40488093141e1562274c25b07120e541414133841e2e140c08b9900022014099842b00460ed414b8351091e12a404283350f621de2247c4af041e2e140c08b990a62091a1d2c83d0c7e23a446142e9820a193a16bca150f56083c5c28a0d03022e6409c80bb0e760b5c1e9850505d223a44ed865b074a0ccc3638a1085d3283439d863b091e283c36e80d11422240c27482e88bb720941ab4505908e20c440d8a0e85af15ac2828a108147181c1e9805101460b5a215c039095e0ed4215437985920de22e7c65f01c517362ab84868a63155c29841398b9e20f450b883b142a1eac1078b850c7e1734474863311761edc2ad878903b604e42bf8a0d0a9104e630781390cc5173e47487ab041e2e1431f88bc8b9b23a441f88bc8b7f307422983728b1f10743d2457f904e2104507852d054d0f762b588bc854f0f7454282a68aef28541128a850b4915664db8a1089f3173420c44f587f61a7c27a877c89d71c3450a44d980420562261c5bf0b05129e27c8d351a811296353868e84c3083c13044978526184a212c42503b228340ed86ba884b109450a84c508c111e629a87f088c328542578488884b0fd450a438b83b228321c3c6270409013e0d3804e86ff172408c87a908090dce6128796863b02440fa87d30ddd0bfe47d880a85fb28542b5822485e7025432942f188f2284210fc7bb0f66087a173c4970bda209216dca0f104e0b9a161cc7719190afe08c876e8347282c3df81a2857b30bc618871f0e4a288a0f5c1eb1421098e1df8a0f09b220c445e4225844a285211cc3df0dfa0dc2112c4cb094907b6418869c83d7050c3248ac7090506e602381b9036507a61d084af052e1e4c0ac41cd85661b2a0e3ca170a920b6a0d6c1ad142d055e0ab83251041071613a84cf0fea0db2030c30f00c106de50780910a5a1ad20d0ca170e82202a0cec8bb158222e20cdc8d31059050650b883d09d5042633b88bc819b15fc50540cb861e0c5402c40c5908a15da057c10908c2119c2d34079895e1d2a030c29b05e1017641886748047076c0ec82390dda0ad4011805d09661b2436b845904b6284425788e9117a018422c800106f218e42344061877200bc419819b03da36146908c9505f208e437682b509e231ac25986c91816065c0e08c5518c231dc64687a50c02178400584e3042e116447488bd028237c46d78e251c9e18fc5c287990d2218e4463820f1ae211a435981570a561c44161847b040a381415f86950449017601181db04721bb415a84d911d222f202bc3fb0639008e0ed84b3095e07640118a11075a0e44507855909cd008e0ed84b30d92302c0cb81c1001612bc712845904b608e437682b50dae1edc0ec8e4f05f2325469084c30aca15a41cf83a3004600bc3ee88330b46066c0ce82ed0bc2014c0d481e903da07ac0658c1d18aa28446f88c2518c2137c10b80570d46182c2534057941e35c41c383731b0a0dfc03084f11442038c63581cd00f22e1463b8797041e323438882610f4a081417e86011a521dcc2e78d430ec213e46c884ff0a26369c11b82ff02ae14ac161847b1c0a1a7c02b8155036e133434184251c2a1484105817d05aa09c470e8e0d0cb2098c6d18d8d028a35e2011c1d503ae130c1cf856903b612cc36484af08b2096c11c86ed056a1b5c0a5800106f2008c2f784688047283c057829305e6008c2ed80c500ba283c14985db027606840e381c5019a1c1435a405d82b201741c588e90c160f0c2c782bc85ff23a4234860b05fd130e0ed87b7098520ce01787dd00520672416c32511751a5e3d986969053007400f82750562131436645a382e6168a412c2a30dcd06ee0ec834a8237183c4f281ba818f0094058811b018d0326505860f11d21ed423740c78192031a18cc3190006160a411c16f0b21208633b8492903f285c41b86a2903b285c41586a29033285c41886a2902f12bc01c842a8eff027c307822086db0db40ac45f98bf221f232dc3ad0cb508763bf821c8a13076c28448118c5a1f563ea8da48a13142423d48038ad61fda240c8db138a25dc3d384808fef0ccc40d47f184d601440d942fb8a920bea3efc2b5142d1f76017806e8a9f055c2e280ea83bf077c61781c1032e302c5318c3085f7153c50b4099802202620b3c2fb02cd01de506814d0c3601dc22547ad9006283a37dc81d142904060808a0a892723f424944a58df6285223ec98508f904fe074813e87c30f8450742db942e0b6c252447f942e11fc56184728efb26ac50b407f816e01fa247c84b091d16962d28a148a8f151c50744078f5a101a124c77d049112a60eb84a8816b20b405a45838b0636623d5c7f70d650b0e06b80db142e275c161475d8ad628523a4c019002a074239fc01f00360742298c0390a611c1604a84688dcb) (q (ReplayFast.packedGroup 6 0x302a33fc1e5081a1bcc15fc67f057d145e28b8a0c87cb1b241f2480b8da61e22394cb850e521cb2301c8fb0c051fde50682f918d631545c284b90e561ca62c684190e5203a420247f18e5a16e420c47eb823219fc26147d39c3a0d3418c47cf85ba1f3a3d4c1e50fa61ea42dc83948fbb1964293834d1c091f6620284188fa71d740f245f38dba1bcc206811908c507966348c73141a1bcc0f286dc8b7f13342df43ed9c0a0fb43e945098a1217ca291ce0902fa387c29141bd841606f235ec8e90d79046e41d811a87770c441dd82f48fab366c2c443199c0a387470f8e151c2e166c704846d0631086e10d824e8c5f282c05d862e8fa714843e947cf84161f3a0dec52302f905d60de81748f7b37dc3de47d384161d143e7c17d1c3a148e13882d4849f368c12742dd85ba148a3e6c2dd1c1d196632c85228f7b196470745119b2636a2271cd910a2112fe25f84e289bf12fc26f400b8016137a209c41309bd082e727820a85c3393c17042d59c9e0b523cbce5104151c9672882e08a2b394416a41af911606ba208c515141d06a63928a0e813320f40d4400d801a026210ec21d14190e56207841081b312b41ca40d781ae0362207c20f081d05d60ba879680ab1eec02a465185be143a1b4c3690ca11ee641e82fa8f631a9417b4243861e090a0a0ca150aee285c39981410df518a64668628890712c4241404380861a5231cc00b0c711eae2ad8384846708cc13a47178e2e18f233fcbaf0cfe2eb2118cc81046231fa3d4c7bd0eb91b6e61286da8f331ccc50b475f98d61d7c506477b8b46052a11dc733047505260a48158835b285c1fa856b03591dde6b887d68ee71e1431e476f8fc619ea3b4cd290c9d1d7e3bb875e8ec71ddc3de4417882e1262327c5ed0c9d183621f87d8807b00e401e860c80ab1ed402a4761941a00543e7470587de17bc43a886a8cfb307433a840d0e0912e65068c6b05f212e218cc3191bed19ee21f87d68c5b0be433d445388a61ddc2298c950c5a135433e8c6b0ebf31cc3aec2f90de518b662a86dc8a33146431645139a5634d40a28d3d1af218f46c98513046e10cc6d345158122145221ac43518aa10723a9ca1509960b8a2bfcd290afd156669584168a33156428c44bb8a7e147c25d472988321cb42e48272861b133c02883d306191c9e50687690bb91c9646d87528a7b05bc257853c8bd3285c42185e88e3f1c5c27f45638f6e158a2dfc20f0b7e302a047c22d011d19d660e86748c9f193c38bcd351a7918be50583d30c5d17e61a885dd013e17e2126c41904991c461dd866085df1764177470d941e20e438b422383b6088a382c7770b72103a362c74309f5081e0598206841f083c3cb875f0d8a0982380c6b70d721122377c8fb0eba285a36ec7bd0de6081417c869c863318b418c8da28db706f43cb46cb87ee0acc2da46c7898a018a35ac32507011ace23083fd0aad06be4478191035d117e36a870087e71e841f944318862117a353c27b0d45081e10380b102151a9636a876c8d4715240ec84e88d3b31a439640e5942a12bc0724695898e2022346ca0d18d60be463986de830306043cb875f0d8a1f6a33ac607184a1d7c2df8c0b0fb50fa61f48a0e8ca7103c3bb864988a6302a1f4c7e913960fa4393458f8826163a26dc4bf09b6137c2f98648850b0a1450b41758c0e05d2327cd590ec118f66ac87cc89ff356427f46019aae1f32253c6a5094d17b63528d428b8f1804253457f8c02350a108cc8b04210816645820483bf077c630450983be318a005c1df001507060e08c6089b7070463144bf8382002a208c4bf0821106625f8418881f12fc62f420f841e103a266c20f09b506060c0840e890b12c4266848489cf171c50a41a98afe285a027c1a9009d026600a809889271a3450b42ff85fe285a19ac4e7142d08e64db823884c70ed413140d981b2207a02ec05d142d0306060833481eb014c3dd80f508b90a9e1538a1685fb0fec28442f78cee0bda0f1c8051076124a0cdcc950f3a1c6450b855f1a42066c17e8b9b0302136c0e081e30e52116217ecc950f72078c0e081970c7a302a0f1c5ed03c5066e3ce819b0f3a1db422c86d30daa1cc447486770d7d066e5cd818109b61acc2df84590e621cbc0cd82fd15821a1a0cdc2fd033518f6364876c8b1f137c2c741e383c618f43d246498f4a078a2c7c58f03c518f663185f28c73283463582f909c5181e0c084da8abf325410b8639001617b430384df18c2315431e86490f6a1ca42af46498fd61aca31ecb9b0302135435946398382065c26d8c0b03020c045cd4627941a31ac17c82c2886b2834634843505850236082808d01c5181e6358a0d00160be427145ed8016318c26f45db8952052a2e6c28301c509563698384847b08f412a438191a6067219ac3350701171e25785cc8653024429681dd83ba185a12ac32904a90e9e2e982570276056414183a6884f172408c84270809156626885c68a630a8c3f486e6838f071c50b45199ae213443ea43218642285a222c6d708890c6e18d830a8a0b211c50b44e98a5a12ee153803707ea146224cc7631a6a12ea09cc139141d123e0ed81d90f02283400080d0886f282c47481a2875f0cd419e849d141d0e5629b8259075e1262142c05709cd040e12b839481df040c077828484631dec1188a0c8377) (ReplayFast.packedGroup 6 0x283417c8c6b0d5631545c282c110520d442cf804f1086284450b804d141e20ac4db86ab142a20a42cf80ad141a0b041a88d6f170a133462a81c10c4e32543d28599047e09dc16f83d3098a34d42c384af05f231ac21983fb1206015c37d83e30d0630742df8c5d18e61bcc3f1867b0a1e035c0ed82c900b2283c5c281450a4a12e40d488db0882098404a8129181606fc3d0818b0bc616da02ccd790c960e7c46683a300b2076c0d486890369016602c8641097209840608c0a81af013450784331ade210c5c284cd18aa070450b8a11136e20ac0568627192a1e942cc823f04ee0b7c69a8a0d05f231ac50a83fb0df616fc62e8c730de61f8c33d850f095e0f8c2b28c1d00ae05cc26286830d5620a42cf83d305820f547128475070a1e2427d869f17361eec60582190db212e41dc81450d960acc6bc814d0d9a192c1b683110b920e8c101810d09a237c41f6404f88e611dc0ed827d1042013c0a2804d1ade35e469a804d1ade210c5c284cd18aa070450b8a11141e26dc41580ad0c4e32543d28a0d05f231ac50a81db058220a41a8827d10421f8c33d84330c96166411f827705be143c3a18741119a01643208a0f1056110419282ce809f307450b88431422283c4db882b08ee273c4ea8c95015a283417c8c6b0d5631545c2872b0972207c02740c18316061c3b283f280b3389421984d10fce09a46c284c1049e146a027ca1118aa2e142dc84f9080e10141a289690d3225d41f5404d942a13c4506882d0b0e013406080d6809b282c2788843170a133462a81c10c4e01342df8c5d0d1a166411f8c1d141a0c04605826118d631cc41284a7142238145cc804f192a1fdc69585ed0e3e1edc07080490986031469084170e2e37c46c287fb0b1208dc29080591b1a1f9c3a28e1d05c205f416a8e2504e1035e2ab816a80b319046bd404f895e03143a5404d908613c4027853d105a28340b7858702d6282c25783ad034e1bdc02c84f1141a013c257853d02a60eb402681db01ed013642184f1141a2844027822502de12bc02b85870a7a20b41d680d7029601341d185a2834f01641c281db02de285c02b8a0d02a620f406280f70f26014c1a886950f16203a0b5c0c10eb103de06288e907b61e4c04f85dc80b31edc42184f1141a013c0b784af0b0e14f441683ad04d6069c0cf802f0772052c02c84f1141a20b402784af02de069c0cf802f0772099406c81530012131422286f701ee05ac210842308ce0d9207bc84309e2283450b8a11009e161c41684af02de069c0cf802f0296057c11283ad0a7a015c06b874107721edc0a984310746085420140598f1a096c1ce816f142e015c506883d018a1e4c0f48059001a0f7c39e40d782be11fc06b8370809f28340a984c5105a1b24196830114160f4c028830d01ee06cc505858708ae013a278ca11142e20f427843658bb20d941a94431895e28341d683a30e161e4c1a881590efe0034218877a86e30f7c1d7808903ae0dc2421ca170e661e7422c4837942e210c481877c834717140d147d590de36143ea482d85260cc20bac1750b7d20763d084588fd312dc23047cf9af21c1629785228de335e44164603942e236c41589b70fd22074382855d942e20dc23d4523883e09a428dcdf10a450de63018a16859f21bc28d41b58e860b242ad815d036a1572062ca0b05ae285c41e88e90de220141648379142e282c47487b7018a182c167878e8f9b285c418865506691e2e1ef808e8087006402145239bee1f343e787dd069a082c7028522837b13440de42199816098410c8c1d0b9204642658051014609ac0a445df9c2a177c02484230f160082422ca170e661bd241fca1713ae23ec4db882b0ef906f66f881bc907735e43e9cd850fa520e6260824f0f2920de563847486630cc422d47d39b1a06f63fd851101fe107c3a285270fa606f2220ca0f136e11023cac7950f9d20d620f8d8d04d20c62207c40f18e50cae323832b0f8508f6605823c8a8315ac143451d8a3a150415347a38f661e8a416c5891b1a107c13488118c8e1e54293879702fa145413887d31be1202e05a83268f87134440845118f8614423fdcd8509c505ae09d816a86e31de41ba87fb06e11b76506873b0ae917ce0a38c0a8aab2e6c5058c55170a17cc36e85550de515f650588e90af9010e00a80428fb31d0c422847a87db08dc3f383ec8aab103411885548bf317e4506430785660c1a3c2cb85041e0c04605472984520942385c8e9107a1afa231cc551736060462e8c7314162e1438586f3040a0014231811908311c2e0c08c5d170a31cc379820504621f62362c27903f5102e205858a8b33070426f42238f42088c0bc434180a61c2a193c7b307021ad4193880a857f1b241a086c50d69034e06a80d3085d079e15f8a0c81fb03f40f38158883703042cc411183b6076420d40fd9416044407e467f887e1daa2fbcd291a6a34f42fb45b9983a2e1460582610b7117de21f878483cb31542df8c5d183a302c13081e482b717dc0ad45b98e5a16e439442bf98aa2e142df8c5d18d231cc60e867e842331545c285bf18ba31cc26681c1083a1b7c10882bf09f1209617c8c950de5035e06b87aa8cf32e6c36e87a9175e2eb42e4867904e50c661368e050866191c3ca8df10a4e0c640de48218b7e31746398c950de5207e1308b9b0602))))) (q (q (q (ReplayFast.packedGroup 6 0x2e1413085bf0ebe163460e8b8504c216fc63583870ebe0314207404f886606d2026c04d142a013c0848a0d0d460ce419b818484d3161c353404f809e282c507804d142a09a42b5869084d30a1c02641af851e1c740d742599ae21dc2127c05306a508fe1a8804b0e9904260268109050d06fe6c281be8213013c505804d142a0fd4262856b0f6a12bc34181690f1a1cdc30788e9058e0f34084416b98aa05aa112c6750c0e1b6a111ce1f0ffd086e70e82e08433387439242159c3a1ffa105ce250f2d080e712820a83ef16cc27141bf89fe138a0dec2df09c506e62d9850c836b13fc28741b3893218f20d8c4991af506a63dd81b1068105ae0b587a8834f15ac42240fd81fa282a0c5c7d9142d061e35e8a0a801b0074006416b82ea194a027c04f142a01341fa816b141a1314230817302e21a9a0c2c04d142a12bc2ab8179898a1baa0b5c04d050e2854262804f009a0ff41fa856b0ace15843d187b30a5a118434186850f12155c0ed87370e72022409486b503e2061430e415b8aae11820a2c153099e06e2094c241091604ec0fb404f809a28540278037050d013e02787a3141e36140278d6f18aa28440948a15009a15ac14341299b5e2e1426681c1009a28541fa8e25086610fc69a8e050d2232542d280b5183a16fc19383e518ba10742c78d2118161e9427e870304c20b7c3eb86790a1a1494378410d941e233441381130e4503de0ad8a0e81af283c4e5882f0885031639f84268183161406f87ac80b31f843b3404f809a0a1c0268577142203045078827119a22e402785fb139618a421680ed0ecd013e50a804d0182283c69a8b850b7e30742848c5518ba1a346358c73141a0be464a86f30fc635bc3b78639047e09dc16f81d9119a09e40b68691173636bc02784330a920fd426288290d06175c0fd85c9013610343f882230e56302c6f885131c4a0162060c04d0ad6285202ccb8504c238143fb81451af2192c20f88111b0a3632027c04d006e2852026c04d009e282c3488d71142e210c50885bd0cde38946d78e05087e2e142668c550382189c50585e5173205d462e868d1a4234d438187d70b3207f42e382df18d631cc50682f91422325418086f3181614943838d790fee19040de404f942a131421f8d35009e35c40268a171c4a210c50885bd141a0be45c284cd18aa07043138c6b107a36bc25780c10aba27544e7805907f6015c37d86830ac616fc0bc8c9508b22e6c26d8c0b0b721e9423187a709fa1cac3b782df028a1fec6bc85110a461f0c320845511c60af406b4059942e013441e88431422013c060855d139e27542de8a0d05f6285425784c51ae2283c7128daf08e614ec4d9805908aa19bc33588e30bae0af464a82bf08b2096c06b815304d60e742dd81c480b3013c0608843142201342de8a0d142a161c25784c5087e20a469a8d71141e285c71282f9170a133462a81c10c4e31ac6d785991a4201e40fe835109fa016416f8023192a11645cd87a50f421c0c60587d708c61fec2928d790a22148c3e186410e5616e420c815304d6031206bc86f1b3636145cd8d35141a0be45c284cd18aa07043138c6b0b32284460e85bf18ba31cc346823f04ee0b7c28685550b721dbc39587d5028a1f3a062c0510b922022060c843142201342de8a0d142a161c25784c5087e20a469a8d71141e285c71282f9170a133462a81c10c4e31ac41e8daf0b3238140ed87410e8610bc690807903fa0d4427e82df00b20f7c0608df107f61bec2df8c9518ba1e9463987030de61f5c2928d790fa503066b88d35087e210c5c284cd18aa0704508804d0b7a189c2cc8a170e8220f43a1842f1a4207f427e82df141a28544148a0f00f20d440ed8e2505f231ac6d78e0508ee09f42df8c9518ba1e9463987031be21bcc3eb8525107501665068779011e02242c583c70a9a150c09d83a10e5209642ec86650d9a00bc159814a809f210c5088a17009a389450a883d105216f4506816d098a175c027890507f610fc3488b9b1a6a10cc4db82f9170a133462a81c10c4e31ac6d786fb0b7e325462e87a509b631cc13b86f30fc616cc02c8a17107a10fc5c28a151c4a20a450885bd141a05b426285d7009e0fec37d85bf099a12bc64a84db18aa070431387a504ee34d417c8c6b18ba31cc37987e30b66015c4818691173623342198daf03b6195416485250c02143c06286410e5603042dc40c5886635ec325841f04d20c646c28d8c80b311d440e887b0b7236141f7872b0a1a0c8c0a286410c0235ec3ea8704809f285c41e843f0d222e6c69a816d119a10cc50889b70b7a283417c8b85099a31540e0862718d636bc2cc847308ee1cf43e681db0d8a348413e8d850b9207f433e84f9192a13f4639868d085217dc39587030c0219042d9850f0faa35ec41a404d809a283c2198d6f142e210c50889b7105602b45c284cd18aa0704313804f1732282c2f2817518ba1a342cc823f18d631cc50682f9192a1bcc25382df0602302c38387f71a56193c2878a151c4a1edc0708e05028a13146bc864b018a190402c84d1183a1f9c37d82690bbe361441c40599ade2e145cc8a0b0bca05d462e8c730de605146bc843f1a6a038450b8a0f105626dc35584331a42190426887e704d223342be87ad09e6086c3ca404f942a210c50b8a11009a283c4db882b015a) (ReplayFast.packedGroup 6 0x30c01c83b5095e07d41218a0f0aee20fa0fac16f0a6a0c040cf41bb87be058c1ef80c30ad614b45078531028e208c265816f028613ac178416382c6285a0d0c015003600740204157942e021419e80bd0ffa07d410482a6818713140dd8a17142201342de82ff141a1d043a1883f141e161c41680c302ae106c0d040c3807a013450881bb107e283c41685bd141a161c17f81db142e275c41e88fb08ee0f7c1d684c5095e0a5c3c983510ef202242ab814b018606820ddc56b050d04be097814a8343282c474803d095e284402682d70ad60e441cc86ef142e20fc2de82ff107a068436e8a0f03b61d0c24986bf0f261d2c1ef808f02b207a412d82b9088a10e412781ba85af284416f8a11009a078c16b8287142e0b2417f42df85be00f447484af1422013414382f7142e20fc011883d141e124c32d83df011e07a40c4848685ef23a42578a11009a0a1c50b883f05fe20f450784930cb61e4c3a583df05d60d4440982930112139a16fca0d050e16f20d2c039085601dc12b84af02de069429a85d103b20b660118a168273283c13d813881571b040558238858b285c2c386e50a2d033e507853303ea033c1ba428981561042129ca1708ee0ecc158424b907a285a0b1c83d0925049e0b187f9024d08ee47485c30c1e198a092c57d0249036e50680db094906fe5058a0d0c1e0f34347418d941a15243674185942e276c3684117942e1cec4ed88310ab901d603a834a8227285429c84b70ea5043612d878e81fb348421f855f09f9008618480210d0103de35d846081db070420e82c304a60dca074c8cd0125039e09a857301c5035e36486d70b2101be2578039033100a612b8039095e01bc014819e818b024412e853703e9020616c845a80b3039c07480f6807b016401e85f5141e2244466882706ba284202cc03d04762854040856b150a284402c80c5098a1a0a040c23b050d016644888cd104e18a42d4819d01da016201eca1102261e8c50686f50e621e7450786450bf600f43148827119a285425783e901ae272c2d587670ab6043404087350d4a03b43c68165061e13dc0ce87bb072603f2089c23b142a0bdc2b586f50e621cbc35a879d022e17ec4668629007a044c0ce80ed1422013450a861d062e126c1254117942208ec50a82f7150a031434184c4818b08ec50a879d0f1a35c42b586f50e621cbc35a823b142a1db450587bb009a0d345c284cd0f46061464a8d21042e15dc2df8c1d0a121e942e380790dea076c506856b1b5e2a142b38561006e10fc6f8811702e205cc13d82df1a6a1c0c3eb80c50b3a1dc40df8511083e08d41628289029a160a08bc23b142a2a142578489098903165cd8a0b170a16fc60e8c95142a0314605818d08a618742068313022d0bde11d82868497272c026855104961d9a162ca150ad636bc01b80ff0cb2082c0be8515042a1ef43238d851b19092e3f082c484771c6450b419b83361e8c506419b942a01dc0cd823b049623243978731064a179c505424b84761cbc0cd8a0b00ee092c2b587b0849708ec3998a0f03b6071a11dc0770336282c35286ed05ee15020cdca1103361b5c1fa84c508c1066e11d80770336283c41388c90af21d1c3a88790847716bc13442138ace13241094235898a1aca0cdc19b00ee2a941c087ed100e092a0cdc56b050d060e50a80e5010615c203bc0770e32285a03bc7a3142a0a1c54284af00ee1db404b84c480ef08ec50a8a0d14160a1c2b08567150a140411a8a7b0a06050460e8b9b142237c40c18c0b0fb601dc1a68a0f139635bc6d78d21033632540a08c1d173619d428487a50b8e08ec4208a0b087e28546c28433101a34d407f87030fae162420f8659041605f428a82150f7a191c4148d8d0ee216743af86ab0b3d01de508823b142a283450582870ac2159c5428501046a01dc5074183847628541438a850a0213bc505879b0d922854262846103060afc20542358b5e12bc01c8339077e0cdc309827b0c3a155c1a7834706220c4c11a812f06b10c3650a8401075108ee11d87a3141908ee50a830d0646284441f832d0ad60c64191830d142220fc196856b0d2234d46c2823a86331a44505423b86460c34508883f065a2a1411d86830fa108ee5cd8323061a284441f832d0ad636bc6f88433063235bc0cd843f09fa203407f8141183a0c9c60587db0cea08ec1a689cb104e348464a87c50a121e9438187d70b12107c32c820b02fa145410a87bd0c8e20a46c687710b3a0ef43af432d86460c34508883f050d0c9e19386c90eda282a193c323061a284441f86c909aa1e6c1fa8549098a11840c182bf0716102a191ca15098a1c6450b83f506461c6450b83f5061a131418c8a1100ee0b8a191ca0b0d061db203bc5610ace12bc01c89cb0a920fd441385fb0f3a23343d188290e9e1d6c13c85ab112601dc1e4849f0ae20eec06e82348633285438c8a170d450c3650a8a0f0e32285c35142e18eea10fc3b842df8a3a285a167c27f10350b1e057844b0d8e0534400425984b2285214fc905053d0b061a78368857f041c01983150919088e10a8223069a38142cb42bd90520f2213ec0b109b109de46485f110d509c6159824684b313143f4400b83be002a102c7630eba1a7410241b58b12144421982588347239c23e418598d6283417c84be8213068c50540c5983a)) (q (ReplayFast.packedGroup 6 0xe441cc8565005204ec141807b09ae11a40718351015600c42698602805302bc06182570076284429889b70176028c1c8802901d211a2014c399008e00ec5088117141a26dc04680c30952095c29880bb0146007c04f8351015600a436b8557000202f40ed81f9119a024a05ec4d30ce100a608b8a0d06a2030c12b8531136e028c00f80bd0722030c29889b70146007c04582f301261be40ac8029115a21d40b280d70f121e3441b828f02461d0437082c90b8203aa05ec1ef03f2076c2ae833509a621d429584dd02420dac371886a8163284401d8047022e283405e407b81861b9c01c807a815f011c01d8a11022e28342c3808d018612a4262824702ee116a055ca0d0f761edc3f7828102b2076c0a68605043d02361cf80470076030c051801f1422045c4db8531015e137443a877d07f613141714047808e141c19e838f018615ac01d81831422141c276850b067a0cec19980c30336095c2b5801f136e14c41b182f3088e04840f8861706aa0a440ae852a808f030c2b580470fc900ee0618a0f1006283c01d839f015602ba01dc08d007502be50680b0815716f4508408d81461cec4ed855d142100ee1e98719141e030c05d85b10ad2095c1d8809108d20364506803b03b6185406780ab00720232055c15908561ae401880e30b4e12f418d403b941a030c50780bb0b6215a401c80c301760ec404880d90075028e41e80c3014602ec4208a170ad6209c50783d30b61028e0518a0b0f6e134c12a86768147282c3db88b11082030c0ed883d142e066c05581610e6e28340518827141d02ae33b80c314161edc45886d50b8a1e34319845c8147095c50b856b141614b42bd80a302ae0ffc22e84710aae15cc38d401f8a82285c05580af0e82007c45883cd0569007e50880c30a82285c057873304ae031c30a8095003e04ec0ed873b141a08ac1a583df05ce059450787430156282c3db8531074a22b445483cd021e11bc164852b025604f425040c7803e283c0618541142e02bc39982570e7628343a1874103b602ac50587b711d21bfc1e6846f059212bc1da803900020d64045870f023a039a00fc0af0186150450b8a110e661cec50681db04ae0ec43a187410156282c3db88e9079a11bc164852b003e0004162827f029615cc2d086bf03d102fe04781e8815f02ac50587b7018623a4237863308b102b60ed873b0d9d02ae2a080ad141a16f4508403b84ae0ba450b883d08d2038c37a845900760f7c12f813b02b202ac508403b889a11fc23a83fb0d3e0b1a018c0c3142e00c41798a108063030c50b8733095202ec41e81db0e821d0c0578031005600ec50b87410e860c9409a814b000203ac029832e806300c401582570c2a07c40fc815907be08a450881630b0e12dc103814b055e1b1a057c257064a041438782e9026a00ec01588d30296230c00088e901f603aa056c0ad0722150450b80c3017600e405780bf03b61ccc3878a5305d102fe05d803908b2096c17440af9422030c056839f072202ec2a080af034e095c0488469007212bc50b883d0b5e090c1c1835102760e8430a81ef07720f0c33940af818602b41cf84a904ae00e42b285690722150450b883d0176283c41f89b70b0e16bc1388247096e0a2c36380af00f701ec07140ad8a8202b45068a11017b02c450b84c50186283c12b89b7107a14c426e88930d16233438683a5012617f43a08615017a1bfc31783c6817b10ac10640b18b0e030c2d782ce815b15042de8a10815305cc05f84908147076412b856b076215ec296801f02ae0dea023c3b5018500fe33680e28043095c0b7839d0c11007e05f802b04ae024439040099422002450685bd0ad61d4c1fa4009942200240ec8a17107a076c06182ff0aba1a7c0a98539001b1b2c1dc40098186050412b8539020206ec2c381ad107a007c00a801b003a022c2e8804107be00240618141002a007412b801b00820f7c2c3853902a60e6c1cc839705ca168439e82088013003400481530b0e132c061853904ae05bc0a584b70d960acc2a1873d0d8e0c2c02b82e5032612b41d18391018d007e06181010376161c29c81ad0012054c0b7801f099605bc0518478803f011c06181010376161c29c81ad107a054c265816f0856284417981ff07f612dc00f83f90042050c0a080c3020206ec2c38539035a284421582f3056220f40a984cb04ae1ba40fc81f501520ac441e83fb07ea12dc27a864308e6057c224821d01421a6c3a080b3007e0c2c37f838d06ed02a615082530d8e0b940588399061500861cc8397071a13ac05582bb0e7a1c0200fc2b1003e0c2c01080a90d3613d41ef89b7075e18da023c535015a00c4023814504ca02f40488085141e052c0a386cb065e067c2a183cb06cd02f6061803111d214e412b80bd002e12dc1fc807d038902f605e839b073201f408940bd808e030c01884cb04ae0c1419780250ae6080407140ad8282030c0ac810302760694508400d817a16841cf829105ca02b439e800c818f031c07142098d96052a100c39105c501f61cb838d00fa038c04f866d05a507fe15881530996193436387b901621d043a1830b0dfe0e5c1c686b683eb0ac410081ff0b6a1a6c25b830b072e01f20d2c2f3034904062658a0b0c5e02ec051805104d604040a441bb83ea06ec50841f58186050412b8a110342) (ReplayFast.packedGroup 6 0xd4400c8286804b282c4138a11119a0094046837f027e13cc5cd8c951ade2e140b48034811b28545058828806b37c40eb8daf1a6a10fc0148c550c0e070426f8a1503fe107469081fd09fa1e94100810701fe15dc60e816b081a16743b187710a22107c32c815d042a1ef404686b107ca08f43204019805207644138a0b000e040c2578019002e2a1412b8039078a04c4508877903ea139409a84a9048e00d4151828d05b60564449844e806b0ab401a81c702b100d6505829905de0a2c1338166800f12bc00c825700720f140988a11012a022c04985530546127c14c82ef0b4e09d41198006803300a40ec8a110a3e08bc01b8779012a024c2a98756802f04c425788270052076450880170a3e08bc3bc80950126154c01a4017857e073c0e583150032005c00a83c5104e2844330819b0cba0f3c1f088930215071e227889307c106d621f81b4836306c40e34207942a0f7414342038baa1a5a01ac2a30069069e62a8581034e081463f8c810e92165412442019a421832010c535004107fe33a85f3030107e63de87dd04460572022c31f008a0f3c15541d7801228520cbc1970c0e075c605406d88a201b413e830a83ef31a45068c1d086a0b0c3348372833309d430c404187b223a40208a0a80eb095c09d8075033107d60f78a6903f107c60ec81a083db10cc20a41b99b0a06e20f5c773009d019e0dd859c80cb0194033819883d3224c345827483cf14b42e9411f8bb20904128877902761e0a083c4330ca10326083811f019102ae6b780aa81c702441df80e283af0c045cd41c79b1a0caa0dcc1b903ee10cc3bb41c5801236ba0decd711b0a06f20ddca0d18d618b20dbc581034d06b618a87f4808f031c023403f941e0ca413d803f0295069e64a86f2834b00e412b816f095e15b20cdc039095e0d6438881588273095c09a865680c30efc048825700720ca409d806100f501fe01c8257141e003c04883bf0652173a01fc1e100fe02dc044852d007e0e9a009c21502b9003e00780130271055e0148719142d00ae015815704350576015815d0405023603b808c82b701dc0f440df8f7e08ea06dc15b1429010600b804080b3037c02c40d581aa036a0c9c03d03cd061601e8210822b00f408a417d8a921022098c26f042504b601e846282270504098812d0c420f7c08940a3814601320b5cc1d081a05aa015c02b02f901de03b803c830700f462a8b85099a07020b4c04d069a2842015c2d500561452056c0ad142d05864ed8a1682bf00ac160415d8056082a0abc02b043105162fc8a16827b1aa450b412b8056071a091c02b054d04861798a16823b07ac50b411389ea285a087c83d142d040641e8a1681f708e450b40f584c6285a075c1ed142d03a617e8a1681cf185450b40e18dfa285a06cc755142d035e3378a16819f1b0c50b40c78cd6285a061c61f142d02fe3158a16817b1d0c50b40bb9062285a058c8fb142d02be3a08a1681571dc403e406b862a01ac13782670bb102a633a8b9b02660ae2051c83f142100ae0158a14811b10fc69a8d21141a0be4379859d0ee2315425c864108661f2a03ecd85086614ba02fc5cb00bd01ee32f85cc808f0f1c020c01500320f2201fc28906e900ee1df8257017d00de0ec8315061e00ea018c3d903b2063415e402b806e0a1a014c19b0079008e01181d9142e20f40ed82ff05f6054c02681d703aa1b2c016814a8047076450b883d141623a4011800908a90096507888d07e1007e1648a168013030c051802914161edc0188a17005601dc373842b076a0a8c14b82570082076c39d8a0d0e120f7c00481650c2a0e8437c8a0f01c20a3a004c02b095e131400483fb088a00c450b80410e7628340ed80c3076a0a5c215802914161edc051801f013e05640458a1100ae0f8c0b9878d07460092004c0c3005601dc21583b5052e01040ed8031142e1cec506870907be161c1a884c50dce0a8c25780090052282c3db80a3003e027c39e822102aa05340ac808b0e1e28441aa803f088a011c0b9878d004a0e8c2b984850002117c3384047898a00fc230402580ee095c1da803901c618fc31d83a50806009201fc0c3005610ac1da82970062285c020873b141a076c00f809f06a208840a6815901160a042c384c504ae00e40148a0b07f20fdc21d803f11d203d4054830300fa052a020c02b01860ed414b8077095e10ac0188a170052282c051804107f606142398a0d07be008c3844041898a05a2015c0c300560e8c1fc84c505c500ae5088031142e007c0208031142e030c17982570052282c3db8173005612440298047076200fc0664047806205740618a170146007c50783630a6226dc09084dd0a5621d423b40418082283c1b18121008e03543a08818808f00c450b80290dfe282a020c031142e00a4505801f013e011c0ed81230e761d042018a0d064a161c0a5800100820b22023c0c30062285c0148a0b0146007c04f855d13b628342c3827f07a2052c000860b0f5501062d6854e80770d4412b81b7008100c62b58286804b1b9c21584af00720a4c33283b90296009409a87148053030c0148a170ad60c342b585af0d2500a606180a3003e00ec0238a11136e14c401480770e6614a414f887510f609dc1db4029808e00ec5088117141a030c29889b7011a02ec051801f013e095c1ea80af0162))) (q (q (ReplayFast.packedGroup 6 0x15fc6d7800b083e15640d9801c804b001c0eb802918aa30740ef8b850b7e10740158daf0016107c00280171a4200945078d6f0ed207b2015cc950f49002e003800f1736075c0148c55183a002c00b8d2103be2e142df841d03fa10fc0028daf006e001c0eb802918aa307400580171a42077c5c285bf083a07f421f8169000a36bc69a859d09fa00ac01081d7000a005c6908daf192a1e942bf81b9096a0b740ae82150f7a37c201bca0d18d206142e3857f037212d46c28169000a005c69081d71b5e325401885591be219640ae82150f7a19040d84031941a0f9408a402b942a13141fa83fd0d460ce406d4025942a13141fa83fd0d460ce406d40218156283a00ecd850369003e003804d142a00740988287002e075c014801b142a15845428691141e12bc2968079011e0084014852d04821de4044800e80431874010802f05360a4c538823f02b21f043bc8189011204ba010ca15002e12bc3d78268803b005c0eb8029000e1edc026801b142a2834307806b13ca1ab42518287150a1a44507852d00f209243bc8089001f08d450a4007800e28542d7800e800f075c413800711d2233445e401b83b607642ba4007992a00a462a8c1d03be2e6c33a841d0f4a001a008c04f0379001e00b8d21000a15fc2af85c7142a28440eb8daf003634d421f85af0b3a1dcc0078827119a07ac003801103c237c40f680ff083e00740148060803b35bc06087710cb201f43de82150055001e50a801b0b5e0dec0eb80290072095c25788cd098a025c003828704b2036c506819d04f21aec00087b307ca1e7c15e81db027601d4032802509c203bc365400f8052283c00783bf007d006e0148a15003600841f2801c804300841598287098a1b3402d80808043285409c82870052285402d85af044d006e0148a15011600e412b82e9017202dc1bd8021002e28542b882a3007200a412b82e9017212bc176801b020a01fc4668827078a00040418007141a1ecc05a855b091e1e3431d828709760d5c2b383df023d008632f878101ca04e40ee833f07ca13843b0401d8052041403f80071419006e014808b003a006c00b803904ae28541df8329092e01ea002ca11005231540028a0b173600c46058425030200dc5078827004232542bb8c1d0fb6081439f85950b1a017c12b88cd00b21c8c13983df0341017e5c2842702d500860028b9b0062302c0c08029142a282c00b84af18aa28346348581192a069c379812d0fb617ac01c8c1d004205bc0cf81ab078100de0028b9b0062302c0c080290aee30743ed803700be00145cd8031181615dc60e87db141600a400b852d0302109450a8c55011e3254102873f0b1a0744213829b02d6184c5c2405f98d232540d3403798aa283463582f9036d00c62bb802918aa00145cd8c950cea0f940dd400585a2075c50a8029192a00145c284c507ea118437d817302e2079434886a7141d001614381d70052017c01b8005002e348404685c700d2381462a8093192a06ec4f286ad022228542b380310d22283a018ca150052005c1e280308127285426283f50f6e1a0c099878c806314b4018408d802e34842af405f83ae1a446b8403780be2e142198a0f142a005c0148c5500f2130c0358c95006e06ea02fc7b70866005c014800f141e2854194808d0866283c01480170a5a366c6cc818f142a076402f408d941a023432f818700f2130a046c03904ae10cc50780e300d603242614005800a02340eb81d900321a445074005805231546348c950f4a065c2bb81c1183a07dc00280ec811b00a462a8b85030600dc20e8c950f4901a60498df1011a01a2049c16900d237c2046c7b71422385470b896f08da11ac2cd88e9024a0a0c3db88e9005201fc413808c80c301840f3408d942a0fd426282870d061e3431f83dc80df34d41004069802e075c6d78d350402194407f852100d101ae33380de80d3075c6d7815d042a1d1420f8d850b11017e048825700f2017a01bc5770b7d00d650a84c507ea0ff406d403184ae00e4094861c8033285400b80290a5a00ea00bc1d7002e283c50a83f50702201c40284c50d06118434b817304d2283200bc1d70052005c00c88e9141628541ec852d006a0764047880b006100d60eb880b141900c60c682bc8033075c0b6401783ae00c402681a3142212044138019142a151c464802907ea131410382870d0623a44718035141606445068017035e07642a4805b07c20f7c091403183ae209c50a88c907ea1314103868311d200d40038a0c804b131425783e700de07241e3401983ae285401288e9095e00640038a0d00621b5c01a4019804a075c4648827142201340f180190ab617bc1ae887108ca1e1c0ce88150685006650881d7009a078c0148a15004a23a44138a0b07b2131414388290ac2080c506801703b2152402d8019013612ec0358304806b2324413819d100a080a018ca1502f100960eb816c803323a45058a0d0a92175c3b0861b02aa06a200bca1500622832003ca15000e282c014825703b2006405b8085013a040c00b81f10f8e285401c84af1416131437586cd078e05ec03440199416006200bca0b09521394143400794162334413802904ae0764508830f062a00dc3e083df002e001c1f0810303d100660eb8a15119a209c262858704e2189200bca15141623340468025002e) (ReplayFast.packedGroup 6 0x224c1b08281092a014c3dd863b0ab61e32005ca0f01220efc309829300f5000e0018a0d01022842001c00300122852001c01d0006282c50a8147141e02f400587bb001d002e00380110006282c00d815311d200dc1df800b03b600d42ee80c3013e04dc1e6801e803b001c0a98a15098e05040b78257095e000c505801103b600dc4748061117a023424481a507f608b40d0863507be05f402a877f08dd006e0018a0b142a14f43d08610802b001c1df84ab0a6e0974176817f08a9000e0088a1504d60054507800302a600dc021800700a220a40a984c702820244016826b006a076c00d872706a20fdc0e682b30d960c1c06283d700c6150c03987f30bb1000e0038015141e0efc0014015805e004450a8015000e00b441481470a7a006e003815304d600d40ed87270bba02b404e80d50295005650a83f70b49004604c80070022050450a801502722844257816f0176283c1df8823027614f40ac808b04ae00e437d83f700f6282c02b80090a761c2404988e908a900563d08458802300dc50a84c702a62844057800705f6029c00883fb077e02ac5074011800e029c05083fb0156006c1ef806b06de02cc05284488017001c50a800908aa205a002c00702e6009a001c00b000e285450884cb02ee00b41518037018e01d405a80af141e0f7c1498023007a000c003826b002a1a2c3938347029e176a001c01104ba001c5088023006e02d403583df00ea283c002802b099601440a08069063a06842e58351003a066406580030066049c2a58665096202da008c0071422008c01b80b507be01d450780050056132c028814102b209d400e819900060afc01981ad0386049c2a58665079e0f5c0ca84828017285450880070022002c0a38a0f004a184a01ec00704d608ac0e9804f0f9100960038147141e095c003804b018e0244016826b028200940a781d506fa1c4c00e4025800e00ac265804b028209fc00280b500460c740348071045a066422a401d84ea0164318400b800e132c1358051104604e4257803904ae15c409d8a1105ea02e41878275050601ec04d82e900b2021c00580f88023001c508809701a5001e00380091429003e3d086c90f19001e0038d21006e0134508802b000a02fc03280190d0d001e64a803d18aa060c007841d1b5e104c10b805f000e34d42ce843f09fa1e94381801d0022188a007c00f1736009433a40118ee60042003cd35001e2e6c5058007007a31540c18b85010600942df841d0f4a1c0c00e859d0eba064a041c083014635c2041ca1101060be40408a0c81072844041808118d5020e04180251839020e6d7841f01ae192400386f30b3a00f462a800f1736282c5c2843f0ee2020c28c876b0e561cb420687eb0c8e36146c6408382d20b740ae82150f7a37c202fc00f1736282c003803d0de608c42ff802500bd007621f87730039009601b800f14160134508802b000a285402885a5010610f421c8025010202b42b782ca81af05a406b82dd02ba08543de8df081af001c379859d1b5e003c5cd8a0b007a315450a8b8501ae1d2439f8829087e05643b885c9049a146206bcb8504c2001c379803d18aa1cb439582e10cfe1462007c00f00122852007c0a3007a003c5068a15095e283c3db804d14220014030803711d2034c049865b00f20f7c047879302b605641a8825b02ca1e3436b84c5029a118421c861b0efe0a940924005800a0a72051c005014503560028112808f001402340ad800a02b2069c00502c503460028116819f00140b040c9800a1572063c00506f1030e0028144818300140698a16817f00140c540bd800a04f205dc005050902e60028120816f001408e40b5800a124a058c005021d02be00282fe8157001419a4099800a040204bc00501f5024e00282d8811b001407a4089800a03aa041c00501d1020600285bc80bb001402e407f800a0d7c50b407d800a039a03ac00504d901ae00280e080d3001406c4065800a164a030c00501ad016e00280ce80b300140634053800a030a027c005017d012e0028504807f00143ef401f800a007a01bc005049500d600282a88063001405e402f800a02ea015c005016100a6002849c804b001423d401b800a11ca00cc005015d005e0028798801f00142de8a10801703c40798302800f001c5cd803d18aa002c605800f000a2e6c1908c6a801f1e142c0400b807a31545c2820f0b0200140268a1101620a7463582a9031617a40684007800a2844007800b000e282c00b826b142a04642e484cb00a205244144017800a284401e8c550cea16042de8c6a801f16f4506400b800a00f462a8a11170a05d42c085bd18d5001e01e8c55170a17941ca8301181500160eb8007000a1a445054007942a0fd4262800703b6076407b8a0c800f00145058007141e00a450a87b701220f1429688e90016283430784370212014c007869f0a7e151406a8677052a21f435082b709460b3412285d8801f283c50a84e9067200d2005c0070032283a003ca0f000e0014505804d003600a429688e9142a005c1fa85490d4604ac04c8337067215842b3805b05a2196c25782690aae00bc419866505d6294c025815f03e5001e0028a0b009a23a4506811b0d5a27940df40058aee003c0038025000a32540184005802e3484002800703ae00a462a8c1d03be2e142df841d0056)) (q (ReplayFast.packedGroup 4 0x460058a11019e00dc064400f942202040038a1514162834049800b00ee1edc0868003077e131400786d30daa1a0c01f83fb02b614ec047400f9416002c25940038016284450a8a0f01560fec262800314161a0c25940038022284450780d11ade000c60e81ed001e01bc03b8c5503be189c64a87a48023000c508800b141e02ac1fd8a15098a1a0c21f80d11ade34d46f88d850866003c690807701fa31544068237038a107c0fc8c950152019c010400f800e002c5088a0f00ba28544148005005e02ac26280c90d3e0fec0688a0d005201641f088930d1601b40fd82b30771002e0058a1500120184003800f141e285401c8613077e12bc0ed801704ae00d450683a11ae2002c00481c50006307462a81df0c4e0be46358df11a6a03f401d807906b20f7c1ad85e10d162e6411285810dbe01bc0de80ff000e1edc6f88a111b0a00dc47480d30b1222f4702841f0c6a1d1406685270b860124009400f8016285400486908017001c505801704ae28540048035141a006401881db0b0e02c4343800b074201f45078095010a0374466824700fe15c2005c0070062006450a8009006a283450580b10d0e20a42c3803904ae002c0038a0b142a00d450680b1098a20a400480170062076c5088029011223341ec80410bae0af4384868b0136) (q (ReplayFast.packedGroup 3 0xc0058a11142a0efc00284c51052055c0488011141a02c406482fb015e00341418013045a1a2c22c801704b600041fb82930d960cc4357868302aa11541a4887b03de18ec23281430182016a009ca15000a0044508800b141a02bc05882fb001a1314023800e80230204508400f800e000c04883bf142a002c508800f000a004401b80c90d3e004c006882905060064003800f142a004c414800500222844005803701921a7c00684c5000628341df8229045e08b42eb8351057a09d4019804507ae00541d54019802e0a4c3094017800e28341dc861b02a2197c1c48458801b28340a6800d0d9d004e00580af1421) (ReplayFast.packedGroup 0 0x2282c0078a1500120182000c007001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400088040000800800024000000000000900040a4000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400088040000800800024000000000000900040a4000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400088040000800800024000000000000900040a4000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 74, 77, 79, 86, 100, 103, 154, 157, 175, 187, 206, 215, 219, 234, 250] 0x4000400088040000800800024000000000000900040a4000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
