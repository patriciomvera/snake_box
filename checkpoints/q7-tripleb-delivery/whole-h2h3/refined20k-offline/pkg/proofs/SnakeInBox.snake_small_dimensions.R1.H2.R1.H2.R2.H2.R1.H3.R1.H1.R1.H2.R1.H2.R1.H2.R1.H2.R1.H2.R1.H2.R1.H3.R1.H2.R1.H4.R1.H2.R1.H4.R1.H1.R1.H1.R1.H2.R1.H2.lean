import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x153876)) (leaf 0x2023045c8b1)) (.fork (leaf 0x10aa13) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1d639c71863)) (.fork (leaf 0x17627c4d893) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233448851)) (.fork (leaf 0xee1cc33837) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822c456891) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a23346284d)) (.fork (leaf 0x10616d) (leaf 0x11b806))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13e2444788b) (leaf 0x12b826))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023e460881)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a232463889)) (.fork (leaf 0xf21a433829) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c4c821) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235462855)) (.fork (leaf 0x2022043f861) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ea2f45a835) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de33c6584f)) (.fork (leaf 0xf61dc39833) (leaf 0xc758730c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1622bc5382f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a626c49883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x188f0a2ac)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1be27c4d88f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1ec3986b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x14224447889) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x610a212422843084)) (.fork (leaf 0x1722dc4c839) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23a472869)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19226444809) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63d479873)) (.fork (leaf 0x1622bc568a9) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16e27c4b893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xee19c1b827)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15587a)) (leaf 0x1c632c61883)) (.fork (leaf 0xe619c31823) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d2394718c5)) (.fork (leaf 0x10f19b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b635469893)) (.fork (leaf 0x1021e43b839) (leaf 0x12581a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3346284d)) (.fork (leaf 0xde1ac3382f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1722a453889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c64859)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x4f01e)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c629451883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x18622c41803) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be33c4784f)) (.fork (leaf 0xe618c29833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1de33c5786f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x130830))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2b7)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ee3a473867)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea35469855)) (.fork (leaf 0x1021f43a86d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be3446784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a22c448889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x18620c21803)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d633c6584b)) (.fork (leaf 0xe21b43584d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63bc758e3)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15a2444688b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x17e2dc53837) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d42a835) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x104147) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822c457891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1b22644b889) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(start h 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x154878)) (leaf 0x1a631461883)) (.fork (leaf 0xe61ac33863) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae35469893)) (.fork (leaf 0x104177) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e22c456831) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3446688d)) (.fork (leaf 0xe21bc3384f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x85)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1d232462889)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844f821) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3746a855)) (.fork (leaf 0x20220438841) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e61dc39853) (leaf 0x120890))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e2bc5382f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2644a893) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xea1541a815)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 59 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x18c7112ae)) (leaf 0x1ae324638c3)) (.fork (leaf 0xee19c23827) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba35469895)) (.fork (leaf 0x1f61ec3985b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e62ec59893) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1a233c6388f)) (.fork (leaf 0x1021c43786d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da394668ad)) (.fork (leaf 0x1da2f4568a5) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x16224446889) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239464869)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x13623c45883) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1d439855) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1622bc56831) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 62 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x185703604)) (leaf 0x1ca354628c3)) (.fork (leaf 0xd219c31827) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x14227c4d81f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1e62d4598a3) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1d22a452889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1b235464859)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x6a054)) (.fork (leaf 0x1822e45b839) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61b43584b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13224444809) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2e45b897) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xcd593242))) (.fork (.fork (leaf 0x105145) (leaf 0x2023c4748b1)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x7a0d416825)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2bf)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21a433849) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1de39c53867)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3646a895)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12789e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17a2d452895) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e32c6388f)) (.fork (leaf 0xea1cc31853) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23bc678af)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16625449883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x19222424809)) (.fork (leaf 0x1f62f45d89b) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1da374668cb)) (.fork (leaf 0xda1ac2682d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19a2b44888d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023fc60881)) (.fork (leaf 0x16e29c4b837) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc39867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e22c457831) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1722844c889) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2dc5789f) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17def42a6)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1021842f859) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e639c718a3)) (.fork (leaf 0x17627c4d88b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x124898))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e22c456891) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21bc3584f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16e2bc53827) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e2444788b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x20238460881)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d232463889)) (.fork (leaf 0x1d21a433849) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844f891) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b23544a855)) (.fork (leaf 0x2022043c841) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61dc39863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1622bc4782f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7a0d40e815)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 58 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1578fe)) (leaf 0x1ca33462845)) (.fork (leaf 0xee1bc33827) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x720d419815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1be27c4d81f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1ec3585b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1a233c6584f)) (.fork (leaf 0x10416f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1da2c45688d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1a224447889) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45a8a9) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3646b897)) (.fork (leaf 0x11e23445883) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ee2e45b837) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21d439855) (leaf 0x122894))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1622bc56891) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x202384688a1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x184f022aa)) (leaf 0x1aa334628c3)) (.fork (leaf 0xe61ac31843) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x14227c4d88f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e635469893)) (.fork (leaf 0x1021e43a839) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762d459893) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1622a452889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1f23646b859)) (.fork (leaf 0x19e27c4780f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x104159) (leaf 0x5702e)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d61b435863) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c62cc51883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x18624c41803) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722dc59837) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0x121812))) (.fork (.fork (leaf 0x102145) (leaf 0x2023c4778d1)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13e2644b893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 60 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2bb)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d239c53867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722d452835) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de3446784f)) (.fork (leaf 0xee1d439833) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x12e25449883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1322240c809)) (.fork (leaf 0x17a2ec5989b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1b43584d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19a2b44688b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2dc4b837) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c48851)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x123896))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e22c457891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d6394718a3)) (.fork (leaf 0x1722644a889) (leaf 0x107607262))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xba15426845)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(start h 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [94, 89, 77] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1816fb2a8)) (leaf 0x1c631c61883)) (.fork (leaf 0xd619c31823) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b6354698c3)) (.fork (leaf 0x10c177) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1bc35867) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15229c52889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23646b859)) (.fork (leaf 0x15e27c4788b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x87)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d234464889)) (.fork (leaf 0x10a169) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14e29451883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x12622c41803) (leaf 0x128820))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61cc29833) (leaf 0xca58d240))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de39c6786f)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16a25449815) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2b3)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1aa34c62895)) (.fork (leaf 0x102a03) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de37c688cf)) (.fork (leaf 0x1021c436869) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1da2f45688d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f636c6985b)) (.fork (leaf 0x16228448889) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12620c09803)) (.fork (leaf 0x1f22e45a899) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61ac2582b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ca2b452825) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee35c698c7)) (.fork (leaf 0x19626c45883) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2dc53897) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc2a835) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1e638c69873)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x1422644b889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(start h 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1568fc)) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1a433827) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1ec3985b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762dc598a3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1d22c454889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1be3746d85b)) (.fork (leaf 0x11218f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x79072)) (.fork (leaf 0x1722dc54839) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1ac3182b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19224444809) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2e45b837) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xce595242))) (.fork (.fork (leaf 0x109145) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce35c63847)) (.fork (leaf 0x1d21c434867) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1822844f899) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x2022043f879) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2d452835) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be33c6584f)) (.fork (leaf 0x1e61d439833) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1622bc5388f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13625c49883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xba1340e80d)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba344668c5)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f63ac718cb)) (.fork (leaf 0x16e2bc538a3) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023f460881)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c234466891)) (.fork (leaf 0xfe1dc39867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xf61ac2d84b)) (.fork (leaf 0x2023045f8b1) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1538f6)) (leaf 0x202304588a1)) (.fork (leaf 0x10c15f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b627c4d893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x124818))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822c456831) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da374688cd)) (.fork (leaf 0xe21bc35867) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15e2444788b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023c460881)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b232463889)) (.fork (leaf 0x1d21e434867) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844f891) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3646a895)) (.fork (leaf 0x2022043c871) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2023e4748b9)) (.fork (leaf 0x16a2944a835) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1cc31853) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1de2c45788f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1a62cc49883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xde13c1780f)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15787e)) (leaf 0x1ca354668c5)) (.fork (leaf 0xee1bc33847) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e26c4781f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1ec3985b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762dc59833) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1622b45288d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f63746d85b)) (.fork (leaf 0x16224447889) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x2402803004003004)) (.fork (leaf 0x1f22e45b839) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c63897)) (.fork (leaf 0x1922a444809) (leaf 0x129822))) (.fork (.fork (leaf 0xe615429813) (leaf 0x110a1f)) (.fork (leaf 0x1722dc53837) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x122814))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822c4578ad) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1822fc5d8af) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1558fa)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c61cc33863) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d2394718a5)) (.fork (leaf 0x14227c4d897) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021e43a869) (leaf 0x12589a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762d4598a3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3746684d)) (.fork (leaf 0x1de1bc35867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1d22a453889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23646b899)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x5602c)) (.fork (leaf 0x1722dc5a839) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac3182b) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239c72869)) (.fork (leaf 0x1c629c51883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14624c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1722dc598a7) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61cc31853) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023c4778e9)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2b9)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1d239c638a7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2e45a835) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3446788f)) (.fork (leaf 0xf61dc3a873) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23bc758af)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x12222408809)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21b43582d) (leaf 0x11a804))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19a2444688b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c234467891)) (.fork (leaf 0xfa1d42a835) (leaf 0x123816))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822c457831) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1422644a889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x20230440841)) (.fork (leaf 0x17e2ec5783f) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1548f8)) (leaf 0x19631c61883)) (.fork (leaf 0xd619c31843) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e63ac71863)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ae35469853)) (.fork (leaf 0x106a0b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3446684d)) (.fork (leaf 0xe21bc3382f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1111a7) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x7)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b234464889)) (.fork (leaf 0x102169) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844f821) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3544a855)) (.fork (leaf 0x20220430841) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61dc39833) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1de39c678af)) (.fork (leaf 0x15e29c4782f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x18ff1862e)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1be27c4781f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba35469855)) (.fork (leaf 0x1f61ec3585b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2cc52895) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1021c437869) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2944682d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b634c6585b)) (.fork (leaf 0x1a224446889) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x11620c05803)) (.fork (leaf 0x1722d454839) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61ec3582b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d239454869)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be35c69897)) (.fork (leaf 0x19623c45883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1ee2dc59837) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1d439835) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822c4578a9) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e639c728e3)) (.fork (leaf 0x13225c4a889) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x720dc1a833)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 63 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15687c)) (leaf 0x1ca31461845)) (.fork (leaf 0xee1bc34867) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14227c4781f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1ec3986b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e62d459893) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1722c454889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1b23544c859)) (.fork (leaf 0x11018f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x73066)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x19e3346584b)) (.fork (leaf 0xde1ac3184b) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15224444809) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63cc758db)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x107145) (leaf 0x2023c4688b1)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1be35c6789f)) (.fork (leaf 0x16e27c4c897) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x15a29416825)) (.fork (leaf 0x17a2ec5683d) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x63e)) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21a433829) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba3646a855)) (.fork (leaf 0x2022043f87d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be33c6588f)) (.fork (leaf 0x1e61d439863) (leaf 0xc658523e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a625449883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3346584d)) (.fork (leaf 0xfa1b42682d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19a2b44680d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023f478881)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc39837) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822c4568a9) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1b22844c889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(finish h)⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e6f52a6)) (leaf 0x18e31461883)) (.fork (leaf 0x1021842f821) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622b448831) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c6a859)) (.fork (leaf 0x15e27c4888f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1b232462889)) (.fork (leaf 0x1d21a433829) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c48821) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3746a895)) (.fork (leaf 0x20220438861) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de33c6388f)) (.fork (leaf 0xee1cc29833) (leaf 0x120810))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x17e2bc5388f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16a2644a893) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xba1540e815)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 58 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x18bf102ae)) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13e25c4781f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xf61cc3585b) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1de344678c7)) (.fork (leaf 0x108a0f) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17a2b45288d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14224446889) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822e45a899) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23a472869)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c698c7)) (.fork (leaf 0x13623445883) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2cc53897) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d439835) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1e22c4578ad) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x131832))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x1822fc5b8af) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 62 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1857032aa)) (leaf 0x1ca334628c3)) (.fork (leaf 0xe61ac31823) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1be2844f89b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1722a452889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1b235c4c859)) (.fork (leaf 0x19e2bc4780f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10c159) (leaf 0x5a034)) (.fork (leaf 0x1822e45b899) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e23a4738a9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x18628c41803) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x121892))) (.fork (.fork (leaf 0x103145) (leaf 0x2023c4748d1)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be36c6789f)) (.fork (leaf 0x16e2644b893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 60 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2bd)) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1de39c63867)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12781e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x112a23)) (.fork (leaf 0x1722d44a835) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11f80e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23bc738af)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13625449883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x15222414809)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1b43582d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16e2bc548a7) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19a2344580d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023fc78881)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1c2344668c9)) (.fork (leaf 0x102175) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc48831) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b22644a889) (leaf 0x132834))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xde19c27847)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x181efc2a8)) (leaf 0x1a632c61883)) (.fork (leaf 0xe619c31843) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e43b859) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16e2d459893) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba3346288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1622a453889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x4e01c)) (.fork (leaf 0x1722dc5a899) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d236464889)) (.fork (leaf 0xde1b43584b) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d239c728c9)) (.fork (leaf 0x16629451883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x14622c41803) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61ec39853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17e2bc4782f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa25449815) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2b5)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de3a473867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1aa34c62855)) (.fork (leaf 0x104a07) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2e45a895) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be3446788f)) (.fork (leaf 0x1021c436831) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a228448889) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x14620c11803)) (.fork (leaf 0x1722d44c839) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ca2d452825) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ae34c63897)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ea1d439835) (leaf 0xd259d338))) (.fork (.fork (leaf 0x101147) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1622bc54831) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce394718a3)) (.fork (leaf 0x1722644b889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2ec5789f) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(start h 2 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1887092ac)) (leaf 0x1ca334648c5)) (.fork (leaf 0xee1a433827) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e26c4b81f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762dc59893) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde19c2782f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1d22e454889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba36c6985b)) (.fork (leaf 0x12223c46889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x2102202402803004)) (.fork (leaf 0x1f22e45b899) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61bc35863) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3646b897)) (.fork (leaf 0x15226444809) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722dc53897) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xced96242))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ee3d479873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xde19c17827)) (.fork (leaf 0x17a2d45683d) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 61 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19231c62889)) (.fork (leaf 0xf21a433849) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c22844f899) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235462895)) (.fork (leaf 0x2022043f871) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17a2d44a835) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6588f)) (.fork (leaf 0xf61dc39853) (leaf 0xc758723e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac738af)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16625c49883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1f62ec5989b) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a23346288d)) (.fork (leaf 0x10216d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x10f18d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023e478881)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e234466891)) (.fork (leaf 0xfe1dc39837) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1622b454831) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d639c718a3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10815f) (leaf 0x1a233c2884f)) (.fork (leaf 0x2023045e8a1) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x292c5d4437b89c22fb426b437994862e6a1bbc66703f90dd6389865686c72cbc1b143738dc61b6a1b8ca8b18ca2a221b7c8991896225a1b6d0090442402a1b5c7290e4e077a1b1c6830ef90d865a88b7486bf20c40ef41ed83da2e521aec8e511ce2ea21adc83111a909e671082791c450d6646b8c4b11a90d4e4118b0314390d465ae87c8834306845cc434f95422b1c42b8a8886931c845ce434784421462183c4db17390c06183830103b90d060fe83271056237219bc5d317310cd6594877c866705b421543318d02077a197cb950cfe1b4a196c979189225da0f3c1e717290cae3d283268653236462388dc864f23a447181fc864321c455e88d4861715e4474889c85ff102417ec50109ad0bee4e589d317510bd64c082f485f30f741e182f786ca0d9c0ee41a18342254c17ac98503f9023604680890e8d0bce28085030f050bc62e98b8f01e20bbe092812703f50bb6482890903bd06865cc894f0342254a175d02b207509f613e8e8285d309f474042e184fa39fa16fc27d1cf90b7613e8e7a821304246cd42db8212366216cc1091b2d0b5e0848d9485ab04246c9424f849e3632169c24f1b150b461278d88859f093c6c342cd849e3612128c2511add0b2e1288d6c859309446b542c784a235a2160c2511acd0afe1458d0c857b0a2c68542bb8516342215cc28b1a0d0ade1338cea84ff09fc66d42b584fe3362140c28119990a561408cca84c732f414a8263195d0ac614a8caa855f2e342cc42a7971215f214fc83914790a665ca86dd183a1b6a14bc6430c8a2ea2141c81f149e214213ece77000239e2135c78b0f1a1e3c3c881fd11fa23fc5d4426593460f841e341e383c62e5212dca071412077a128cd6304063592127cd811b0605be3428b9502de1a1c5cd42359ae22f6c6b941099b1e081c6c840f981f234e2005c00b1a9234e411a800b050e0a2c6a4810919fa343468f800b1a96349c69842359a222f5468941099a7233cc5e68cf480170a5c084828b1a1e0a1c680828319e209fc6708251049e096c132826b046a002c81c903718e1002e0058c7e846b08d4646426b84d6325a132c2651949096e12d8cb4849f093c662425184fa334a084c28b050e099c13f82811a4634946888d131a1a33f467f8cf319da336c666810904c609446568caf1952327404e8c9a821332f465b8108852f349c69a4295852a32640ff8c9a852b094464e428b9a060814682428784ce0a0c6774267850e0a2c133826304a232fc6608cb9195a32bc6548c9d0136326a145c281199d0a1e13f8cdc85070a0c140827d19a10a0e13f8cde8503331c0018cc884ff33541008cd684fb093c1338cc2849f096c1278cb284b7099412d8ca284cb09ac1328c9484d709ac13e9037206a31ba13ec00b18f909ae11a8c8a84cf093c1318cb0849f096c1278ca084b7099412d8c9284cb09941339035206631b2133c00b18f5099611a8c8884c7093c1288c9e849f096c1278c9084b7096c1319033206231aa131c00b18f1096e11a8c8684a3093c647825104b640bc8168c6684b7002c63a4251846a320a127c24f04a240c48178c6884a3002c63b424f990a08d65c58c8080172e1c63940098012305400542338012304c005422180123044005420d8012303c00542098012301c005400780122fcc0054005800a2ee40034207800a2edc0034205800a2ed40034003800a2ecc003400180022ec4001420380022ebc001420180022eb400141ff80022eac00141fd971a2e245d241fb97162e1c5d141df97122e345d041dd970e2e2c5cf41d580162de400441d396d6002a0dccb67001506d65b2800a83632cec00541af95aa002a0d5cad30015069e4278006834b213400341a39096001a0d0c847000d060e421800683032104003417f9022000a0bec80f000505ee406800282f3202c00141779006002a0bac7ff001505ce34f800682e31a7400341658d36001a0adc699000d056634a800682af1a4c00341558d22001a0a3c68f000d051634680068287195400141418c9e000a09cc64d000504de2fe8006826717ec00341318bee001a08ac5f5000d042e2f9800681ef17c400340e58bde001a071c5eb000d037e2e1800281af16fc00140d58b7a000a05ec5b9000502ee2db8002817316d400140b78b62001a05ac5ad000d02ce2d58006816316a400340af8b4e001a056c5a5000d02ae2d180068153168400340a78b3e001a052c56b0005027e2b48002813b159c001409b8aca000a04bc0070ac6001204ac0070ac20012049c0070abe0012047c0070aba0012045c0070ab60012043c0070ab20012042c0030aae0002041c0030aaa000203fc0030aa6000203ec0030aa2000203dc0030a9e000203cc0030a9a000203bc0090a7a002a039c0090a76002a038c531001101be28a800880db144c004406b89560022034c2f70009019e179800480cb0afc000405f857a000202ac1790009013e0b98004809305140004047817a0012022c0b9000900c605b8004805f02cc002402d815e0012015c0ad000900a60558004804f00bc000402580560002011c029000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x31c6bc82d0856b36746d142b185620b5c16782c71aed0ac66ce8da0852b0ae425784b7056a0a5415884d282a719bc0a98b968b4b010c5c743d7930625fc1eb82f48803080405184008293080c0c881670291168e10085c90b89168610085cf0b89020610080890101167e3f784f287f30fe44ce83c68183080406080a301010e461018390880f101c5ce436193a2277406283c880b7015c5ca805b158e1b4a004c00906c10a0e002828285ff0bfc5ce459d972e1d3c60f874c89bf07045ec81c289b72e7426f8c0509b50e261c4811e817f081405f45998dae2e522cbc4df1739135e26b8b9c89c313845ce442b88562e6a2cac74b172d160e3a48b968afb001c402457b8db22e522bbc6db172915c600088128adf28fc5cd456d948e2e6a2b5ca41173515a61108b468acf00144284565947a2e6a2b1ca45173514ce119853281db03b45c74561840a17fa2afc955173115764a88b9885870004161455b92a62e62122c245172d156610181488487090c5cb4557840e1a822aac201010103c60788b8e81d303a45c740eb81d62e3a077c0ef171d154e0ff803283d307a45ca442d885a2e6a21ac435173510ce2198b9a886310c45cd4185840e06120f2c1e5172901d600180748aa3080c32b42b3800e0aca120c241172d092e1258b96849309245cb4247848e2e5a2a7c23316d915365798b9c8a972bdc5ce454980122dd22a3c747172d151657c8b9c8a872bd45ce453995e22e7226cc4d9173910fe10085c48593002429c42bb887210fc5d342819552112450e40c78592031c6ab8d4f1a9a2e3c09640c785762e3c6938d2b050234440638d12862b0c5418d81dc819f034406781dc8a830f844de83c48a7f37443748dd28a7b07fc42c85910add14ee5c780c5025603aa29bcabf0a6b2a346268a8489a7134c65d44bb89763ffa298c4bb1ff90aee15d8d42896f12dc67344af895e33da292cb99104627244a74519972e174428c451f8daa2e5228ccb970f1e1d2a28bcb9907c2208c4ab45159fb22b047ed45139c421e4c71145119e72261c79d450f9c421e64711450d8dee083c0fe800503f5142e72e82ad1cb514267178e2117e2388a283cee711d63ba2282c3c117a20f2a073cb8f01d22f3c07345038fde1f02279c6070f81124e5668493173513c60b6843289df2a7424344ab864e12ac0fe41eb83d62e52276c2ad0fd22e5424f806103c513a60b487e9172913961e38bf90781137656383ff150913564c1897f175110be483890b05fb0bf45ce437b971e03c45de80ec86af12640c5846e8697219415ec57511310ab615687f317290ade1bd8b9c85172e5434183ce850f054c14881be84cf10bc5cd425183fe15ba127c34b067e0f0211ac85715362282084cb970e9e30b43a540f98cf61e343c040f5922224340ef40d39dce0d5c774400b846a1354084824f04fe35fc12882bd056e002c13382870516357c6a68d611a22349c07a8d111a9a338c0698b8e81eb33ac67f80f91a22353467980f481f3343467d8d0b1a4234c407c8d44856f0adc68d8d271a5d0af669382bd1a62351c0058d6089ab36746d342359b7636e426a82351b55135613f8d7b05a60b6c165cd9d1b4909fe16584d50576351c13f82bd1a6513566ae82bb1a8234e46ad8d4f17ae353215dc27f1a4e34ba140c2631a2d09fe13182b71a39098e15d84d509ba09fc14084d304c5137625b8ce889ab12bc67c44d3996e018c65c44cb9cd2001c73544c99d46001475244c59d62216c75944bf9eda0fe47b744bd9fa22aac7e744bb9ff611247fc44b9a03608cc80e42bfa046002481242bd856e348415f84af050e33f215bc2bd097212dc15b44b9895e33ea25bcce3096e338c5c7809919c912de5cb8ce5066d12d674a883b1d2d12ce5cb8b05096319ac3a344af99e617a467a44ad9dc23bd477b8ee71dd23b6c5ff8ed28957207445044a9938e27145d444a788922b7c27044978f1e1e341934487951a313c54344818e9a2e5a23fca9d151511f642b8a9b15150cbe19781de887b3ecc21e8fb488eb2e5436b845b016e07f2238ca211886288a235c4570f4e0d7222ec94d1731116e5ca83cf028e1b5a22bc7a90f5a0c9a229cb950ff219f41e7444d89ba2e72225c9f313ea077a224cb19160e2e5c2778b9c884f084c10a81dc88170bbc01f80ea880f2c0c4f58af8880b1f5c5c7804101d5100e0c5815103e20712200c21501010ffe434886f03bd018e2cb806317290ff620b841503b90fd62398477174d0fc647d890103f90fae5cc8953188625521f4c94f17310f9e13981fa87cb3ecc5298fb487c726644cd81fc87b32e640fe85c905ea25521ebc6f117510f565cb8245178a09221e7c6d317290efe21a8bdf085d09ee710827b1c450ef642e81de8777296c52b8ba887731b6c60c86d8876b1e7c5d443b394aa29645d44035806a2e3a1d8c9ff13fa077a1d6cdd71bd909de71082771c450ea64eb89b6874725ec6108974872f255c5cc439590722b2c1ac41ed92f6308c4bc41e7972a07b45ef81e6872729046238a448723198432b438f8cfe28f2106cfe3041a3f92085c0e3021618ea1c6c2a502410e2e0fe881d12ad0e265e5811a870f3c2c7904385958e215c1b842099ef208247bd4383958e2a421bfd00506fd0e0648c892307810db61b6900e86ff0db4806437d949a) (ReplayFast.packedGroup 6 0x1d9e7b0861d1ec51d962ef8977026e1e0a3b1c2ef008603aa32cc6730cb215423b0c54318ca15323afc0ab0aed1d2e3c5874a8ebb07f4255881d0eb7305c44f47598cd2294450d46918f1a1a423abc82304691d562e581de82eb05d40dc8ba882770cdc07441359a9e353409a813b03f51d4e2a881de8e9f077c32d85508e9b112c23e474b8f222ea23a4cf311e8d1d1e0478087015a11d23a2c05d0c911d0e415897b0346237a398c7310e770bd44bb4737864e07f441588de8e63308c2ef86be8e5f207c44e472d95520c2a395cabf05151c9e7cc87259f563eea384c3f30a091c1641c8abd11bd1c0e7ec84a11fb51c0626484bf06da142c165837f05b51bfe418881713e615c237ec78f03f91bee30e83c28dd30f1c5fd83c28dcf380470a46e38db2311437146dd8af21b72371c58b158e236a36ecaa10db7226c61f889c8db3162c56388d88daf172c21f46d58b260e52367c32703fa207c11a46cd8ba22562363c57503bd1b1624584328d871e3c2ef87828d7f0bd40fe882b12f5056e50e815b14491af62b982508d7319dc3c687848d6f05cc0ab87848d6b2a6c1c5c8230167226405988a083432e640d082f50ba20e2a359ca9b13d21a8a358cb9910462c5c1f446af890a11ba356c5cb0b050a06411866b05011aa65cc81fd05ea17442af46a58d06179c597877c8d47175432b46a197322c5c292469f8fa61f2a34ec0c90196077234dcab115262a3a34cc0c9019618da34bc25103bd1a5610f821d0c2d1a4e3348a6b14351a4633d87848c272b0c2a4413f864e1e6c309413d827e04f45d3468f8436086430b468d831a07721c9c39317351a2e46a88d9030211d2344c57504a1109e0ee84270cd9104e5058b9d082628045cd4687829e1a160b485588cdf2e3c06486388cdb053c0c385588cbf2c5c4118a1e8c1f2e64411860e8caf2894511881f0cab19a40fe46538cd2160a328c9ed13de077a327c78718661e0a2eaca4f14a207f22d1c5d50b45193654e8a908c970c34065862c8c9300dc06581890aa5191e26b8643843e08740ee4639971e0a4404480e88c6f104420781dc837b06f45f181be8c6b071c319c1f103ea07ea1dfc3bf173518c6148814f037d18be5ce8b0313e214e2316c0390326154a310c601087d18764e48b988c2f0c7418f81dc8c2b27dc4fc81de8c270d743ca83268c2327dc0bfc8310ae105e60bc817f0ac9183e5cc89bd07d118363e987c88c07182c3e045ff9f263ea22fecf931f490b867c48f6505c117ee79f8f508b633c5479745af9e2a3ca22d6ceed1e050ae615c8ed68b573b0c76b44cb9d863b72262c4cb098916a67138e3a8b4f389c720459b89a63842297cdfd1c2114b66fe8e168817102c6f642c18582372225acdaf1b910b761608dc285a336bc6e142b9896a0ae416882dd1d1912d625a8ec4857314b415c85b11ca514b628685af1c79143627b85ad1c5113de26985ab1c25134e26985a91bfd134e20585a71bdd102e16a84d31bb10b5616082d51b890b0616682c11b610c0600d8019171e03142054033801e00340ff8059060200ca25ec6ef0416143225dc7ef0c0a1f021bac9ef040619fc331837484671f7411989c7155a2c545b644b996c6166a252c52f09490ac629684f684c7098c69e82b1097a3552166c263059a12e469f420d841a12ea264c4c9097517e67d88fc08bef3ebc7e045f59f623efa2f9cfaf1f7d17c67c78f9e8bdf3e3c7ce45ed9eba12ba2f5cf371e99175e79a8f4c8ba73cdc7a545cf9e6a3d2a2e6cf0b1e45171e7868f208b8b3b8c77c45c39dca3be22e0cee51df516fe16f8ece84fb391c13e45bd9c9209f22ddce1f1c6516e670e8e328b6f387c71a45b59bea3822005c00b1bc916ce0058de284c716cc1318d188b67345469642bfa0260afa16dd011057d0b4e80990168597404480b40c7818e373215ac0c71b95002e063800b1b9d09fe15a8db2818f16cc16582db05a6031c13f8d7c8b670ad46db4531856a36d215fd015057d0db6803836c89773fd425d450b9fe214c2106cfcd041913267e5820c896f3f2425b44bf9f8e12da257cf6b095d0ba67b482e884133d9c10484bf1ee508261048f7e85bf3a4c16f42d99d220b6216bce8f05ad131674582d0896b0b7426284c91d1212d474c44c989923a9a262c4c51d6909f672c827c859f395c16742c79caa0b1a265ce5105710b762d882dd0996393c2858e5e8997132c73645b19c7216be71285ad9c1e16ae6fd85a99bd6169e6ea84d39b820b561608dac859b354c15842c1897a134c16a82cd1aea354416044d39b3a367a25ecd3b09733454694429599520a52175cca705290afe17582bf0972408215fc2bf20510bae17584bd0972407a25ec2bf204d08361068fe1097a3f5a106c20d1fd512de25b8fdf097a3f5225bc20d1fd112be25784bf1eed12be1048f8285d30ba425f8f7485d308247c042e185c212fc7b842e184123df216fc2df05c212d475042e189923aba16fc4c51d790b6616c82df096a3a7a16fc4c91d590b662628eba85af0b5c16c84b51d390b662648eaa85af131475c42d185a20b5c25a8e9a85af132475442d1898a3ada13ec27d05a2142c73342d1899639d2167c2e9059e142c73242cf899639ca163c2e1058e142c73142c7899639c215cc2df0572142c73042b9899639ba15ac2b505b2))) (q (ReplayFast.packedGroup 6 0x11a014c029005a091a4fdcb8f01220dea4fbc9e9157a1932446cf910bfe3ef4106836d111a0dfc28584b71f6e3ee41f28fa30bf927ae7a189e192763d54104404785d224cc7cc890f127608244f08f54808b29847da40318062011c123402f805e0114123480d8dca20324f3c71f0e3a077a3bac01f003a005c1f38774826b007c00e8135171d243e7c88f951f5a17e4264836d111a0dfc285890f097d2796588854e93c71f1461c87c293c33d0c7928f2c93af112c40c85708bf73b9c5ff8ee885c317ec17043bd90c60ef24e9c59311b1273e30586090761272e4ff8a84864320e419049bb825a2e3a4d8c783185e1e0214fcabd053d03be0778b8e935f19ac54e8a1c935b383428989ab9c2a38aa166cb8f1a4e0b32393c9330e4d09ee015863284f309ec13c8ba68eeb0bbc3ba43e784e20f9a219c42b00d210ca4d3cb950dc219dc2bb49a1973a140410b84da9237245c48d81de8f47246c2f2843e89db13a4276450f9c42388c28787a317510aee094812b05760bba284ce310a12383470a499f90161ecc0fe444388862e9a0e4c14f03911eae71087ab1c450d1e4c38346933724cc7cc49998faa2a9c2a7480182d620024cbcb9b092210ca4cac44514a62e6a4c9c60b0c12077a08cc117179e0462342c1910d0926463058966931f054c50d498d8e42262e5948afa93131fac3be496f973615b4618856a80a7014c1c4409981322e3a4b1c47912c525ae427800303f5259e3e987c292cb287c6158a2492c701040df415582aa15ea41ac8350ae107a65ca81e9177e07aa4adcb97029e0a44121495995422a424abc03f03f5255652e8566896712cc5cb4953854a078a4a8c9eb164a2bea4a7c7e90c1912ce38b84b28057046c0158116929b141c77841a3914202cc0d1494b90462a6c45086b50347068c0fe420f81d200bc075420b9ba2374c105820f03f522460b7868304cd223e094812b174d1c0e0a6815f0ab10b36166884a8e0318142c786888a2b14a43e4440b9572239c3b842dd8a2a3eb42fc890f0e010a563818dbd171e0a5469382dd172a0eb443b840a84ff1c0c6df8b951b5607e413f8dc71bb51d9e28a87008bdb1d9c2f642e191221d9c17042098ece0822298c7030a6113163b484c485af1da416b450d8e06223c2868e4085b31da416c45bf8ed216fa15ac70305692526381827e8583223c38182c0818f1c0c06342b9911e1c0c3b482b88b371c0c447859a89ef1c0c44784f6928f223c38182dc928b223c381850d1c752506381888f08150b56381888f05a90b36381888f0599098e381888f04c5134e381888f09a6385a2dac00b0b69132628a84c8841b145410644b78a2a12da25fc515097d17c644885f08bdf22442f742e98ece0ba2257c7671ebe12ba49dc8911f1524ce4488f8c92632e3c093803d01e124be0b58558925712ec3f781df0c021f0248acb9903be245440a83e88f5f2a4c54c8ba88f571ebc3d581fc924f2e5c385878f021120ce5cd81fd0baa20b41bc41798e3a1c7c5ca87e917361a0c0bc81df014a0a2a077c0ef177603b23ccc8330f31156e2ae8c3f0ab52456489891503bd1536581854c924b29fc3e149218b262b2c46a491d9c420a247114337957e2e6a04cc33701322e5a48cc309061e0772488c5df12e9243e7dd8fbd07ca3e8c7d3490d9f66213c7da490193a226da47fc09907d123f65c780eb178a03ba139cb97012209cc12548fb86da142c1bf888c91e727741fc83cb0192185a476c5290f810bae3f5871f05d522fe429885903bd22b61e586e906261a72452c52916ba2e7244dca53088e2e6a2d9ca9b151d002e38185b3001636f40fc400b856a002a448cf8508263e1a381cd7102a635ca28ac51517363f6c381883e911f0a545c7488da0320afa444c48f08dd21f601b80e890ef14fc6d54871891e10aa428cb950cee1bbc2bb484f94d629a40fe44a189421244544484d964e27ec57d484b9a9e04b46a64849903e22840d28a1a817702ec04e81de8e571cac5ca484780b2210a422cb29166a1382421c0370aa5195e0fe8657103e0694450404d806a01342a94841892211ba41fcac71729194e5cb878d0ca520f65cb878d0cd2120241bc83914911d3e563859311a919c60ef86710e9d20a617382c2904f068c0c08974903700ec2a946d38da62e5231fc1550a3d18f631f863d17511cbe193872f03f9204e5ca86e10cee0a623aec3270eb9204619381fd103e22822a6c9eb0a991d6e3ad88a0901f124c46c435586aa07ea004cb210011203637081fc8e8725c43a1897b01ee07f2405ce210f3a388a404cb970b0630a42ca42eb8bc21df2131cd2704c50a5617580430529201e7638eda900b3ecc5358fb483f337440fc8dd2900723a4371474f84b61d3a400cb9b04ce2fdc21947ff972a164c4ed868b0ffb26142ee89768ff73e547d347f785960b6a3afcb9505161a0c3af47f39ba21bdc6e947e59c2a1f7e6fc8e008fbb2e5433b857702ca1e1a3edcb950cee1e140b285768faf23a436e47b5940e1e623d9ce210f42388a1f1cf3907c63cea3d6c39103bd1ea63c181550ef9002656180088f4b0e5c09883e88f3f27c43cdc8231536056a3ccc8150ae11e562508b948eef0c6418981dc8eeb028405f477191b2311446d476f8b1223621c2caa107091dae6e886ef1ba51da674288251d0d) (q (ReplayFast.packedGroup 6 0x2b3416e40df81be2c44500488d968a2232016cb45005909f65a18b4504f9243e5a2890e852b2c4406f82948ecf2d143b345ad968616b2286cb1101be14322e6cb430b990e1e5a1838685832c4416042b99622037c15c459b9622037c2cd44f79622037c27b49479622251a4a2cb1101be25124a0cb1101be250216acb1105a9098e5888262875b037c1d644d381be2c4426945b581be16d2005c0df001637d4705436d968a0db21bfcb4506fd2dc65a18f0696df037c6f94b6d81be37c25b5cb431e110e0e54d8b5d13e2215c1c14407964a101a5b4c3270ee122e62c588b911760bd40f6446b97362cbc4f488390ad90cae235832b06b9012e025855296cf2e742708bef09b12cc6598802e87970f0c5e983ca95e32e6c33c8a5115e11bf63c686fc94d72cbc535403b80762b82097c2a1025e21d25b2c9db0e9d2d8e0ae855896bf033c1e048fb968a083447d4b5b84ee38320a1c89b040a213a0a0c141028628725acce2d1bf214ba5aacb0317312d4e06f8b11128e0eb40fc4b51972a164c5638598969707f42c0c5810d79169e2d382c696932aac5434b478892208c5124af790462bda0afc15f0297052c2ac45fb8bf63b4a5a2d001166a400a5a1cb991dfa242c77f42899c361422142c289050a07ea5a0c50510ae277446f4b3f8a521f0a06fcde70e4637a205ec0df017a157259ec07b0b222c6259dc3dd164d2ce64cd8faa90db219c43681de92df293c512468d831e1a322d4c5a90989069e41688da830306040d2896e8307060c0d3896e84e72e5c1488272966f0f245fe83c696670fcc06283c4964f0fcc06283c896472c4469c884b05a92c760ef891b0ae12c661ff8770962b0da41e042cd859a2c4668880cd1a252c3e2c989db11c12c3649d8ede960f223c1c44b0190be21940ef4afd9536289257cc7130e2a077a57bcb99137a0e5a57ac0990ab92bce55f89e915152bc61bc8c490ac52bbe0a98a1c832704541f541918322064c17b43ed87da0f4c1e24a8d831e063417b46a58ff21a923b4cb9d08122682167c2c71c5638fa163c769058d09f63b485b71c3609f471785bf1c86171416783871276173c76f8a051dea17cc7848a8d0ecd13163b484c495db1da416745bd8ed216f2575c76904f90ae63b482b895cf1fbc2cc480f891e203a572cac715212b8606880570aa51c9e59a829e886f05b421b45c79d8e3b8425685c11e12171c78e85cf1e6228147a385f3146e1c9c3b34adf972a164c1e74add93ea28523efce2f0a12144c3ef4adb93ea13ba56ccb97092e1672255c327095615e436d493f826224fc49c81a29137265444d81fa941f2e542c58a0e95af2cbc2f2802e95ab2e5433c86eb0aed1f763ee8c230fb52b4e3f489e703be19f43c347079ba21c1c6e94ad1905626040f64acf972a164c3f7845a91eb3b9c47a8ee8959b3e447ca496b913625aa299c4eb0a65250e4a1893f14352b065cd856518ba15ba1aac98501c625da069cee71dd2034c1aa49519606254235fc7fd0d7d2ae63e887d917511b962c586e50b312ade00281fc92d726544b54871812203ca3bac0910ee909d64388b9a84df09d41378ba68e8f1e5455e83328e371f3c3f187c88e331c6438d81de87e33b9c1f88ee88dc71d1c371484d971e04944fd47118e222132559cb9b093e0cca3b4ce4d053a392a063c769018e2ab46e340c7818e377a556cdd11ba636fc5f48dbc8f2b1e5455e8b9a954b19ac4118a979436317450e440d842610344974a9380860a440e342e385c60b0a547c83b05ce2352199cb9b0a020cca50fc18f108d07de50f8c41144507ce300860503bd02fe0fb81f3174d00c64f8836b15f500be4b88c5312e500a60178031005202fa546cf1d1f762a067988fab1e8e28dc4cd4a7b9b5612d46ed8ddd03f236f41684a77902a03d42b84a7393c229b62888f4294d72e6c3418abf0ac924b64968a1c94c33edc25b4a5b9c420a147114a598fd61f022ddcb0d0ad116de2dd85b71c42388c70c8bf11c1928ae2948b9c926711245818b1713422e5a2f8c6010c0a096a2f7c0cd0f8517b62f685f0895f12bc2f842d7895e17ba163c2c705ad0ad615a8dde8ed3031c6f045f1926617c216fc9331f3508261048f3f1ead0b6616c876905be3b424ebc2d91d9924ee16c8eca8413082449d42e99eb60ba23cacad10f290a7614e8b8e9317112c515491f8106275a429c90713150a7e14f8b9a908f030c423479990a61e623dac85f0f691bfe42f86fe8c23247c30846218e2a172c3104687830e1a1a316c3110c5913c65cd850109e113d622484f49407015c5014a578aea14f2221cfb31f6a10f42214685881a1a122adc55b173100264ec800894ab14a42248ae1089912d629884b490eb028408e47a38e1e1e8a439c87510e6077a523c823153622622a1cb090a852916594854294871c5c29c4a41973a0ff426c4a3f96062e7251ec409173515365ce8907164a153251dc1ff03bd28de7ac82e89467164c1e74a2d972a2afc22d4a2b83be19f43868a1494532e543f4868a9433241c5ce4a158cc615423b0c7611739283e372857a8a9f2c542a7498b96121c444c547a38b961e8a505c3f3079903360668b8e941304745df811e940f112c5434a058bda17ba501c0c30312210a500c2d512820eb40fc8dbc808f14445cc402d9f223c6c7998f471eb2) (ReplayFast.packedGroup 6 0x136a018cb03165200c2210c4211f452dae6d585a9098a1ecc25ec4bd1ba129de7d9896b1f6905966e881651ba5243e16f890e90530d9441445bd90ba021453b445793fe1c4c22b42d98b7a0b62575caeb05b116fe2de85be86db2bac2df42d386da0b4a165c36d059517365b585cc96db2dac78f4b4796d63c7215ac2b516dd031e0638b6e95db39145764b3d9bba2db2018cb5d0061165640485948e3326f44ee89c9078e2e3c06246718e3219c24b7c96f173105fe482817e89f713ec5ce4ae780f22cf256ecaab168d1c9e2808726923f2b9c5ca491388f22aac411836e8e2301f448f447b93de1c421edc47b07b5030e3868adc8067030c019470190b21c023dac9130f69314e38e89ef0d020e42628c03d024e07d40288074989b28545cd4c138762304a625c7e90e55312601d8c4792320be2621c9bd1201310638f85e50fd20d8a029c12700a530fe3a0873f0ab52b565ca87e315a930f63408988987702240604c3582a63062619c4490a4926262f3898880770c3c01d4c31843a087c48c46d78bca1b5a4bcc8af12f125160c4818703b913164a284c496770c0c1ee8b3b18573014599403b831200ea614ce371689309e38587cc8bb3176436b4b8997122e6a610c7e90e161f0260ece2b0b4d071617a85d5038a07f2286c09b08b50b1e28682c698332a6c4118a1c982f227c6268896982b274438249d593aa2eda470c8e90b162382392c5f30e49304e580881503bd2eee1d6852c838b20bc4108566838707145dd81c284ff09fc5b64c1196c2167a53dca7b16d92cfe28a8c25167d2dc67798b70981f0ab43e44a4385de303a12dcb9d04b6290a607c09901dd30267638bee980f144c7154c039a72212c06f4adf972a1fe456f4c018ab2054c54d882313d228725ffc70b14b307cc52c46218bc218825c5cb171715290e5ce8b5d14852ff60ef809f079d2fe65848b9c95e7081c069465595362bca0e3c1c702a62872238c65508e12fde152811697eb34e406f4833812e023c04a883297e72d844358a8489e71fac2794bf185be3eaa157c063055d1c46386871094033b9c77488f514012f5e6d58b951b7e07e45eb494d929a2dc25f7cedb17b12fae06687c096b32d6413b8e2a8b672d743ca89f110ae16ca56fc67d15bd2fa67a38f19146e3cb425789eb05b92f967218aec97c33ecc44d8fb487b714741ed829297bb376c5b64a859512317c5424bdb8fe6267a25ec4bd1ba52f667788b7097af0b441d64bd58432086c0ee4bd38086010444c4bd1953627a454545578cf62944334878d0aad09161228bd9048d2f3e1d68e02979b0eb42974bcb96b238ac1d6891d04152f267648eda978f3bc45b88f1892df2c0c4b74bc590462bf21bcc5d506f12f0e5bb8005133d2f066e88dd3041608140b24b599c062d625dfc2c71c0638fc5acce0d135a38545ac4bbd9e5a27aa5d2cb0315f52d1671f82c6968300740108a5b041638ac535c3ad1c063852299c9e90b650a4e14985328ecf17cc4cd87258e4a1d9a50ac9e9157a11f240ec2f50e6e07f41938c45103a159a409cb950fd2204a4e7cfb302863ed2372c6e5172905765cd815d16c21e544e88bb7139e2df2388c681142918b602b80c30c5919d60f981df0b1e09422cac5950b060a745a2440790462a6c5d2415d94d6126442b840717362e3c23184611072057459789110e2203145cd89dd0cea0f145a0808b0afd2d061018bb08e231c14474857e8ceb2774282865b94060bda22bc65b0cea1542195c457065515fe58b86b282bb2e6c53584991072101c5c7845f08c611843ca8b97140627a4597891116e605740b7832716820bdc10c866c897312e42bf403996121c42019c03900652ee62d685ae976f26f443089b6976b03141f9884717670bdc1e040e181c20bda5d8c3dd15362c5c35085170b962c0449f4a6b973627a45ca8b9b107229aa281c1f30a052ebe0ef85e38bc61882281c7ef0a0630dc3e24bad90462a6c58b8a1c89f713ec5d5c4e70b2d2e963348a268b5b16ac2d64815902a20d25d1c9850ab5038602c838901c2154a521cb9d1612290a5d0c8611521101e5cd8b9d16ba101a258cb97162e12c25b1ce210f26388a256cf250a2212b20a6c14d16c5256642b8958973f19f42a84b93967a077a35fc9db0d7d0e8e41783a29723208c22e4911930a2442326c9e90c99142e619850a971b07f42ea815908e10f461f783d107892dce5b98b9a95bb19f456e4b8b8d6a1aca5c4c83914d52e1e2c8898a970b16441284b8387b2077a5c0c71d0e3e0ffc4f3844b02ff20640bf44ad8b9e12b450285f296ff2d742814b7d9536215c5484b7b84322dd24a8c90712a12de64ef85488a17023c04a882c895b3b4c76484ad1db62dac4a68f1d0a15057604580931059052e0ae814a92df208c1f446ef904225ba0b2c6ef0dee07f20aac16502a910360a7840c96ef38841428e22905b2e6c2ea856d072620b433d81fc8a173cc45b88f471e32142a5bac14f0ab12dce597829e816b02a405a85988c7f21444d381c48097059431f4035806a012a15cc2b90b592d160a981c496872e542c984529623236c60d88de959b314c22e4a0191e207f23fbc83913b6179c597802e8a173cb451b8f43133627847d58f951f763e9c1068fb706da12dc3fb837f8a160dfa2e3cb43168a171a16ecb4505be)))) (q (q (ReplayFast.packedGroup 6 0x275c24d8653107a026414e84e71d7e3b1c7928be88937349c7878b171096141c7a785111e4a2fa476485a909ee34e42f1867503be15cc2e343db94760bda0cec075162e2a6c4118c7516ae2d3442b8795151627cc4fa80071006126c2308fc3189a1e5463a8b6116ae16cc5a6885717a22a6c54589f313ea2e3c003807507ae07e46d582cd096a2f747d1848910061fa438580c515363c3c0ce880516c23c943f485130e16141c7698e371fde3d3c5a68b570a220f6c75f8dab1292031c7038d271096002c0f98d3901be380c7c8827c87b71b5c3e581df0f9e30fc1ed8ae68937126c3858b170ca61e3441e85cb0f9e077c57388e706ba135458f8a650ad1126e17a855d0ba2172c1938b9288431e1c61186b887b7260c1ae43d78e1638dc7f78a9b1b562e543f4880307ae2c5c0628823033a2e543348677041e15da1ebcdf7172a200c289884b1e9e3c3c2108b17104637446e9876b0df21bcc1eb81a1095215743c88b1f0ad217441ed44219292031c6de8dc71a4e0b341688b3d1c0e380470d850917ca0eb42968e2b168a275c7698507001616dc16c85c50a223c942108be91a72316c76443db94c607f2107c171143506761488b1710460bd461f8af50aba1f2c27385d101761cba03ac461189a2a6c63a8b570b662d345b088570f2a2a2c20989f313ea2e3c00385071da638dc7f78f4f0a223f0c6d58949018e002c5cb8df91c0a3c942db819d03f2126c62684611f861e5463a8b6116ae16cc5a68e3710ae2f4454d8a8b082627cc4fa8b8f000e06745ef81f91b562524063800b1bf238142db8b97018a141c7698511100607440f081d91a4e2dec16684b517ba380470d850917ca0b642e28075042e383470a820f101623ba107ce2b168a3c3c5ef849d091611847928fef1e9e14444eb820f17d2077c76381ff07b63afa03aced30a0e36ac4a480c71bf238140fc82cd096a2f747008e1b0a12002c2db8be505b2171440187e9172e3c947d18fef1e9e320475f8f0f12762fa47638b4518d20eb459185e716ca07cc2c989db10561dc431d899f11d604b47158e151c1a0bf47c882f704fa00dc03a89ce893736fc6e38bdd1c02386c2848be505b217142448ebf12760b345eb8c69168a3b1c5f48f0e891300ec1ed8c80833b3c942838ed31fde3d3c41184211a7206747874421972a1fa42f387ff03e6164c4ed8b51163e1dc431d817706b906766d58949018e37e47028dbd1b8e349c16682d1167a380470d8509001616dc5f282d90b8a2e545cb8291018a212c288829518d22d144eb8be91d8e3b245b58ebf098a38342738dd11ba61dac4998af50df20f5a003c461189a2a6c63a88570f2a2a2c5c78007093e2e543f48b610f2a2cec19e8420800f36ac4a480c7001637e470285b7172e313424f8dbd1b8e2e543f484611536208c63a8b570b662d345b088570f2a2a2c2098b8f1c6e3f0c1f98b3b018a3afc1b682cd05a22cf47008e1b0a122f9449d80070e46085c10d82190fba1ddc414854103ba228435a81ff05ea112c19385c907d5001e59d8413172e127c244849b0a221e545b7819d067a001a0cec33d018a0fcc2a0819c8b8f3c3c0d08895110a30ca286c9ad168910864fa8b3308421a842e5844a884303141f9882315362ccc2a08bb10a1a2262003c985018a0fcc5ca8b330a820fb41ef894b174e19dc00385770dda1352121c6eb0dda2ea20cecdf91c022ccc1e983df16763afc0628b971e1e3c94148849f172a122424d8fef1e9e145c1f584490132091c4ad824304de2ed40ce8e0d1f2203c470a8129111e2f2c2218bab168a10842e34c339d7e3ba463c493f87ba30cc224893f0a2d325657a80ee9927018c2bd4c918b961492647c5d10bbe1582646cc0b09b1322e32482f8991327cc0bf4c87852208b40734c85825a1012371c6e31729320e13182d0990332042088686990300ec14880c507ba010432d82f7078e246463fc089010203fc0794c7d9dbe31ee77a8b4697b73c942d743db843618dc10d82191232077417b83da92ab0bdc17e48ef933e0bd4415882115a2273428788ef12a92f2e5ac8bcb1c560eb40028bda9813302478c4c799d8e2fa676f8ef50b9a173c5f448378baa20da32dc0c50cb60f0a107cf251e9e3fbc288820f1d7e24ec76f8ef50b9a173c7638edb17b22db47988f47146e12bc16e89e11e863cb478c8f0e89cf01041ee80e887b70b0c21182b6841f0f6c148820107ba0104075820f111e00ec27c84e705ee18dc10c859698ef139c447413d9a9e04f46a64bab89f22eaa63ac79510ae2a122a8c9f50e3a1974339855091eb2f645b888f50b561eac2d44c7385d212ba5f4cedb168e2f647988be8983f278416e446188c2307a638cf910bf931be75f8c5c94e716c45394c6d81e203ac04c86a098d72e6c5978839158131a66fc8e01172e14b45ac4b6b971e212c6d58d2701be37e429789491b8e0b341688b3d172e380c2968b59168a0a447638ec91d7e21345b547b590621ed2633cf331e8d31963b880a70db5318e4c98c4298c320ec1df4c5d8996141c5ec4c5b89ee16a262bca590c46114a62ac609188513166fc84f7172e16a45ad84c4983f14a43ca88571509184e59686128c6b307c2af420f971e0f7410082910082083c07488fd111e00ec31b8b7b16de24640ee822905c618d25b7c4f909ce) (q (ReplayFast.packedGroup 6 0x13122cdc4c50b36144c2d446d585a21092358caab08f21a2e41188988b5b208c45145098522258a26fc85511562282256ced30a0e16b2249c7b3123a12f2247c3dd079512365e980f08907104c23e446187a60fbc1e343f18ba21172069c0d3040a0fc222fcb950b26114c52c419b833603c2228ce011359113e4188b64884b37e45cb8e0d167a1b9c5e5442385ea1bd426a4421933e000c5bb42d38a82068a15fc2d3057d10764308b61151110065ca86d90b161be21a3c977188a25d2161cb610c0e275213ccbdd1c0109be19388ee804f0094013838882bb11245848b6680971fa43858420800f001c025849102b9091610b831f16a2185a025c00708be012a0b5c5cb0d61012e5c78007009605720b2c9db0da9040658b8ba280b720e44ed892080971184003804b0f2224cc02d89850a2e0404499831f063a26145d1855b172e026420682f70c2e1a742004101930a2e8c2ad8b9701320a4420683cb06ca0bdc34e887c80b7001c2478791009612342418461092609e4546836508c6016c04c816b0522085c20682f70d3a00dc4218165108600dc10b8291126614042468483027631b41e983df0a2e09bc40c810101f6223c136841d068d05960b28103025620641e2824507be09ba0b5c461000e124c3c8804b091e09e4231805b151a2e545cb85cb018a05ac031859110860bdc10186ff03bd05ae249816b172a124c19387e908b505ae42b877082cb0264078405b86ca2a347878933104614941f4855b1302260c02d8291081a0bdc34e803710860f14075810280b736ac4a480c71b7a371c5ca816517ba381c69382cd05a20eb47018e1b0a12002c2db8a8d0a0e3b4c7a78b971bee14b46038aed05b2171402d8d391096031427b83c51c6e27745a289d707060e1c4e38933172a3fbc16180630b16210c48687ab05ee16a410e816b1f2212b46008fa28587215c5ca88330ee2116c3f887e306b9016e42b805a84f3001c247879100961404246848308c22e54249846304f20e0c15b42799e1e2e545cb8df70846172c1c18dab1292031c7028dbd1b8e349c16682d1167a380470d8509001616dc28289dd0a0e3b4c4998b951e9e38dc5f282d90b8a0b0c69c884b07960fbc14a83df07ba145c29682791d7e2604603893b02ca2d1427b85a9084a0dd41ca8591182510961c38fef1f46215c401890d1f2212b2211c6a107950b0e42b805b972a1fbc4ed85930d15012e003815d171e1e440038461089e012c1c18b948097001c5c784610096118c42b848f172e1234241849300b611245ca88231536200c5c0893f018a206417a8c9480b72a345ca87e9091e208c249845115361bfc40180c500b618742a089dd17021cc459a859704320bdc01b8843020623f202dc0c5172a200c5e9863109be0bdc42881ff1086018c02d87710cfa2a8a025c00708c6118400384930f222e3c2478b97056e2cd42118857084a141416189dd0ea22e543f48723043608643b2869d03ba20cc0c788430cee018c025475185b61d4434e83c313920a4441188ff0f4a0e5c27384651129113e58b848f172a124c5098b17172a124c3f4870b08421ffc546836717460c9c45c885b061a113c30b87710c622dec2c8858b008605bc40e82f50db6283450b855b02fe172c3a948b9972a1fa43858421162e2e8c19380c510ae22e2509cbd106ce2e8c3f4870b08420c9c5ef885b0c2e20cc3b88203139a27642c8858b0342207417a81fd138e2974531855b0e962ea42e587cf03be1674509817e97bf2c5c5d18b950fd21c2c2108327018a215c45c4bd1891e124c3ff48b990661dc44ee858b0a8206823ffcb1717462e543f4870b08422c5c19388b910b61ffa45ccb950fd21c2c21080c50a0a0f0c4ee86a11066172c45c4ba38ba22e8a3ffc8330ee21c643ff41a38f4a068c1cb4bb5930a17242ad4b81972a1fa43ee845b0b222e02551c8e31705012e025878491732e543f488bf0e3a19f41e787dd11710ea630383a885d33d0c1744a4b9546292c5124b93818a282a5b5c9d71dbd2d6601e84de96a30bdc61d4af395e60fc251dc21f018123be2c588da8f23001c2498790912b2e543f488230926114454d894b17a621440e044218cee1e342104101806e154c0808c6c8a17142c5ca46cd930a1b32419c3270e6e162c3b8419383261dfa414c37503bd20662758c769017308c3c347ff8b1606823c8c85515362d8454889f313ea318a3a8c18d16e9158e2ea86510ac509161228b96881b063420646f9816e15ea376c1df0ca2198c50e46b98a5a301a2e3c83d0ca60a7404c80e68a17142c0ef45b3853a06722b4c65305e9142e2c887e90515126e30586091326194440c883489131c2c37e875085b7112458184d885970b2c16d43db97361a0c63543d79736142c419419d8e161fa43e540b59e8e3d0c51b8c1e80eb02d40fe40079b562524063800b08c23f0c626879518ea2d845ab85b3169a215c54d8a8b082627cc4fa8b8f000e01d41eb81f9033a36fc6e38bdd1c0e16dc289870b162e03142838ed31c6e3fbc7a785111e1e349c1668bd71c06386c2848be505b2171424d8dab1292031c0fc8dc717ba381c7018e1b0a12002c2db8be505b217144258fef1e9e144423084891e4a3afc49d8be91d8e2d145ac89ad09a6140410b8d39056e1a1c2f183da893737dc2968e2b168a) (ReplayFast.packedGroup 6 0xc540dd41c79556071a3e3c7cf0fc21f1a2a2c7e30fe213521eac29107ce00a40a883d489bf137c5ce426b8a8a23dc135470d8e1a2e7a446c531172a36fc6e38b648fbf380470d87de87b72e6c56583da8d4f03341e044d387fe19d2163c153053a010c35381be83eb0b342988dc717ba380c2698c07058d07ae5ca81eb086618ca0e3c1f5007a071a439c0e301ee156a436c9c903451d56331875490cf22fc0bf486381462fda1f7c3f707de02fa413cd391096251a3cbc797027d12b675f84ac8f6f083447d837f127e0b2a39dc41318310f861f08b8e8c5317a431481168e5320e459846c990ce264a262cd27171e34e442584c48d6f3e5c44645a7937e2792163c2cd0a62371c5ee82d1075a31a46fc8b9709ee0b1c5ad85a68ccb2c0438881de8cb33e8c7cb8fa71f7a0834165837f096e18566388fb88c231a3423c846e8bdf1ea439d4031862e00c22dec7e10af915163a588f904d51496554868a89bf1404183443585ca10d2258cb9d160612c2259c855188512c630a85388937149c384439f85da304a08dc29d02350df6332848882370184607811a80bb0ab43644031953a00c45cb837d173a1c5c3e984b3162e19ac02e89f1125a14e21beca9d06fa0e7c018870b172d0e7e0188b970fa6017425885cb073e2644225439f80622e5c3e984b1171e172c02e8b3b0a4e0fcc2f788230a821f621beca9d00622e5c58b866b104628721b5c7eb184d0d365ce8b290a8900c60188b9d16060174483886286972e3c14884e68593085c7064191870e173a018cb8f00622cec4e8834b05922cbc629803103222cec481883915ae07b4017886d0bd20d321a9c3dd05ee2e4a1a6cb3b00c201744db83f3126a0464156837c869700c459d82c918a61824439849a85932e6c1a5803085570aac164434b8812149c1ab41918062064459d4031971e00c402e8b9d1606241c43140318a4e00c215ec18b0c6607ba0ddca1f03b9020e0b9880b0d6d00c65548083137a208c15e805d120600c420981bb0062104c0418aa9137a208c15e8409173620e42de8aa9137a208c15e8c5303be274456b41bb973a2c0c1a985390e520dac1de86108063020c481805d0376020c018864d173506ee5ce8b0310c500c624c8083155226f441183f300c20d3417284df00ba0e7c48188610e2226f4554882311420af401889e7056e2cd4488832718aa318c3ec86588323240c161408380ba020c5ce8b03120e218a041c1bb1552208c1f98709018a2ccc41c8b15032215044f48aa30a4a2b8417b82030696304c0418b2f15ae179445e882687871a741e141bb9736102424c80610e12064423781ba8eb7172c25845a58ba212222d0c7e109a913fe4818b0b13062bda1fdc4ff07f60b22087c10f0101159649b893d0eb5017602e8b5d173901765b08b5d07e60c5c49f805d082a105c0678a5d078a064417b8a9d15c214945c7405d971e288c18b893f14f229fc541836914de0fcc59d80c50a8215945118b3b062e24fc599805d150629bc5528a2316760c5c49f8b3300ba2a0c537829d0fa61edc5cb8b3b062e0fcc062854106ca06441b48499104625941a5889910760b942d2871115c20bdc5ea82030e06077c17785e50b4203c2552c31707e603142a0849903220da441189650696226441d85a50e222b8417b84ed13ce1f2a2b2cb9b10721592292c5a516760f84411836e80bb24fc18b83f3018a150453c8a7f150629bc3de87bf0f7206441b2836900c20c5c24c882312ca01741a58899107616943888ae103be02ec17b80d50a4a0fac2588449130a252c5ea84db166a1ea43b482a502ce2bc40f1456597362cbc52285650cf612aa522cb2f1221288e49f8709171d0e8e17a83a303f9094e58b825286ef279c4c441bb86ca19240dd8bd5142d017610182f700ba192212ec5d514461bbc1bb425395522a92014c3e7005207ea124c25304ba09224fcc2b3174d0d4e554866113f20d4a431cb9d0e4229122a1cb9d0e2e150a333c667143605c435d42bd90c60af2413c75b01660d2c4138b8292a31c5c4a847a38c121e8a31ac1a105ea18d25bbc2ed175d0d361a6885511d61d6a364c16f0d92078a28ac7d30a290ede2048baa873f10245c78191076e0e7c43088990b4a2b8447e82f705de0864381468784321a1a5b2c1f917b915c63058609132603d4439857096bf1f843e44b5182c607ba576c77f18721e02326cb610c9901160228fb29573086c040449b9206314c24d4ab7812203c2557c16303c91c2618b87089547199c5288a2093ef2d8443989b69373279c52c496594261d5a3ecc34b089500a604880288c9b21ac4fb437d90e619343e289b7157626e41be47d1962e1bb21bec7d90fa20df454e89e910e62a444b28aaf16162ae24d5ce0113562d121abc47906ad213e42784f094bb0fcc5af4a178d0a0bda509c06107e623ac1a64a0d93e226324eac7170fa61f0a4bbc85712c72a6c4f48a908d7337dc70086b9172d24fe2948b5d1739248609288748f871f0c61287c891df0f7448c8360917338ac57642858f3a2adc14248958a5e0b345eb487d955627a45454851965e30f23ffc93b18f91eae045866909111e4654d885715150f5e5cd89e907ad1d9602083dd01d51d4e3f087848ea32e3c6938b228df311ec4398a848deb3bd42e640b59e5a02d236cc5a90a26))) (q (q (ReplayFast.packedGroup 6 0x1ddc3a28bb280d720ac42b88d480cb0bcc215405b90ae20ca012ca7b04c21ae40fc83ad17ae2de432a8dab171e349c5918b8f042e2e5c01286010c0a016c10e821f0c2e1d3202dca030c8600044c54025971e1c8c60880c50fde085c5cb821d0f962dfc61085b311da1f543e78b570442164c01282f7073a00dc07585e71899009610f821d0eee09345c780c5054a140410b872316ce118401284490b26216c5c780c5172e0a940b6805f0bce016c4ed8771126a099c032849700d601b424e81e103a2048c1598399174e03b40388c3a804b190c01b802507a6276c2c985e712690f4e5c780c501d60e640914221849a0a940b6821d0a02280c32d82f707be0f4c282885713ba0fcc08383f70e9e274c02d883b06ba099c12f822100d607444fc4c4d93b624d261dc0990b292de6563827f0d720b345eb425f8a02097c2154a4f966a2de232ac65504fe1ae41668bd692a72e540b689528cab19545cd84090826215c61d481f903e293c51046558caa10241ed465590ae1952621cb971bf2085c7008e371c1a38545a28bc31c5530a613d82cd14f509ee6218c28839b073413d422b8456089c0de4c4397aa190c2284c3f9b8e2f7261ec723182234e469380de98772a6c5638a8a97eb38dc5f24bbf9a4e2fd24d6c21f135a30a219bc413150e2a4420483368d731ae410b8e37177d1ae635c8e371689099649f826498731fb43a54b1d97320e5c4e48bde8d93182430586c916390e4e15d8a08828f051c0b88392986b2e3c49a80ec86b7276c1ad8b7698672e644818396985b1fac3e548f5899623d2613ce191c5d2ea652f8a6517512a8e769850717dd23d655188f48f3f2c0c3cf475b958e1d6a3e6c7e10f992e861fe835692c721844b142eb95362e82141c9e90baa07f440f8afc84d32cd40b7826905d5060e0a981bc83032e6c417818303020a0a612c5810d6509265ba814f04912de60b7826913112d265ae8b9c95ff02b446f4a0d96ba28324aac095011e1aca3c4c1fd0dfa177c3c4490f92aa2e720b3c1670cd91d7e4878b9a877b077c1de875e88ab104c22a8b489467091c1258449186928865128c2d14411aee33586ba8feb2cac3fa8abb16f114e629c8b9c921f2afc578476195fe2c6c3b0475b94662e52182c409060911065cb87d30eb510ee79285111e5a3d1c7a18a3713c212bc48742bb857610ec220888e80eb2b3c03a4647966a2c943238b9c983f23741948c60954717ec5ec48f19db62f644788ee890370b345eb478797aa105415b4311831e0c4440d40e58f0a03943be477f8f0e2a8c3bf45258aea1492609c6fd05ea323c0fe49fd8ba2158240ac9fd102925f62ef898512f91456385851489e72d842794c0f87ee223a228cb971bee114258ec1df10622c72603c7230e2e0bf2600c67d0fd21bf43d0453993e214e25bec82b005d2d6e5ca8ac70dc914260c5850894930bd4415890311f51f763618326860b11e4182475f92362d6a1b1cb9506c6177c59786830fba1d7c0fe85d5105e2922182c30511112c165638b7c806b0c7c01a4539960a14e25bec44b16f92fde5588ac30e951846186861097d30c7c5014ae388922b8c2704be7882e0bda517cfa1145e3e8a3b7c8e90edd2f8e4de868a97bf157404c80e897b7031447e48f197b223d44788ee697a30c9c2ea867b14912f2e5ed8f44976b16441ca4ba596522e925d8c86919112ebe5ce8c8d08992e9648389f117492eae0b7816d0ef92e8e008800f00c6033c40d41f7961629340fb4b9f8fd21f2a0f7c2a500c207ba09bc18b108103de09b80f70efd2e0e5cc808701260bd4483855c97030c9c1944b6f83be163434b42b5856a374406389491b562f9c6e942a7971e010c153486d87ba21b25b4cbb117310d4e1818352805300a45cb46358c6a2e625b2c90918a925061f989dd10720d620fac94103e91f6662f87d884df022c13747ab812e1eaa3cbcc87171d101e58b840683e327440f841d583aa1e5a5adc9ed0869020e0ab80828967240c25943b7876e2e723b2c765171d120e204848286af0c141ab487d88f221f2273c4e7171d1b5e48486d696b32ed45cc4af797462e62080c1011731176648485d8943f2dbc5ce4815920a2052405caf71731128e3ca84a28a97104410e892e8a732e742a58c590a711e8640587848c530ab431444ff89fe2e623a2c3190e890a163d08284842b085461d431b8636287a2f1c9090bc50fe61f083f8906b20d4446420b8036005c1054b3780420074105406580be01942154b319536121a574c04301d12a9655e8b7c92ef2af44bb465d8cba07da253cb35094d2a8e3918b3515d2135a12eca9d04b900263f8800884e3077c58081f30d1107c64ee80c5166d061613881f103090e3e1c78b9a94471e5c1da402b87e6018401549e5958e2da24dfc591158e0d62161c903058524b64968b9a936f1f1461b87c0932301740f2cbe303c9259659785df005d24f63b8809b0db524d6096863a925b0b94559464f8e961c2c327475b8eb62e5a48ec449160a2d9a41acbdd0a7e29ea1c7c9ff157e0e3a400cb9b0a02200235bcfa305be3eac35b4817966a2ca426b4435902e20d2171c2ef057610d2162c2c505c524465c7803f024e03aa0fac1f5168923ee4e881ec91f3247410548f796b207ea45ecb950c6607ec0b181e8862b05b4152826c8377) (ReplayFast.packedGroup 6 0x38bc3ef8e19059237da000c0011a72098c53d80231b56000469c826314f61ae40fc87510759008e5c78d390d72212c14a401187e60314036400f84b2098408b400180222e6c3918b8f059a29ec35c800f17ae008c5cb8df71c0226b40388073018a0fcc03b874500da09ec2948527000214dc4ff892a80ef0b3453d8b8f00e2008c5cb86b917ae00445cd8dab1b7a0b441d68b370ed61fcc34183f3018a1fbc39186a5165e09641308789000a0bbc09180630e5501ce1668a7b0d722f5c3918c1080e30b3453d86b917ae00440b28b9a80470b3453d86b917ae00445cd8723042e1a92008cb8f109602140118dab1a4e0b3453d86b917ae037c5638d3900e600440ff818900e1012616682d08023349c1668a7b0d722f5c3f4807300461c8c4258dab01be34e471b8b450022021402486551852000403b8529167e23b425d86010c3e1894099845110ae042a03bc00110ae01dc4ed810a80ef114439182f7158e085c03b86010c3e18943028ad3092e274a099c2170e662b4a085c593158e1d3c547883904bd01de5bf819d056e1ccc59a85e7136101ce1668a7b0d722f5c0628e37168a02145cb8df9042e0a447008e0d1c2a38ac71082251262310c42b88028023008c0088d3904c629ec35c8bd703b22e3c425829480231e5404280230216008c00881d904fe1ae41668bd68023008c0428011000211943ca80490caa36ac3918b951b7a06542c987ef0332065c2cc84a505620bdc1668a7b05a21ae41d68dd10422128c22f81b300e601dc27e8b5d09c20adc27a410b985207fc0c48b951b7a38dc5a2810b00e32e540388b98821736ac4a48dc7172e085c16686d4810b02141668a7a810b021471b8b450046114408586b9171e212c09987231b5630445df4133818a02145cb872300460b3471b8b4508a2098410f86b9171e212c02486551b560fcc3bb813307e6087c28080490312018424f82a500da190c091851d0a460b9c15d8436826736f416883ad0ed61fcc3f48b9902662e6426683690a822c5c0d04133964e14144768295018634e40f9890516d1042e5ca8061093e05b415281e4810b086c0118049010a1ddc1f982171c6e2d1432a8dab171e03141668a7b096a1ae45eb810b099a0da4599806d17320f846de82d10265042e5c7810b1b56349c42580df1a720b345eb82170fd2031410d80490eee0fcc3918b270a0a0f7c29484c10a4623b4311813f0f2a127c0d989f30a6904fe6d58d27171e212c06f8d39059a2f5c3f480490e4604fc0c481d703ba00041738a5908562b1c42b89ca827f0b345eb8dab096a29ec5c782911c1a36f439582d1075a2d042128dd105c608b40cd4133875a10943b587f3104618d2085ca8d093502166d58b8f10960b3453d86b9187a2f5a011c2cd0045017e2f3802593b618ea011ca7b0d72008c0128d39171e212c14a402594f61ae45eb8dab004636f416883ad0fe6082c62187e916f2195439180250e4613ca012c13f004a216c02f885b0fd237446e986f30e4607fc18c85930eb62a143a68b4d16ae18042f089db13a61d3c514863b11c6125c1ae883b02662f0417981d11121017e13d800100be0c4c56f875b03e62a145a68b5713b6164c3f48dd11ba61bcc4e98a2911c6125c1ae85db17820bcc31d889102660742012c13f0fe6082c62187e9001e1c8c085827b004a14a447681b30c4618043128085171e211c26e886902f5009606787f30ed607541b48b9903c207fc1f9802483c30f141f08b17034107560ff8a5d004907462228b1f0b7505ee0bd88d480e3178c2c98adf00e1042e3f4872300020d940d98b8f07960f843f9876b0a0a03141f9810b004906ce391852918ae23b209fc7f30416310c0e8813f0a4e0d941e583e10fe61dac39181b3018a2e3a0d9c3c103660fcc08541b386ca149c1e083f3004904fe0e885270fe6082c6218dd1001e09ec06781ff004a222402c81b30aa5042e1e089dd0c0a179c3f4858d0c7601e403d8359117e14f44158771068221fc37e810b02661aa422e82f315c501c61ff835a804b164c4ed83591062114c5bb8b98802b239c47281d5076a04fa007c00f002a09ea011c1e114f6008c18c831304f5008e53d86b917ae36ac0fc83ad171e349c591865516f200940f087e9044224fc5ae8b4d16ae09342c9885b1c1a114410c85e713b6200c038806b133e0bdc1ce8e2b00461e5c3f2424d9c6e2d12110ca7b03c2216c0128b791c6e2d14228868f150907866d58a7b0d7207e41d68b8f1a4e2c8c39184f316f229ec35c8bd7004a36ac0fc83ad171e349c5918a0304f6078400a8723049a19545bc8a7b0d722f5c0128dab03f20eb45c78d271646280c13d81e110ae0d94133836500021fa4391839b0bce38dc1108b4516ba2d345ab807108a108862f387e91c6e24ac5a2867d08a2262419a822084cf141429485271509093632d824d053a2cfa126c857171e280c13d8365018a164c00a80010e460f2432d89dd020e14a41ac876f01d624ac415803d1802310a110cb35056d07865bc8a7b171e280c13d81e114f61ae45eb8b8f140609ec6d581f9075a349c59187e90e46181c42a836516c223b45c989c31732240c1d441e1818a0d941f988570782126c2948a9b1511074618e831f04f501c642b872317da0adc42282f30f521df4365840b0ee227944728a2280db)) (q (ReplayFast.packedGroup 6 0x36ac4a480c70016170423282cd14f511962d88dab1292031c71b84f315d62f942a1846516ba03343f489b688cb16ec148871717322d7425d8907061a188423287170b3d11961ee8765020e119425845c19bee38142db8aeb17ca1f7c1668a7a8b7736ac69c884b1a4e037a2d8cdab1292031c38b8e3716ba0b3453d84f31c0e2bac5f285430fbe1fa46fb8d270f921d0439f873d18062d746108717097617c4300870d160224544498a86832f16dc0cb45ab97ca2baa0cbc19715d511f6563847c8b431d6c5ca456184c614c22a1ce070a85154e25089528a87380c144453796ba27c42774535861a11e453f8b890a67102409b44f59c1a144c61344f38016381c2db44e99a72212c16044e3856a37e40058e050b6d138614e87c289bb2af429944cf89ee1b62266ced31db62532076c61d01d9130618b8b3288a70fcc22944a5972a0ab40b7899086ab0d542af44a387ba0c341e2448984921d0a236c90703fa0bd45c180e312e9119e5cb821912b511961e484cf0789117e18682f888a7018443141c39526244c0e142b18fda0ac2228c5b114d9113e3a3883e866b2d744ea41e5972a127c0b68335054a01840f24445962e2e42212c2df1f463eac35b893f0cb10ebe78885b1179505fe38587cf0f9905f64f6817f02fa1e62140c14f172e2c5c0a9882315362a5a124caff11a9091642a8832841717443c789850ac1078e5ed8b8e837f37446e9820b139e1bdc0dcc1f9172906c60b7816916e505060ad81a2817b06fc0dc830d10460c5c22c846d08ce0c7c18e8a6f14f22a0c2958b5d16ae2d345ce8bd5017a112458582db09b60bdc1b48c89040605040f18b4d017a2c2c18b830d16ae2a0c53c8a6f14fe119c5ae8b9d03720c7418f8bd50a56112426d82db06d2322417b820302820d744718139166a24dc1a387e10bbe20b412288a90361091653c8475029e1a120f1c899048a15d40f18b8e848b077c5c78b3505222dec124816f0e3e0ac20f1c0430c6106c6457897a82832cd441188a1127a24dc0ef85e5068d04e64748c64817b2d740dc830d062e11642368467063e29fc5378a79150614ac222830d11d206e418e831f16ba2e745ea852b08ce2d345ab8b61104611642368a7f14de2a0c64481390f761efc0d88c8911d22e745ea8823166a056c19382f5017a2e3c1d78369143a05040a981df084a0dbc12889c91152177c59a81e302de1564479897283c71c9c00a877e8363135c17b83690406056c19382f5034621cc5ac888503be094445489788273208c53f8a6f02b629fc60c830d064e14ac18f81b9063a119c5ae8b9d17aa23a417a8b8f150632245a68b57104611b453f8a6f14f2054c0d88153063a0c7c5ae8b9d17aa2d345ab845908da118c2338a7f15062cd409c872702de15641224139802a177c1a387810f0626c4484816f02720ab43de81df03c6018c1288689050106c626b82f706d2080c2ac887316b2068c512816f068e22140d8835d089e1a14635444f83be2e5429e87e317f9111636d8823171e010c5ce844505ee18c450e86aa888b1b6c4118b8f0086228415b8a1d02b61094143830b0cc22cd417a871905da0d1c2ef8736884b010c2ba8286875f21cc1a3428180860a1a0dfc1b9104611642368467063e0c7453f8a6f150614ac58b828111d2238c5ae8b9d17aa2e3c14881bf162e208c4d741bf95de06fc5e989c9075e2c5c41183690202056c19343af89b2056c11f80c501da26ec609428194de0c3454186db171e010c0dc845908da119c18f831d14fe14ac5ae8425173a2f541d7869d09b20a04318442585220c7418f8b9d17aa0c3436d8823171e010c45089c9162e116423680e90276022411f823b148206fc212866b06161f4c4c08488884b0da45ef41b9861a11642368a7f14de2a0c5cb8b17084a11145c7842508b211b453f8a6f150606e2222c6db171e0b1c60c41b991ca06e45cb8b1710462d5c3e7844f0ba21ce42228326889f32245cb81b9162e2d5c61b87cf0f720f4c1ae86690cc60b1c19385d903be094445488af0bbe2c7c01744459752289a21bcb57169a0caa212ca7f084a2e5c18b830d14de29e45418669086e17441938c89127a1d5221bc30d150629e45378317086e2e5c3348927064d10de36d8437014e1dc221bc317061a2e5c3318669162e208c49e82f505da1572212cb97162e3062205cb95017e062c0f443d3972e160c2a387d506550f064918b9c876b27cc5cb844b15f211021d4c5270812138a1cdcbd916e217ec2d5439987ba2e4a1adc20b0e0e2f0a19acb9500c2127c4a9431997360b9c5594307971e02241a542e387c223cc5c742c990b60c5c1938704856300543a9835c852b294432e4267861a149c237425f90f6221c46c42598316008400e8019092222f2126c41716e90886331865e84231b946178a0e83c31e542488a8483b32e74483854283af07940f141d589a60ffc22740f3824e00f407941d18b261fe402f40258b2600920d9c3dd06062cca0cec12510e1066e5658b9a83332e546de853f187d065e3ef8be482e305c40ab857a832b2e5c58b808482f7240c5cc416587c21ba209fc44d181a0c1a099c64305f9048e3d087ed0b41045e55f8a90821705bc27483ce810b2e5c38a86ac80ef34e45c7884b052901ce208868680e32ec45cc406d8b82170c2fd8ede8047) (ReplayFast.packedGroup 6 0x10d22b6c71717390a7e5cd8839157a15b40ab829e850307e45e7414985020522399c591105109764f4825c8d6f22cc46986b68e572e742048527121d033e067845303b91c6653087b68e2b243413e47139e2231ea387cbd90bb11c3641187d0835b2a6c2258a86833f06b40cf81e68d6f3ba435b42ab89fa0fdc155470798f63c3a37bcec7061d1bce2c78b768dcb023417c46d993ba0fcc12487050f2a254c5cd46d7979e2eea36acbb116ed1ae60b6849f03ad1ade7698bee8d5b2ee4170403996ba241c01c430f8b820c3a090c7730eda2b02026c0cb0099028605081250241060e5cb8b17021220240c1858280a32af40288b9a8d57241c57d437988120de2354cf250a223cb47a38f4318e518ee31d8f948a6f14dc13bc277059d1a965cb8df90ca91a7e27e84f9174d1a265c78125156d0dee5c7837b01e203b4021868a8c3313d46fc87de8b633b1c2d843eb87e603145998b1507c20faa2e6cabb165615222b1c3e1078911b6592846c89973b2426544df814e2272228c30d07ba137a1d7c451075d10b65cd842d181610c226fc5270785129617b854c891f1e0c4d884a50f011156186848e875738dc5f243619f66299c7da426788f2099a18ac6f5059a17320ccc215033236aa131cdbd04c50c3e63d85db059b17ec76d405387e6014a028c795158e2e54152816d00a2075a02ec78300ba2bb208ac8c1116a2282071c0e3022a2bb211bc563173508561668bdd167a2ab402440e993ba0d8460283c481b7179c30c40d9846e08fc074406f861a0c241878c3110b6246417b869d0d0e023445285230a3a0eac10a8b970d1201bc06c89f513e62ffa06cc30d011a229459840c19e1e2e6478c8f330bd610ea037cb971736140406080a3062a2e6404c8a0907261c2c3c980db01b201bc20984ef162e160c0a98455037901be5cd8501062a13c4245888f00de2e9426f468990b60c3404688a5172a2b1c542421592320c3c17b821483af075c5ca408d86121a7448c83dd00820234044829101d114de3448b96864b2e5c3858519190a082a046c08d18620c3c17b891901820264051830d0d0e2e6c280853716ba135c2098a55172e010434f83150e161e4c0848583053a0c9234fc47d17290c960a9832503791a2628982ce8a6f1a1c5cd850118620c3c17b830d0a6e2e5c5cc89071612283229bc4d708262a6c2434183853a060a046c30d0a6e246418782f70d120c3c17b868717361404618844d1232112433587d30e16023451d4689972e0852343c30d13d22af43c84661972e2ec457c81df0cc6167232fc70b129d197652885d505ea1744311465597760b3c2cf82770b5518ee4f080471e8518d65ee81f88c4b2f340fc462397322c5c2ae44239306090c211462188922a5a30fc09b17c518664ed802e8c1b208c4de88a0848b274412245ab9c1a2f32273ce1511710cd643381de84c715846e38b3d033204de6d58c8280ef04dc03b85310a6901de09b860d1736031471b8335173a065c6fb80771b7e14c456385ab0906268411b823f09cd01de71b8137032e37dc00585b715d62f9427a82890c3201dc49f82630c1a2e6c19a80c507ba2e74020834b060e23f411f810713420f1420889188c3334e44258d27104e06e625a8bcf1b5614fc0dc41978b6a065a2d5c52d0a6a16dc27a85aa8c1b04dc71b860d1b56252429685350b6e2bac5f282890c321fdc5cc46199a72212c69384b48c1b094c5cc45f1894627740178b988bc32194612446d88da2e62160c5610581176e77b8b468bb33bdc5b645cd9dee17322e1cef516d901b64eb806c8b83275c77045bb927601b22d8c93b1dc1167e7168b44856b0ad47024543856a381a005c2b50015031e0638e048a6b031c703452d818e002a06fc0df0a5914be06f852e896b037c70142cd859a12d2298c2cd0a610b8e4ce82e2839f2d844b1413382662e720e6c1cf0399142e38f871d0a1513ce1878ba2897b1e1c5ce44bb8e263002222c1f316dd0e6642a8b64860711145cc429593de0a52108c211172909361818398831b0634126410b82d2042a1d6cb1313310cde04b8a4884df27a45524259810e09ba105c5df0415084e12c8b94827f04fc5ce41678426059a068cb570fe900d6068803485a3217c40a427f8e1e1b5a131cb6100ed04de09b82cd0fd61c2c03b893f066a2e74298888d14f61c040cc869f0c0214d4563874c826f34e41318531106a349c27440779a4e0d4403b82cd066a2e7413f888d14f61fbc3e9860d0f8a1c543898605069e29ec44684790a4e0c345508b99073e2c045cd8337026d09fe385827f0fa61f0a13fc2cd0a62031c7038e3709e62bac5f287df1bee1c2c03b827f09760b443f58509047626dc066834a85a330840618a9b0c020b421a8ce37059a14c40638d3909d2212c41a84f315d61c2c5f2854306a2037c4a78daa85a32c045034077859a14c40638b951b7a371c41a84f31c0e38dc575870b17ca253c3ef85431b5637dc03b82d1075a2e545cc82911842033430c861f109a082c25e44b1901a1aea232c85512010d466df8b951a72212c5a9433588ca0d446df8b950b3e223425883351a72212c6938b528b3f098c19a8d3889630d446df82b509e6150c16c8e3717c911961a8827f9b7e0ad413f84f31c6e2bac5f2881b0a850d4638b84650fa61fa41a844659c6e))))) (q (q (q (ReplayFast.packedGroup 6 0x18f409084a882d734e40b58b8f1096349c10a8f0f173620e428885071e9e208c58b8093012a0404236890b1fde115475f873e82d715fc5cd41218f4e27f2052cb9b062e208c58b8a9b0eb21acc17a85d107d502865cc89bd10462c5c01689030d9a15fc5cd4039973200b45cd8d270a622e3c0be83db1b7e371c78781a11a72209c31a8281014202b405580a71ba600e44e880a506f900e601c874503ce2f9c24d40398a0e14c41ed8dbf1b8e18d429a82890a5a383428985b9171e0eac16c8ed30b8a0e1c425851117360f947d08e370a1a2dac63d85d31e9e38346938f9104a628146d585f30b363b242668f191e663d1c51b899b1f563eec01c8fb71f4e3e544f08f431e4a3cb2050c02d17321c2c0318121014100e625b87b700723fba050cb9b165e208c58b8a9b13d205ac14f86b30142197417a85d108c6242c22e861d0795068638588510de504865cd8b2f10721c2c58b89bd120627440d0869101f2048446988b306fb21543824309815a029c54d88611145079e05380ad10460d5c60b819f8c3a1302052c823162e26f43d1819f082610d454d80a483af26f461940a58dda0294451419f86ae21ac54d8be282d72e6c55e846a80bb1c2c2ef878f00b903be3e787e10f1615f2050c81f0d461bf42ed409f8be61092042c0ad09bd019e5ae89f110a500b63858a9b171e018c1be8fef1e4a106420989e913e627d45cc8b171046215c25c80c50b7a05ac1b3836506d2251471b8323005a1e3433486931436188c280816d054a13c405084db077e12742458067171e031458b85cb010a1a8411f881901dd019e0ef81ff0136027c29e82f703ce1564319819f00cd00b6769836506ce0da44a281f902023c3c4f989f50b7a3d3c6938531171e12e427486350a6a141c42b851110462c5c2098f910e162a6c0318b69064e106c22585cb04fe156c17a80a70b161b6c6df80770076209c2e282f7179e0e1c0b4855900e60a242e7815317ca28142a3802d0f72154a016ce0d06d204041938ed306ca0d9c4a281f91e1e349c5c7853109d234e431a884b0a0e144458b870b0a26172c13f855b05ea029c2c586db1b7e00ec41382f7179e05a42ac80730a1a054c6fb844116d6151c5e68dab18f61ee42d482b909423b24266802d04ce3f0a0b5cf0f171e2e6420c89f50972349c1be841305fa14c427486350a6a13d41d5816b1da6205c26b8baf13e616f47a78511162e27a47d18f251fde3e4438581f91c6e075c42b8823162e27d44f984130e162a6c031849104ce29d42ff878d0cd2123c50d85e50106297c53281df0fc21fb404d861e83af3f0c18485cb04fe17940eb87ab0f621ea2033c067000d188e0ab8a6514be1e344118b170e16020c3f087ed09520e5c3a1812288370da45c780c503fe161417b82f503fa057c311800514850c8e46888b711962cec008875703da1b6c0398939014e15a2184c5071a4e14c429a84f50a5a16dc16c85c5070e173c502870b171e018c0ef809b013e161429e8dbf104e2f3c2868b6b18f63cc47a38a3713361c947d9890d08361e3c2ed41d7971e031442b8b171536018c10085cb12122d642ad86a1064e0bd41e583c7014e162c36d804106460c2448c80d9128a05a42ac844102a6001c2a381d7020a101230fc4a9148d17fe09c8b1700c60bd42ad81df013624f439784970bb7177c247455b8b9624242ad45bd96c216b64c984b282d727d44f985ad018a215c1268165148e026c22582ed02d516b654d88610f46077c126861e88332a6c5c7806317322c5c4118c1902b6054c20c836902021d6c2d64419971e0df45cc8b17178a2a6c4118c190cc626bc25c88571a4e14c46d582150a6a07e43a88bcf051214b42db8e3717ca0b644258d390a223c947f78f910a0e19247a785bd08123f0c54586d111a628bc6df8ed303ea17145b586f50b9e28147878c7b1e623d1c51b899b05ba1c944f08fb31e86106479683c31e320a9435b86cb1d9116f65cc8823162e306433186491e9e141c5c7837d178a2a6c4d784b910ae349c2988dab042a14d40fc8751179e0a2429685b71c6e2f9416c884b1a7214447928fef1f220bf440b850d00da1b2c2de8f4f171e1244133849b1d7e3b4c7638b6b1db60c547878bd90bb6173c78c8f31140a3cb47a38f43146e27844cd8f951f5a17e425685af05c217fc2128fbd07ca1c622decec91f862a2c2e08315118e233451786b70b9e00bc2e18a050bbe179479883351e8e161451b890d0ecd16b654d8857064e2a2c5588ac3118e23340f6897f13060bd405480ab014e16b44e384a90e961f3c2de475b855e285a39acb171046056c4de890307161b3432b46cb9c1a1c2c28985a90b362f346df8df70fd21b2c39a87a08c932d8436484b289732ec4379437d96ba27c44298b9884cf062c13342af863e1922153c38b11320abc25c82a6812f022c04b837c8787018c3ca86d103ad023604683c28eab16a447a475387fa185c324422193de088207ac0f5176d1d3e07281fc8e8f2eec29b4743969a0eb21cdc39b1e311d066e386348d232cbc348473f9f422e6c1f28f250ac214b429a85b706da17141c385cf140a17cc25a828917ca2c3463d8f311e8e28dc4cd8fab1f761edc25b8fb71f4e3e544f08f431e5a3c645ec8edb1d8e07d41ed8dbe8a732d7429c473d8e961e8221ac85d122e) (q (ReplayFast.packedGroup 6 0xac62f28970829308740a442979c1a144c27341ef85f627da0e6c77111ba20ec227409f9736127c1f9892d063205b422981e5039a25140f74045808a0d8414b809e855f3afc76985070ffd0986413862481cb208c38589e904c228845188a35149a0ac4072414391d623a46288142810b2d3c04242a78b261b7a14ac7ed06b9098658b86ef0baa11c2116ca1313921d5a115c2d50c49089e2e182cd0bb1088603d807d17fd087e4f484ee83ef2b1c54241e784861b7a0e5c1f31859069e19381a703f906865c780c500820f745ce8797060e036431b84da815b3b4c5b580ac82bf07cc12841179d923b6c4a640f98f9e2d7a07ac15f03f503be711879d1c4103465cc82f50ab502b62838c7a815300b4050cb9d0e2e14e2042c9c1075900b654d800f08f602144f4802d171e02a405680a101ea2e62056c4c109360da4268881f17322da408081e7171a155a054ca15001d0286042800f171e2cec110824d06ce2e645d081a0810b003c0168063010a02842c78c1b173208745c78a15055e0bdc10f8753123a215c10b872301a21b54382866308ae0c9c2e883d2814302840168085042e087410f800f0e462e3c03181f71536285442b8617055e1d4c5cc865b094a24745d8882307c208d41b7809b015a10dc05482a706ea1ccc1768c90815b2a6c411836f0136215c55e89e9015902a63e984410cc102860078b6104dd02165cc800f08f600b43918085171e0f7402080a1001e2c5c23d8abd13d200b4062879710722cbc5d883250152022c50a40a988d620b452680a90156161407781df0bca2b5c2f889cd117627640e540859536215c4118085157a27a407c8839165e0e7c49e8bd1115e2592056c959022e0a9a050c00f005a2e3c07a8227157a21ac43e864d008208ac1ee80a1015a3052113cabd01162fca011c53500462fd2104cb17100a243417a83f0814f02b40538896833f020c2034195939e011c13e409f9f663ed4022890d14ce18f2007cb99162e003c25c866313ea3062007c02d013e085c5cd816d043a087c0cf8b8f00c6031415280110786082442b8a9b02722ec458b872300c60984007838d13ba04b410587370cd215443c68653032a077c04d893d0d1622a449c892903d9082610e8c311915027e58b8a9b1046027c25c866313ea287204fca9b10ae019c0cf8b9b005a2e3c03180c5061e0abc04f846104123c3c5c7802d033e0c2479285110a0e349c298852d1c1a144c2dc8ebf09d218d429a80230b7e2fd42dd830f013e126c7698b0d0dea173c63d8f311e8e3d3c51b84af00ce3fbc5d88fa303f21c8c6fb82951c02385460e8ec71db62f6478c8f2d1e86278416f8fab0bf2196417085af095a38dc2d4420989220aac5c780c5045a089c34784bd06f614cc27c812907e9027e0318b8f033e0c3c157802d06123c9469385310a5a383428985b91d7e13a431a8535004616fc5fa85bb1536215c411808500ce3fbc5d88511162e3d3c7d18b9b03f21c8c1b3836506d23c3c1918bd504f604041c38ed31c6e0a5476386f7121a173c2d488f11e6212b478c8f470b5e1aa41d78a3704120b8404f430f9e1e2e3c0cf80c5005a0c2475f8a9b10ae208c0428d270a6213a431a85130a6a008c5fa852d1c1a16e42df85bb1f863c9428380671fde2ec42888f4f1f4607e41c385cf061e08b410c821b044e24c400889cf1da62c3463d8f311e8e28dc25787251f22266a187cf250a6214b470685130b7214d401185bf17ea16ec1c385cf1e9e1c8c6fb82951c02385460e8ec7016a317471b85a886130c242c784b90bc6112c3318b1718310c260cf8b9b01163f0c5c783dd008201dc0338fef0a262ec42888b171e9e07e401687231a4e14c427480c50f2e171c59d86351e4a37dc1928ed31c6e14d40118e01140217145fa850d16d61bd42e782950b523b2426687071e623d1c51b84af05ba27847a18f2d1e323c3a05acf25061e3c6479886a901690a566fb8b8f109634e47068d27179a14bc4138dab1b7e11045c3419f833e2e62140c5af13c20b84212419f833e03d64308a9b17c6026c41189bd11422d8445988af050227d44f9899301e90a065b082ea84430624019419f9736022c11080a9015603bc3d1819e84a72d843ea8a990b4d08860168b8f00822c5c39183dd018a1e5c2e38337064a07f2046c3dd05ee02320fbc3dd0d0e196a0e5c7af151503e659788391212179456b8a4501f222bc0e241c99b56197c6df41a196c21e8c55e86f8833f240c5b0858510d6112c5f984870d36231c5618a990307135447d416b83960722090c0d905ee2eba052cbcf096a251c6d5894f1b7d028658b870b0b8e0f5c37e81fd0ba2060a045c4910812099a01cc85b0a8100b60168b9b142a00b45c78063173200e405080a9015a02ac6a78dd302d6162c2c48d270a622e3c2748d390c6a3b4c5cd8e37011627441be408b9e1e14445cd82531b56022c5ae895081173fbc7c88b9b10722e3c0628f4f0316022c0438a011a4e1cfc42b86d909463afa050c02d171e2e6405080a51c6e04820b5c0a7015a208c0b58745033e105420b8be70d3a11440b28c16833f0d5c54d8897033d05ae41189bd061104860fc8ed317363e441298dab02d605f441c8823162e163c2f186f30ca21bb433182950442292c55381f705ea17542e885dd08ba21e44418b111592) (ReplayFast.packedGroup 6 0x349c29884e917ba209c5e7853505120a5c0ca80ad0a5a16dc16c806d070e174c7a781a51e4a349c29881f909d22f7429a8827179e0a2429685b7052e0b647068f4f1da62e6c0208e370a1a01b405683870ba63cc47a38a37095e0b744f08f431e5a3c6408b85a904c237dc039866f0291069675f837c832b07e45e78e370a19052648c865a813f104404f414796c22a6c24341438e16383471b8c211b7e166c4b38daa827307e469c85610a5a031c27482790105048e5cd840f063104760c3816903d1039e1f083dd0a4903960f9836a805b276c4fa855103fa20844158a27034a00b462788d6801f003c29380a0812f1dbc39b4085904229a450d402d93b62372007c0a1001e03141528b99005a2fa45f3840901520ff40518a3b1736104c072808501ce215c3848a9b0e69021641c8abd06b100b60078085005a025c5f48b9902922af417b8941039e1412042c097010a2e644118b17001e2e6c248816d0a022a6c19984f1086620ec34980a9153605b42488823054a031442b811d024607941f98061158e23842a082bd040a1b3a091c35911ba29d40a18afc823b27744e88b1505a5025e0078b9917d20a940628317012e00b40a4861705ee028c51d832101cb27744ed81f101ba047204bc317001e1a5442d80851732208c5f4818b162e03145cd8491153610bc19984f1107604040548097054a050c4b588dd024a27744ed8874812f1a4c4c781a3064e152c46e82f705c5021606283dd061a02140738b9b0152215c55e883911aa2744074408581160282041c50711d223ac6288194801f003c29380a080bb26142e881010606242c0b2400f9732025c0c58499062e003c07280c507e6018402e8b99012e062c00780e5060a102418b884115560fcc06288230e8a2c5c3858857010a13043848b1505ee21b428b86a109da19a4041894280bb2e6c597805d01ce150442b8b8a81cf1d141ab841706a5025e0078b99012e03965ce8b2903b1025e0628b99012e20e442b80e5130a1744080830312160fe44b240e59732025c01680e5001e208c07382c915362af463581390cf6069a073cb17120626f43668b2f0f4612cc187860b0aae19440a340e5907203144f4808b10ae2a6c55e88d50272236c0728101130a174448583f9060503962ea8407064d025e0628b99162e003c3858b9b092210240c588230116215c54d80a9012e0214072829d0faa039c24b81ab040a082c08085df130a17444dd890b06060dec30e8885079611640da8073024506d62c185950cc618cc17682510f6206d20d5cb9b01161c2c5cc8b1710462a6c054809701ca1f5407388e511d21f3c0078857010a3d3c78785071da6144c7068d270a6214b42dc8ebf1b56085429a84f50b7e17141c381f91f461444193890d0cd2012c6df8049179e0a5c19182af1d8e174c5518f191e663d1c51b84af0be606ac51389f113e627d47f78f2517fe3cb417d8f43095a0a020dac7a105e605bc21941ab81061fb45d440e7853a062c5cd808b10ae03143b886db1142010c30e89c50a7604ec07380eb035604a45cd885717d212441558409018a11cc23b82bb0d3e307c4cb83f902d20bda0d5c2c7037a2fdc11d858281cb003c5cc8b9b1046022c42b8a9b010a031458b870b01ca082c4c285d10a3226ec1818073052218741bd81230cb503960078b991736208c0458857153602147a78f0f0a0e3b4c2898e0d1a4e14c429685b91d7e025c6d582150a6a13d42df85c5070e02a40fc8fa30a221c2c79285cf174a03947f78dbf00922f3c14b8323055e3b1c7988aa31e8e3c6451b86a91e5a3d0c4f082df1f5617e432c82e10b5e12b43e182fa8247022430b4085962e1c2c48189bd0f46021425981d70c1a068c30588e7092e048c3398308812f2e6c04580a91536215c5cc8823162e003c38587d30cd60c2c1b781ab0fa62a6c5cc8823162e003c04b8bb10aa2278c05d8666835712ac1a0832705ea07f462289d90ee2159c0d58a6301f212a2072c04b13c9003e0078b2f16c214ac0628b9901ca0c5c24c81b307e601840c5854100ba2a0c5c540e58a56003c3858b990a9a00b40628b2f16c20b24411817d066206d45cc800f0e161534295802d01ca1f843de847b04fe29e45a6846b1632293414a41b58d221b0c1d681c510ae1c2c1d688390652236c4ee89d9139a2ad42a081b4866302f45cc41b59142227c0da85730c9e0cdc2f28330859320e4385854d005a03141ee830d0c5a0be4074820315ae2af41ff88d481cb003c5cc852b0e1615340168839018a022c41182c90e1615344f488390a5600b43de847b04fe22fc19a86bd15362af446d8b4d01c90b261d683af0e162cbc3618691075a0714411885b05921dc44ec89cd156a28e419b8aa7138e02ca1d7c3af13ba150411a43af95ae0ca423d88be875b2cbc34887dc85932cbc34886c30591003e5b0800f0a5606cc38484c10c3a2e6458b890b10462a6c5418a7f0281003e00780a086c319a40418a1a801f0d840628b610a562a6c42b8a7914fe2e6458b8823017a04e40ad800f05ea1dc419381010ba20da437d8302871b14447878387055e174c75f8ec7154602d21becec7154602d21b7c0950b490d865cd80a101150cde385873c864738dc286430f93a221545c0430992361bfc0ef42fb909634e471b859a859b2e647878f190875))) (q (ReplayFast.packedGroup 6 0x215c0fb8dbf104e2f3c1448be5161a1bd42888df701463b1c55182270ba63f0c7928f31059903c611f837a81cb003c5cc802d011a020c7a780671fde028403b8e371a4e14c40fc84e917ba14d442b81f71b7e209c5e7828917ca3b4c1a885070b8a208c54d884b1a722e6c58b8fc3071a07d46d587d30cd60c2c1b7873b1436078442740a38a6213a45ee884b1a721c2c05285131c6e0b3c3a380df0392209a046c00f014202342918c050a3a00b403b804117322c5c1ee870b00762e6c28080670342171c062832510ae07dc42b8a9b054a03145cd816d1512078454383c30826065427889dd12420e4c051885715362e6c0b68501151207841e181eb032a061c477408d80822e6458b83dd0e1600ec0508b9b00ee140403381a10b8e0314192802d015200ec15280c5173605b400780a10a022e6442b8083064e279404686e50ee207340c3879513ba24840f540c18ef61de41a34077805a2e640078bb1162e1c2c03b85e30fd6179c4ed8beb09c22a6c4118857150a2a1c0d68ac3156227d4302858f01ca134c0bf89350faa010c07884d501d602641f0845c80ef003c5cc80671fde349c298852d1c1a144c2dc802d1da607e47e184e917ba14d461380771d7e215c28380830b7e07dc2e28f4f1b7e209c5e78297161a1bd471b850d1d8e2a8c11380c080ef003c016807710ae07da03bc00f014204842918c050a3a00ec02083dd018a2e64033802d1736020c03b80730522213418381a103c624640ee83010a7618dc27c888f07920b1405f848b0206041455781fa80ef003c016885715362a2455880c507ba2e6458b832500821c2c2e38327001e215c54d80a1024200b45438139001e00b45cc85111c1a144c693853103f213a45ee8535184e36fc4138bcf052e3b4c71b850d16d601dc03685070dea37dc13085a91d92045c11385d301063d3c4258d3900ce3fbc7e18dab05723c6c799843a82730ed4411870b0fa619ac28a82330aea167461c89c51145048600780a11732019c01685111f86020c2898dbf07ba3fbc0d28f0e81b301cc3cb812081072ec42d689f5028d00b645280a917322ec458b80c501b2178c3f585e713b600b406181d503e6010c2d9893501e203ac04c83e110462b34636402d801e38dc29881f91b7e371c5ee85351732229405480d9027200b46d58049179e3b4c2968ebf0a0e215c411851316c23d3c5ae8fef0a223e8c7e1808307c21ad478782091f223c9413e40838272141c76985310a5a07e46df8dc717ba14d42db800f031238dc75f836d0b8a2e6445280a901b200b46d58049179e0a245f28b0d0dea215c54d8b9b018a144c5b08f4f16ba3fbc2888fa31f863c942e78f0f055e3cc47a38a37095e0b744f08f431e5a3c645518ec70e8e37dc1488f9104fa020c7d98fb50db6111c4ca876282732e6406c804107ba02840c489db114a03143858b6101522c5c5cd803b02720c942e3808d032b215c19381cc811b103c208808c831314c429681f91b7e371c5ee85350b6e03645cc88a501523b4c27a8f0f0312036445280c516c202a45cd80a10272003c5b083dd114a3c945cc85111da601dc28385c5070e173c42b88230a6207e46e38bdd0a6a13d471b8be5008238344ed80c50e16144c7a78b5d1fde2c5c7e18df7064a171c70083410a1a1dbc0568a711e623d1c51b84af05ba27847a18f2d1e32045c2d48bcd009226bc6d541899d7e141c2df85c5005a36ac0248bcf052e003c5cc8b611e9e2d747f788a51f8606541c6402d90ae208c54d85e317622c5c3e9866b04e20c2c0164149870e174a09cc3dd029100b61b7802c81b3003c5ae88a51a4e14c45cc8b9b03f202847e18d3909d2212c5ee81a71b7e2b1c0de85011c6e03641f083dd10ae291c021847d090604e40398217056e243c1ce818882733b4c298852d0a6a16dc75f836d0a0e171441183e10e1637dc3ef8e0117ca06ac16a8dab08821f6206cc0a1037a38dc0d38dbf158e3c3c45280c501522d746938b9b01b2028445281bd173614040d38dbf0e162d740548b99162e010401d81a10b8e06d206ccebf090604e403982171342243c01b80d88273003c56388570ee22d844528f250a263d3c5ae8fef1da63e8c7e18df71f2204e20c4c18915c106f60d38dbf0fd21c2c45280a9001e2e6458b804b10ae279423e880301a21b0c080844b12d225b44df414980e60c1c0a441b5958e2c5c411885713ca1dc44c285d1110e11720d3cd270a6207e42748bdd0a6a209c5e782890a5a16dc0078e3717ca0b64787884b1a72144c5b08f4f16ba3fbc4528ed31732144458b8fa31f863c940da800f16c202844528f251a4e14c40fc84e917ba14d44138bcf051214b42db81a71c6e2f9416c8b9b0a023c3c4258d390e163d3c5ae8fef01522d347698b990a222c5c7e1803b034237dc3a3806d015a0e1c79885d31e8e28dc25782dd13c23d0c7968f19022e133c6d587d30cd6120456c873b10ae1dc40e689cd17ed06d675f82af1536208c42b85070b763cc41c385eb1e8e28dc25782dd13c23d0c7968f1915463b1c0fa8dab0fa619ac1858f9106de1c520d5cb611e9e2d747f788a503f237dc3a3838c834f349c29881f909d22f7429a8827179e0a24787852d0b6e144c0078b611e9e2d747f788a5173214440508fc3052e0b640ca806d034a0f741c641a583f2) (q (ReplayFast.packedGroup 6 0x3cc42eb40f18a5a16e2072c5b50b71037e29685b68017002c2db40dd9fde132206ccfef0419033e7f7837e81770d3c1c28a2a816b026421f40a987c222944d183c680bb01745cc40a588260de2051c7d3096102864bf8422813f156c5cc408d8a460aaa042c07d01bd020e10c818c80fb085425a4077969a1f5454f854e80cf2b1c587406190ae01840fe406593b22d5c3f885cc80c30c9c36e402d85822f72015cc2b164d003e0078a151732003c050802d010a2a6c411802b00c2178c161806700ca14a460280a3150a01dc1f0811480ef2a6c5cd80a1035a2a1c03e86050826027c1e489b715660ab419c86b900f6140a032c0a1173200b401580610bc6019c03280a1173600ac01687450246190c5cc80610bc6127c06486990d3a251455984f1085e080c2a5883b0202054c03b406790ca2c042258663175901960428b99014200b40158061058601743a281230c86208c54d8b9b093e2c5c03383e10d6a019420984f1085e1a4c436406797320284016802b00c20b0c2f181230e8a2e6c02e86e912160d9c17b8637128a080c400854b1566054c41d807680cb056c32b406182461d145cd808d019d00ae5cc800f15362c5c050802b0bc60184294822108962a1c5808663183100ae42b8b990a22349c298852d0a2638342dc80851d7e07e42748bdd0a6a13d42df800f0142018471b8be50b7634e4294884b0e1602942868ec70b820c540328f0f0dee174c1d28f4f07c200ac0338fef10462a6c5cd802d093e3f0c52388a1142620ec7928f31059a31bc0418909028602740d6408390462a6c58b86a110da1c442a880bb0285019600780a100c23014294802d00562e640418b2680c300b41f980c500561c2c5cc808510462a6c3a28b17173602842a0806100ca031401683f3173202140158541001e208c54d890304a61e8c43084ff114221845b0870b1536107454381ad035e27d430587c703dd01962828b1500ca0bdc1f48bd30406172c5804065818a0fcc2a088231536127c3a28b170a0a2c5417b83e9040601cc2e58b0116d22284103883d14260a7417282f080c303141f9854110462a6c3a28a0b078a242c17b886100e62f4c2e381a28057031400780a1010a216c0158b990bc601844118a9b005a1d1403282c310b60f841d0805d0d6a1fac385882315362c5c1b0865703fa0bd44f989f51092117439c81ca80cb01940218bd3138e216c54d86db0bce1fac16185e306261c2c5cd849f014202a4374890b06ce0bdc31b8945040605a405a883b08562cd426382f30ab209ac0d489df16ae1524562811c816b1c440af866480cb00ac0078b990bc6216c05a800f010a2e6401582c30bc6216c3858823173600b424f8745162e02844528b4d0dd2242c1b382f70c6e080c0b4807300ca27cc22581cb03e6160414e813b0ad22c72032c5e70fd6216c385882315362c5c050819f0346271442d870b15362a2c5cd833b17ee019205ac221035901862948221035900ae016885b001e2e640428a9b0056010c36d8061001e021454d8b9910b600ac0218be31e9e208c5e989c70db6349c298852d0a2638342dc8ebf03f213a45ee853509ea16fc062884b1a7200b45fd831300ce3fbc38587450a222e6c0508fc3114a2d5c13283ab04d60d9c17b8f0f1c6e16ec792894500e613b41c385cf1bee1e84700850d1d8e02d463785a904c208ac6df8dab0d821f4c35d4061916a2a12015c00f173200ac5b0808280570214016885b001e2e644118a9b00562a1403083e102290186007885b010a2a6c0158a87018a00b45fd8b990e162e6c58b80a101b214742918061025a049c15d820b024a2e6c24f885b15360cec216816302d207ec3bb8005040218e422585c7064e07f42b986da81b3216c71b80d880c3046c075402b818a00b45fd885b1732019c385808510462a6c5cd80a1114a2d345ab8e3701b20f841ce88a104d603c42098061005604941568a090bd20bcc07284d680c30f7c1ce885b010a2a6c5cc882307c2228401680c5014203c42098b9b093e0aac0308bfb06261c2c0728817091e23ac2f4862918a20e4c50487a101ba05bc2aa842d0eee251417280f481cb2e640168085018a003c050805d10b61ad454d88231142349c298852d0a2638342dc8ebf03f213a45ee853509ea16fc1d585bb1e1e0e1c3a283131c6e019c7f785111f862f5413d8df71d8e1bdc2e980e50d9e238c02587551b7e0982078c00f005a216c54d88b5151503967638f0f1e9e02d206ccd270a6214b42898e0d0b72021475f81f909d22f7429a84f50b7e003c0508d39075616ec062802d1e1e0e1c5cc805d1e9e212c0338fef0e162a6c3a28511162e2e6c7e180d91e4a37dc2e385cf1c02143476380b518de0c9c2d486db04c208ac6df8dab08fa15d41da40a3819a1fac4db409f9736028420989f313ea2acc0f98503068626dc15686b8811b031404f4085801e2e64042802d01422cec12989030e162fcc07c88c915862ac40c14085805a22945b081b280ef2c5c54d88231602199404286930c0a2d2a016cb99005a01dc00785e30442112c54d848680ef00b400780a100ee215c54d8b9900ce039428e8523011a0a440628b9b03c22a1c20984f113420aec078408d801e2e64016808d01063d3c0338fef0a0e3b4c693807706a2171475f8e370a6207e42748bdd0a6a) (ReplayFast.packedGroup 6 0x13ec583424d87aa2e5a123cb9916c202745ca84b30732182c582418f8a4e0934546830481672cd425e80b28197063c0658842839711dc14941c78c66003c5cb82910316071c0e54229818a03ca0e5c00f172e0a440c5840311ed02765b0809c81672cbc51e8816813b02744818b98813b027423289bd1731027605981cb173a022c04e8b98816718243058b9b0ca22cbc5c78be903962e741de820318a61a0417b88390ad62a6c5cc8b2f136626944d4882312fa17540598527171e208c1058b9705221824305844b136626944d480cd07ba0c3412683070eca0d2c1e682d5020623fc3648311089229041fe8229094e14242a882790e61072e0e58b98827f003c5cb8291173a149c09f8a4107fa0ab209fcb9d172e02241b380c91572091c12a813e813b26cc54d860d134a291c04e89b50c12112c16e88a705d50b764d286091366291c04e844b10462a6c35a85710aa220444c288fa85b30bd41aa81fc85ab2c0c4b7882301321e941cb834b0f3e252a169c2b5025a1f7a098c4490c1e04c440542cd8c821d920dcc1b91139064e053851f016e064a0afcf0f17ca3b4c283815e80731b6c01c889685972424482816100f62c0416342c986d2240c37442c78d8e11120cdc4130812066c57842c595ea11245aa8596832702c444b40f781ee073c2ef8192858304a440c869f07510a0633b879d0f0909ae4d382f5172a20e43418a4503da09ac0e689cd13b20a0215fc8e3116222ac45b81ed130a11d20d3c1a7100d003e0078b8e857b3ecc7da81bf14d230fc21089aa8573031c3ef8c2711f230fa0a0c3e11732208c0a040f196ba18ba06fc0f101be144c6fc80c6833b03140ce42ad82ce0bda06ccb3901b1041659c810501b1028e7da8fb314d2028a14ac00f0529028e55480a30af22432105cb61001e082c3858b950f82180c3048b04854b148424a83fa8417003c3f48b9481b303643fd820b05490aae1748f251e590a3e7d98fb5132a0a3a152c0cf05370b2c49f82be849b149c126428f818a3ecc7da844705de1d9414d828f08850a7e5cc81010afd0a5e19d833d08610a565ca80c316d105de5cc8bb1162e03445cc8b95158e208c58b898b15ce164447183270b32304c361827f02ee2cb458f89c706b90a2642b8b95158e116c4f24281903a07f43ae89c7076509ee4ee89d1094504765ca859304f61afa07ccf0f17ca0b6408e8191015a1d2451b84af179a16a47c880f884ff2e642e8898508b909f65cc882315521b6c185804305ea2c7213dcb950ff21dec369418983122e6a13ccb95158e1b8c617840081f33c3c5f280ad022e03e20e6c8d1039909de641823e80fb34e41318dbd172a209c03e887714d5088637b8749146e2ce42fb80dd0596033c104817f037e08843fd418593d20612110c9eb179a0882115cdbd172a1b84693822b104d09ae5ca87e706e509962888c6684c3226c50d42218b5208820a8c15103f50946167835b047d002e128800a84b30ad400542538a86002a128c12d0a8509261068542847f1b5c29b85ab0b3d048651b8bf1024106d651b84af036908ee28381ee84233b4c5e4821083133e840c44233853e1222115c3b91729045e769811683133e441f28188844f2b1c56740a185ea1bc4050422189960e6c79642118a0e1c3a090c4af02410586225816084173edc105416193ce05820c4c5f3031104862fb812082bf081c63d8749146e12bc5e48bc71e5a27ac5f885f701ba057c165420f967208220dacbf10bee037415f815f819e057c0bf40859bf2021207ccf2d01f228dc59c819f01ba0b2c067817f036a1fea096c531025a0632106c2630ac21d020bfcfbd02fd082e7de84b681b33eec06c42099f7605fa103cec90b8103767e180dc81eb1bd407a41f1870e03d20f7c6f50b9d07ae37a85d283c32f3c14441b995d22e3a0d9c8570491061e0dc8186810b06e4042401d837206ca00cc0190039023624e808c837300b40dc41d785b204720cbc1970239073e4818b1482473e8c7cb8fa71f7a185409141cd919e0f3a0b0c16103bd072e48389f116062d744c6414396ae050a0e4c761173900b6016818c828727640a141c584b21d720dec85711ce2ac43b841b5808e27aa0d9c6a503f1058633e8390810f29dc043819882a305840a8407d80fa38520c3c7470a7e2d8c6d58186835f177c3c789b0835b27d454341ab90ae13720c2ca51080d05460a881848353154419a413982b2083a010c3171111007600e80210271069e4cf82ce834b141c63d41959bf206347008b971b7a2e546d58049032905f642b81f6828f05f40d2411b93d6051c7ca81231f4e046c28386ac834b2e543f489e90a160d8a0d1c7db0e9d045e08b8f1883432e545638210833337e40df890d179a1ecc2d441479f760f940a34085832a06643a388770109067e08285f707ca3e8a0ccc277032b383470a82cf092619520c6c5310331025e4ed809683132ce4090cfc30241061e04282ce830723f44fd895682ff3f0c25f40d381a62f1a091c4b70245058e3a282f682bf3e443fd415b90ae1f5a091c0d90245051e7d18fbd1f4e18ea0a1c7ed0c2504ee5ce8b1b03b1014e0628052827318cc5a881fa825b07e461f4123819e0b2a016c1f90059048606e8fbb059612fc067411d9da6141c2e2411b8bfa3ee2082c99b0be903e67998f4881eb)))) (q (q (ReplayFast.packedGroup 6 0x3c945cc85110a0e3b4c71b800f1b7a089c69c826304a63afc1b685c5032215845ca804b0ed603bc5c78b9b1f46102428080d50352008c6fb82af1a4e1d244138a37047e17b44038bc705aa2fc42fb812305c216bc08084ac8277135404f4101899e204c6d5405b82ee2e640078b950262215c40182f5158e2e3c10580c502760bc458b8517020203444f2805b0b2203a405e8b0482ef003c5ca885710061c2c3f48176812b1c2c0078b9510ae200c5cc8095035e12ec2538af712d225b44df82ec827704ec5cd81311732003c5ca885710060bd45638b8f0416035434a827907961cdc30e85d1060504ee0078b9510ae200c09d859103dd04ee5cc800f172a2e3c0628857100604ec0ec85d105ea0e541fc830283df2e640078b95053e0dd417641d985e20a7a09dc00f172a2e6442b88030afd04c65cc8a1902622e645fc8af7064e003c5ca8ac710ae200c57380d104b504c65cc8bf90ada003c5ca8b4903b204ec0988ac710ae01dc133871b06ba2b9c103809f12ba258446f40f583de03d428887128627091c7a743119b56166a187c00f172a2b1c3a6430b8bce276c61a42fd95020bfa179cc4b17290b8e5b084b3173106ce4c18b1f068d00a65cc8903053a2e5c0fd80290eea11244c3880a83632d8430387c481672e3c5f4800f03162e5c05982f305ee2f9c0d88b74816702cc5cc80bd12ed02ce2938b8f048e1c240078b9917d20b8c5cb850513ba20e4059896515ae194419a8681157a06cc41b41cb971e0f7c0e540c9971e032455c42d98a4e2e3c0078b970c5a0b62171c24705c607fc0078b9717ce0bcc17b81b10cd90b8e5c7852712ee071c5cc42d988aa2cec1798006838f2af454d845510b202f428283cb1282187404d868a836327a40d84177801e05da01cc039171d005e00b81c685a72da45c74227844e2e5203bc9c700ed037617e80dc858326f42b140f781ee2e6213ec27d171d04ae09582c085930b645cc4187830e00720c1c183171d0a4e6df82d281670b8c14980b282830f740a042a9859228620e7c1cf07022e7200ec01d0109001e0038b8e8397146c0e540cb863e032a152c2a9054901be0378b8e8613085c14984fa860b1a645c7430186d20f0215fc8c911960f3a14dc8b5057d09ae5ca87e904d5083e5c780c48413302416a40cf95e617cc63d80dd0e920a6c51b820f019d034e7d18b9b1e1e2e647c88b390bee037414d80cf041205fc7d98fb5100a1fec22380d305a902165cb8dbd172a251c04242ff8be6037410482fd819e0a6a039c00f00e62e5a17dc9cf02410bce10c82f685e30da41e042eb9f220b5406c42e99b7e2e5400784e285cb36fc5ca800f1bf20ad2067c293019d001e149800685bf0a4c16f413f852604fa12ac29304a9036614980d882bf0a4c0af42e396522e72078c0f117390886149822083130a4c0c440f9852603e2090c293024106d614981b482470a4c09140dd8526037208dc29302350ade149872a82670a4c09942ab8526243a147c293175d00260048b9c84f70a4c1db42678f6a2e7212fc293143d09761498768848b0e0c5ce423385262902108c2931341081e3388b9c83eb0dc45ce41d385260bf20d4c293056d066e14984da82f70a4c2cb416b8526135a0a2cb29173904c65908b9c820b27c45ce40d78526136206ac29305fd02e60078b97011a223c0f14007973a001c5ca808b173611e40c58abd001e2e5c14880410a4e091c006827b10720d64031864b07fa099c22a82f702d619b2003cb9d0a4e035405c844904f6035c5cd8145048e022c0068b9908aa0da41b28857158e200c3088007104a04c45ce8527028a091c1ee80d50172112413d80d717360c3422a8369173203141e283f7158e215c54683d110961444787808b1b7a3d3c02084791b563e8c7928e370b2613cc69c845f04c609243188b971bee2bdc3ef81971066349c5f281910ed6133c0fa82070422045c7c8874905560b541478a05020904c6407825f11160e5c17a81390261051606b8b9b173a149c06a827b01721124123808b001a2e64062845506d20d945468857158e2a844018611028a1644279845f0406204c56881fd05ea2d641af81ec828b2e645cd844911aa203c12f882b11020e5c3d2880d05ea04c65cd8449101e05c42bd8881028a286a06bcb9d0a4e035413d80b908920e54031858b01ae0314293827b072a162c0318bb5048e0c4422a845f17320da4101839f16b2097206bc0c50a4e091c23c80410622115422f8369151a18c414f8b9681ab03545ce8415082e130c228824681ab2e742048b9b1596105420b869d0a4e09ec0cd839500c603545f3831081ab2e74228844d048a05ec09840b9973a149c26d84d904f62b1c5ce8b9906d22cd442b8803017214043f4873101aa1c7c2f285ee81ab19dc5ce87e901aa16441e7808a81ab2e6422581a88173215c5cc8b35173620e43828bb50e5208cc4bd8881110e239c1d880d50172035c53f89250f820fa40e9854484f7031413d42df973a140410b848309ae0d945cc890b1046136c22481ff0b222e1449e890f0216238c44284270f4a11d216ec08d08c22e9a16acf250a222ef20c1c3dd03050ab6044877685272e643908b2916062d744f886aa84f327744e8850482cf003c0b38b968417082c5c7401386360bda006cb8f001a004c064845e84ab) (q (ReplayFast.packedGroup 6 0x17cc175401b80c22e6400d8b9507b6102449985010fd2208c2938b8f008e018454d824700cd011e0048b97042e06a42178367041e10341488a8d0c2e0aac421803700c62c7400fc9850511006e0308dbd003e2e640c685431536006c5f082471c6e38347c880690c323e8c5f280671c6e3afc0308dbd04a60db42dd8f0f17322e541238f4f008e141c7698009055e2c346fc81eb0dce281479285f30e9228dc7698ebf0a0e001406c82d5178e215c40181a680d32e54565814680cf2e543f48b991046149c5c7831710ae031424d83f306020b0414d88a080c32a6c0078b9701662e6c204849100d2018418e831f0a4e1a3c1868b8f1732208c04580bd05b6030c05285e90c2e022434e881710b6091c00280d3085a05bc576806702e60a4441180e503fa0bd4071845d139203b41e380fe80cf02cc5cd8409092201a40078b9700c21a3c29380bd102e0c7418f830d171e2e64411808b05b6030c05285e901a610b40b78aed0c2e022434e885b0036263c148806701a20a12072c82301a1034e0078b9701662e6c204849100d2018418e85270d1e2e3c5cc8823011602f416d80c30c2e022434e885b08722e3c5cb82910a4e2e6c14784eb081206a427e882300ae04aa068c8e9071627240dc40c39736124400f801b0d0a05a40a9842d1536098205ec0b317361024248806900c20c7c17b8072811720ec0598b9b001e2e5c2938409092201a4030868f04f60c3418f831d10b62e3c5cc82471046072c148818b00e62a6c30b869d05ee029410081a9102e17a427e8429005e0fe4230840b17a602fc05e845915ca1f640e04069866601a42784061803e006c5f08e0d00c23b4c0078b9701662e6c79284091f463c3c5c78b991bf2091c7a780470a0e00142938e3703960a4441181f9011601cc29988571f223afc2398bb10146141413c81a901862cd427c84fd0e5a06dc09e8bc31a4e0394298836d018e1714613819117ca281415785f30e9228dc06c82d5178e201c16786e7187e00b4062865b181e0b741518dbf1a72272407382b30fde0b2c16489e70501030e29380b3173614cc239807303162e3c0078b970522072c2048b99048e14140d484f9018a196c1f78c0f05ba0a8c4e481c3056608bc111828e814702cc5cd8073171e0bdc5f4406181662e6c5c782470e8a01cc17b849a802b2e64471801513621e842ef867700c1027e14e8b9e812b086410d8c46812302445b0860b0c12112c54d848681232d842598b9880fb24d40f1404d881e18dc4a2804c80ef14440a4406d94e601da033cb9704822fb4125400b971e002c5cb809505222e3c0928b9701222e6403380ed10ae1a240218a4680cf03145c7400b9e1e019c0688d39001e098c6de85431c6e01f40078b9501863e4471b800b01a2019c1058b8f00122cec75f836d07e6031469c82631b7a150c7a78125026a011c1c48d27104e01b45cc8b1715362e3c092809105221dd41bd8987013e2c02036cdf70fbe061c5f2806d012628145cc88231f223afc50a8fa31e4a011c10286f70e9228dc59c82ff100a0c9c0be833f046a24fc160407d9c1a13d45f2820b1e9e3e447928047171e002459d8ebf1c6e002c1b685bb032228146938a151f46003c6de8b9516c634e409a820500fa0b3c37b8749146e2ce406982ff099606fc051831081a32e6450c834901e1019e068800f040a2e542f387eb10ae089c2d08ac7064e19f40338831105607cc03a802481a32e3c0628b8f024a2e3c5cb809117320a4454d885706f503267878f25059e06944038749146e034a052c2f70192077204acb8f00820a441ee819c81271bdc0a440779f4606d2032c9d1024e00fc032890316c22eda032c0cd11f9016e0398745048e0bdc24d405781da1232013cb8f004701cc0b68009172e085c280817b09d6074c062808d05ee2fa402b8a03142a0e9c013825505761b12004c0090046149c00782451729008e0078009127e05f45ca4009801e2e540118ac70012016c5cd848310ae200c5cc807702fa11f458b8823176227d45ab8065001e2e540be8b5715362e644118b1700ee2b1c3348a1b02e2297c0ab8591014a04ec3a6406581a20c3c2c88ae713ca0cac2e88af704fe0bc444280950d2e140460387b90352042202dc0231429002e0078dbd001500260078b950046215c56381f5152a003c5ca856d16921c6c5cc8bf900ee2b1c50c800903920d7457384d5013e096a011c00f172a016c33b813101262e6c2048023001e2e5402d804b158e2e3c4258b9900ca04c4105802306ca2a340078b9500b6012c5638b8f018a2e6400383dd09461c8c10b8643019613cc08181550af610140ac859c80cb01946fb8211081a112417b88231536032c09c8c9280cb003c5ca8ebf1e1e3c945cc85111b7a089c69c826304a638dc3b58249158e01940f08be503ae06447d180ef0626141c769823f015a1d2451b85ed100e2f1c16a8bf10bee048c17085af095a16a40078b95044e34e43b58dbd102636ac69384f6814b003c5ca87e30dd60a62049c00f00b62e540498857100615fc5cc4065801e36f45c7822b026d008e0078b9500b6012c049813110ae200c5cc8077158e082c1898b8f1096115401188390cf2019422b8ad5014a057416881011072273413c831f063a04cc32383bb0add04065da870503be239c09d40239e1e) (ReplayFast.packedGroup 6 0x9ac00b8009172e02cc5ca8857100600c40258459002e02cc5ca800100122e5c10b885710062e3c12380c5001a2aac4f4803105e200e401a80cb049a018c2248395028203a2025c017000200245cb82171732208c0598b9510ae200c0068b8f13d22a6c01c8035006e0934143862080730bc45cc8823171e2e5c14880c50002085c006852705ee00e454682f717ce08740a54039881a020c0a7875f02de09cc17a872703f60b14498403181662e541378b8f1732091c00082171072149c16d81a901aa071c0298b35071e0e7a00bcb99000200342938b8f062e27a40278b97042e00e424c803108de2aac41181670e8a0bdc09f82db15ba2bbc00b8a5304e6054201cc04b172a0c5c2938abf0002013c5cb82171732208c54d8039171e031201cc03900aa149c5cc8823153600e41618b950fde27a418b8b8f07e6126c01581cf0582015c2c6862b0c4e0e7c196867f130a26045c6857680af2e6441182d1172a1fbc5c78a2d065e0bd40ff85170abe0bdc224809908cd00e61618b95171e161c1f98b3b0072247a02acb991212208c4f480010a4e014c224893303361d7c59a83a30ffa06044ee82c107b1014e5cc890913d21e6c5ac8282809f012c5cc8527171e082c2f18b1705a22a6c38686050bc20174062404b971e0c5c02782e300560f7c24d8b3b0a4e03141f68b9900960c5c29386af08e5012e0258b97001e017458b818512aa0182027c3f3171e031418b8527048e1a9c1f6802b07be013c0078527171e091c18b83f3167603145cc81cf053e01740c2808f00c1013e5cb804f08de11cc025c52700020c2415283f3171e031402b8053001a012a027cb8f0002014c00683e70a4e0c2402b83f3018a12542428317093600ac1f683df174e0954447812f051a0a8402c82b303f60bdc02a804f0ab1015e1f98b8f018a0c5c0008217043a2e5c105849b01c200aa025cba704aa04bc02c81fb029a0bda00cc16f0325000600c8b95011a00645ca8b8f00b62e6400c8b950a223c3c0078b971e4a38dc17480571d7e0db46fc8e0d05262f942dd8191048e3d3c7c88a0500ce022c00086f70e9228dc0598fa31672067c6d58527001a36fc0fc850708122fb47698807178e0b5409182e10b5e012c256408d81662e6a045c52700322e540078b9700ce1a3c6df80571732091c7a787230a223c3c0598fa31c6e37e41498be51e4a0ba475f836d0b7606447c88a050a66062c283849108122e3c018815b036e3b4c1578d270e9204b451b8b39033e029c41380a30352293c0f4404b809237e45cb84c5179a276c2f385a900961082033c0671da638dc00c82e900ae3afc1b685070b8a2e540078b9701662e6c7928b991e1e37e41498be5055e07c42888749048e3d3c51b84af0a4e09ec24884091f4636fc5c781f9039601cc7c88b39033e022c5cc8019172a02cc5cd8bb1153601cc5c7800f172e0a440e5818b0a4e09ec248840910ae091c00687eb0bce03140468be904260bbc17b881702d6035c23080bf081605bc5d5826906ee1c7433a8701152608e41bd408b9a7203140468be9041a0bdc0b584610816107c7d980d905aa2f1c403823f1a4e209a033c019172a091c0598b9b00e6004a02bc019172a091c16c404b95a22df417888448033006402b8b9900ce2cd45978c2300962e5c5cd84090a4e06a410782f1062e1fa45c78247158e01a40b78275068a128c1e283e105361d5a034c7e9039a0afc14c83cf116e230c055897103da01a41f98971165e2e3c0628b9b028a0c5c2938b99031e15043ab4069963e2cb45cc897f05ea090c5a681f6809701a45c7820b0a4e006418b8505041e0f14178804a80d300641f9406780320fcc00c852700ce2e5c1058317171e1414178820f00960f12033c0671736149c00c8317048e004c55f814f171e00ac1f08b3b09362a341f980c5052231043418b9900ae1fa44118a9b01ee2b040c98237105e07f40d1828b0c7e05e404d86b080cf149c00c83f3062e2e3c02b8247031e141403480668097012c14a40698812149c55580211519015e00c809d002601cc1ed4019811601a45cd8b8f00e6006417b8be88033022c0348b9b0812149c54d88571732208c0398b8f00122e5c14881cb048e03140d484fd09f22fa423080bf00ae2e3c5f48073031612440068527012e0bbc07d80fd0031025e09480a507ea0c74299405780ae022430b853307ea0a8c1598225046208ca045cb8f018a00245cb852701160c340038219048e0a4417c84a30196040c3b2408b86263e445cc85111e1e3c9476985071c6e00246fc8dbd04b23afc1b685c5032201a47d18b970fd238340068527171e281404588131a4e14c40c682b917ca0abc3a48a37167217dc5ad8ac710ae2ec405388271686025c16582c703e61c7c2d1408b8a223c9476985071c6e00246fc8dbd04b23afc1b685c503223e445028b970fd238346d5894905722f941578749146e2ce42fb8ac710ae1b8c02481950115029e59c8df91c1a1b9c2888b971e4a0944045c807178e0b5479680d90332046a034cb99016601a2009cb8f0026126a01cc0b7007101860fe8b8f0a4e0fcc18b80c50582208c54d80a705e500e6058803880370214403400d848e2e3c00d8b3b0036001c0048b970a4e2e3c123800d061a031422a84a3012a0d94148868d1086040c3b240479f46))) (q (q (ReplayFast.packedGroup 6 0x2e64792851103221d240da82d5022e021c7c8800c800b000405d800102fa00045638a9d003e000c000801503422e6440983e31b7a2e3c0048b97052228547d1853f158e004c6fc8d390ac2031c30c8e0d01be031442580911e9e38dc53e8f251a4e209c04280f90f66296c4cf8bc3000a20ac093803d030607144e480ea803f215c545401580022b1c54e8029000228545cd8073171e031404889f313ea007c0ef82011892000450a8b9b00122e5c209800313ea27cc5c780c500e6007c0ef85e517320bb44f38a7d002637e471b8d390ac2031c0cb8f0f0a223c940c8829116ae2d347d187e90c322f9470686e71da602447a78ebf02b60abc2838749002a2cd40d482f7140600dc1ce80eb024e2f0c01382fa802b2e6400a87a9068e159413e402990ae2a2a013c2cf0411007e0018009172e104c5ab8b4d0fd22b1c0ff8ae705ee06a459a801f002a1efc52b401f800202445c78307188d004e5c780270002007c54e8009172e2e645c787eb025a36fc56385930522004c5d889db0bce215c23f89f503e624d41bd80990e0209c416589e7087d009e69c884b1a4e00b2010c9db00d5007e6d58214802703145c7400380022854009801f172a00246fc8e370042009c693800117322a6c42b8009172e2e6c7c880911e9e14447878f2500260b946fc8e371762007c0cb8191140a000c4998fa30fbe2f946df8b95042e002c5c78049104e36ac0b3870113ce00a45cc842f05da24fc56d402980522e645d8898516b2030422587ac805329dc17f8b39146e1d2415783dd00de00a449f81ad137100a60b3800101222e3c32d4027847e07e2011c001142900860048b9b1f2200040488f4f173214447878f2500260b946fc8e37003e065c0c88a051f461f7c5f2800b001a2f8421e80ad0e9228dc59c801b0ff60b547878b8f00122e5c001821109d6085c12f8013172a3b4c2838bc7100e3afc1ee803f0171007e6df812c803717dc0bf80dc8027004c0048df9005234e42b080c700022b1c5c7884b018a2e5c10b8a1517362e640018021127e10bc7c8821108923e8c00587911a4e008c016800d0035004e0148001002616443f48009172e085c50a8b9b1732000c010893f085e08442248b8f0a2e009c00f40298002004c437859100f201ec5c780c50fd2000c50a8b9b00122e5c10b8021127e074c1b38ac713b6179c30281d5126a010c47e83dd15360b7a009c7e900122e5c10b8001142a2e6c5cc8003004224fc2178b57169a08442248ac7171e00a41ee83e110ae145c3ab86b513061d341ae82f500261bac33b82a680530004563802900122e5c0008003142a2e6c03889e7171e03143f482171732008449f842f0b26179c0188001158e01fc3a6403183be07cc04f80b5061500a63a68013801237e469c8561018e2e3c4258b97042e000450a8b9b1732000c010893f085e3e4410884491f46002c693802d004600340098fb514ee28444c285c90ab9008e69c8021127e000450a8b9b0006002471b8b8f00460212010c00102f9006e1488fb517c229dc50880f3130a2bd200ccf0f000202447a78b99095a06ac0364017972a36fc0fc8276800f13bc56d8a8513e621bc4dc40038012000c5cd8f91000202447a78b991da61044003806f0a0e38dc75f84130f222b1c174836d0b8a3c3c6fc82e5002e1f7c5f282af00ee28147d1800b1e4a14443a48a3716720bfc5f08050802f36fc0964007882600043c88ac71b7e04b4004800317363e4400080911e9e2e6476980070a0e38dc75f84130f222b1c174836d0b8a3c3c6fc82e50fbe2f941578077140a2e547d1800b1e4a14443a48a3716720bfc5f0830508262e5c10b8b99171e0a4402683670112020412b8a32800f104c000847d000d004e000847c800f2e54000800317362e3c0488007127e10441ee865a801b00045cc85111e4a3c3c0048df901223d3c71b81970fbe06445f28a05015a0bf2003c41300022a6c2434003942a00060018469000e00245cb800101662e540018857100600c45464001800e00040048b97042e000c2938b9b01aa2a32003c003048e2e3c546849a800700042938b8f002e2e6c20485010006003c0b68b9703520d9c1b2842717d1000e5cc8017173600040098b950812149c10b842f0006006c3f78593158e116c08e4003800e2e3c0628017173600040098a9b1732208c5ca801b0fde1024293850103520d9c10b800d00060f9c20682b70c2e032c563810d0222044c13682c10031001e2938017173600040098217000e10245ca8b8f07ba006c3f780210a0206a45cc800d167600cc03281b105ee1c0c014401b802e2e6c0008013081a00040098217002e2e6c15b80351c6e00846fc8dbd056a34e413187df17ca3e445cc85111e1e3c9400d80130002005c5cd84090a4e14040d48367171e0d940dd401b800e065c15781910e920b5c0008217000e3afc2838ed3171e212c69c8b99172a3c3c71b8857048e200c7a789cf146e011c693801b178d008600b8b9b0812149c0008501002606a41b2836704ba085c5c78009047a24bc0dd40138002005c5cd84091732149c5c78b970012082c18b8021155624cc411801304060874400842f0d260b4c0154013972e00241058012802f02cc5ca801708120f6a00bcb99002e00040048b97042e001c0598b951596215c401803105e2) (ReplayFast.packedGroup 6 0x24fc0038b9510ae00144118a9b00062e3c03f82030e9a22d408a889d008600045cc89c9001e2e5c0018091171e19bc00840059c6e3afc00382e906da0b945ca800f1bf236fc000812d0fbe2f942dd8b990a223c9450a8fa31736000c0488f4f001636ac0fc8049047e16c4006893f1f2200242fd80f51e1e07945028e0d000a1ecc11040098002001c5ca800b1f2238dc172800f1bf236fc09687df17ca3afc0fc8dab009208fc2d886d705d20db42dd8b990a223c940488f4f04762814004400d800e2e54007800103fe28545cd807305ee2e3c5cb829110ca2e644118a9b0006024454488b5022a03141f989c903720ab41e4400b80022e644328b8f01ce001c5ca8a151736002c039893f000207fc0018091171e0bdc45683f2801700045cc8a9b10ca15d436d8003116a2a22004cf0f00022e642888f25142a3afc00180911e9e38dc7c880c90f660012003c001142a2e6c00387e909fa302c59a800301222e645c78ac702fa11f4062893f13ea0fcc00482f105da0aa40e780a9049e16441ef8757115622c447180db005e17a42ef8119023e11d40ed82bb052d00260018007166a000450a8b9b17320fcc23e89f502fa2d3449f8b8f018a050c5638bb110ae1fa4605882315360244005801502ca0b041b387770012042c14b800d00262b1c5cc80a100e61662009c3470bbe1794193896b03be22742b98731118a004a00acac710ae1d5c35a88ab116222dc472873103da19dc4c181e6802717944af81df0ace15cc0fe400d8fd2116c0394009958e232c2c888d105621d32003c001171e03143f4847d13ea05f449f8a1517362b1c2418b991762000c0048001171e03143f4817d127e28545cd8ac70906000c5cc85e51212001c5c78003001e2e5c0d4807302c5001e14d806907e61d5c0b78007058100260ef81ff0b220fcc004800f172e06a417b807280130f3c0b78007039e0b0414d8756800f0cf419d842a800b000450a8fa3000602447a7800b14ee033a001c013001237e471b80051b56000c70686e7171e006469c884b000e167c693852e800f000450a8fa3002600246fc80051b5625240638b990a22001c49f80191e4a34e400b8dbd190600547c8800c802f000400b8a151f460f6c003893f171e024400d83dd018a00246fc80051b5625240638b970522004c005803b00e63e44623800d011208a45f04017802600246fc8e37000a36ac4a480c7032e3c3c0008b990a22001c49f8b8f0032024400d83dd1e4a064402080c51a72000c30c8be5172e0a447a78b95002e00ec0568f91012a1d245028a37031201cc17b8c4718fe139200dc001142a3e8c5c78019109634e4003893f173214440028dab1292002471b8d270ea200747928015003d006600080190c0a1804225847d00350066010801910ae276c0038b4d0006050c0048df91c1a004c3738e370c3601140de801f059e03bc3d9850f0c8a0d02010c5e70fd6009400dc001003228547d180051b5625246df8f910035007e0008a151f463c3c00980091bf238dc0028dab1292031c0cb8b990a22000c30c8be5055e05242838ebf000e24fc76980911e9e201c5e3826505aa048200cc007127e00045cc8bb1171e00245cb829101220f740208019019a07cc3378765040624641e2810680332e3c3f58007127e00245cb8291018a00640008b99171e02443fb8b9b018a00245cb803b00e6025417b8c47021e139200ccb95158e164c0e88021059a01d2003c01900022e645d888571536001c0d681f2803300146d580091bf2000c70680130dce38dc5c78d39109600642cf8d270a5d00660008b990a2238dc0098003001237e40028dab1292031c30c8be5032e3c3c76980ad029200640008a148033007c0fc80231d7e141c4038bc704ca0064262817d1b7d008e7d18f91171e0f74062884b1a7200246fc80051b5625240638b970522004c000800b1c6e349c3a88911003a2f84006401f80022e5442b81f6800f00040fb80030bce276c3f58b991762144471b8013001237e40028dab1292031c30c8be5032e2e3c5cb82911c1a1b9c7878ed30f821c7438f89e70cea163c02180c500be24d405788fd0eca22541f08ebf055e167c3ab85070126201c4718bc7133e09942d48018800b00245cb800117322e3c00287eb003e24fc2778adb000e27cc4dc81f3189e01e42c780e70cea010c4ed85e700f9007e00280011732050c5d889db0bce007c5638593000e008c0e888570e020b2c0de89d313ce06cc4728175173d007e002800117321fdc5cd8009172e02445c78b951b7e01cc00f83dd008219bc48c865a803f14c400f8f910035008e302860102c1006e00980091bf238dc06381971e1e3c940008b990a220644001861917ca0abc3a480911e9e28dc25785071d7e38345cb8ed316720bfc00d8fb31f6a1fec4ca82d5057a302200fc0231f4500567878013001237e471b80c7032e000c30c8be5015a0524706800101223d3c005801e800b00147c88014800b00146df8b8f109634e46938946802b000c0118fa3002600246fc8e371a72158406381971e1e00045cc85111e4a064400a86191c1a1b9c5cb80911e9e002c128800d003f021c0af4015927e38dc0098003001237e469c8561018e18645f28f0f172e38343738b8f000a36fc0008d27104e0944056821f1f46065c0488f4f0016)) (q (ReplayFast.packedGroup 2 0x2d22004c0010699001e0008a18800b00040824003947e00065c780010122000c59d800117322ec40028a9b10ae00240d681df0402000c50a8b9b000e2e5424f8091171e01cc3a2877703ba0b9c116802a8013000449f8b99176200140038b95142a2e6c0018091171e00240ef820100e60042004c0011732) (ReplayFast.packedGroup 0 0x80051732000c00380088007000c5cc40018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8200080a000088004001000000000000010085000000400200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8200080a000088004001000000000000010085000000400200080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8200080a000088004001000000000000010085000000400200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 58, 84, 86, 91, 100, 156, 170, 183, 187, 205, 207, 215, 229, 235] 0x8200080a000088004001000000000000010085000000400200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j4.mp hpred)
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
    exact (j12.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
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
