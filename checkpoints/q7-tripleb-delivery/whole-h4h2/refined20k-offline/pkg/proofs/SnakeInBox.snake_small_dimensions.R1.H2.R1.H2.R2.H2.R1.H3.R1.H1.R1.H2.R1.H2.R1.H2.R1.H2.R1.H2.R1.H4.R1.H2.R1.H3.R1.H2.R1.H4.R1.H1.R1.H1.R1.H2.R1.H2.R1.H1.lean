import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1656c3584)) (leaf 0x1c22844f899)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xfa1b43284d) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfa1742d855) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x15623445883) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1b23544c859)) (.fork (leaf 0xee1cc33837) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b232462889)) (.fork (leaf 0x1ca1d434865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17aeee2a4)) (leaf 0x1722a452889)) (.fork (leaf 0xb615c29843) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61dc39833) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1a22c448889) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee2dc53897)) (.fork (leaf 0xf21642b849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da39471865)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1a233c6384f)) (.fork (leaf 0xd219c32849) (leaf 0x12b826))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x4e01c)) (.fork (leaf 0x17a2744a81d) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 51 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 57 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x16f6d729e)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0x1a214426849) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba35469895)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc217c2781f) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2744680d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021e42c839) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da374688cd)) (.fork (leaf 0xde1a433847) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17627c4d893) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1887092ac)) (leaf 0x17a2b45582d)) (.fork (leaf 0x1aa1742a845) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ae34c4b857)) (.fork (leaf 0xea1cc32835) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1a432863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2744a815) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1822e45b899)) (.fork (leaf 0xf61742d853) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de3b4758e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12620c09803)) (.fork (leaf 0x13e25c4781f) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 61 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1696cb594)) (leaf 0x1822844e821)) (.fork (leaf 0x1a214427849) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e635469853)) (.fork (leaf 0xe21bc3382f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xba1542681d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2444688b) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xee17c2b847) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x19e3346584b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b22844c889) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x181efc2a8)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1aa1742a853) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19631c61883)) (.fork (leaf 0xe619431843) (leaf 0x12581a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e638c69873)) (.fork (leaf 0x1aa2744a893) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf21642a849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1021f43683d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1de37c678c7)) (.fork (leaf 0x1d21e434867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x79072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 52 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 59 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x151872)) (leaf 0x16e2a4538a3)) (.fork (leaf 0xb615c2a853) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021c437831) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x114a27)) (.fork (leaf 0x19e27c4780f) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xc21642b855) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2b5)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c23646b899)) (.fork (leaf 0xea1942a835) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x19e324638c3)) (.fork (leaf 0x1ca19431845) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1822e45a899)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63bc758ab)) (.fork (leaf 0x13224444809) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1a233c64851)) (.fork (leaf 0xe21b435865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xba1340e80d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(start h 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1686c929a)) (leaf 0x1822844f821)) (.fork (leaf 0xa213c26811) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b42682d) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ba1742d84d) (leaf 0x120810))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19626c45883) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae15c29847) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1b432845) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1422644a889) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17e6f52a6)) (leaf 0x1762b4558a3)) (.fork (leaf 0xe615c29843) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023045f8b9)) (.fork (leaf 0xce19431823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1a626c49883) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b21642b819) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ea39462865)) (.fork (leaf 0x1021f43d86d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21a433829) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x6604c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 52 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 58 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1508f0)) (leaf 0x16a2b4548a5)) (.fork (leaf 0x1a21c42884d) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1aa34c4a855)) (.fork (leaf 0x10c16f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1822f45689d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da394668ad)) (.fork (leaf 0x19e2444788b) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ea2d44a835)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1141df)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1da3346288d)) (.fork (leaf 0xde19c31827) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x11719b) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x18bf102ae)) (leaf 0x1da2b45288d)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d432835) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ca354668c5)) (.fork (leaf 0xea19431845) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f22e45b899)) (.fork (leaf 0xf616c2984b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63b4758ab)) (.fork (leaf 0x18622c41803) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 62 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x16c6d129c)) (leaf 0x15629c51883)) (.fork (leaf 0x1a21c42884f) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2d857) (leaf 0x121892))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15a2744888d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e62ec59893)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e43b839) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x13e2744d88b) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1857032aa)) (leaf 0x17a2c4568ab)) (.fork (leaf 0xea1642a815) (leaf 0x20238440861))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21d439835) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619c31823) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2744c895) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1722dc5a899)) (.fork (leaf 0x105159) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1021fc3d85f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2844f88f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 53 6 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 60 7 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1776e75cc)) (leaf 0x15229c52889)) (.fork (leaf 0xb615429843) (leaf 0xba15426845))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea35462895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1021842f851) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x14224447889) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1b21642b855) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x5)) (.fork (leaf 0x1422744681d) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2bd)) (leaf 0x1622b448831)) (.fork (leaf 0xee17c2c857) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1c23646a859)) (.fork (leaf 0xf21dc33857) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x10d1c7)) (.fork (leaf 0xda1a432825) (leaf 0x12781e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x10e1b9)) (.fork (leaf 0xc21742d855) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d638c658ab)) (.fork (leaf 0x19226444809) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1a233464851)) (.fork (leaf 0xfa1b43582d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844f89d) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 56 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(start h 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h 27 1 0 (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x165ec4586)) (leaf 0x1c22844f891)) (.fork (leaf 0xc21442784d) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1942682d) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfa1742d84d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13623c45883) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1762d459893)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x10e1d9)) (.fork (leaf 0xfe1dc33857) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d234464889)) (.fork (leaf 0xea1b432845) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722644b889) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1538f6)) (leaf 0x1d22c454889)) (.fork (leaf 0xb615c29813) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61cc31833) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe619c32863) (leaf 0x124898))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63dc798e3)) (.fork (leaf 0x12e25449883) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xf21642b819) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x102a03) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21a433865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x5702e)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 51 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1706d929e)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x1a21842884d) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1aa34c62855)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1822f45a8ad)) (.fork (leaf 0xfe17c2d857) (leaf 0x122814))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x11218d) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1722d44a835)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1da3446688d)) (.fork (leaf 0xee1bc33863) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15787e)) (leaf 0x1da2f4588ad)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc2a835) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ca334648c5)) (.fork (leaf 0xda19431845) (leaf 0x12689c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e2644b893) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe16c2984b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de3b47586b)) (.fork (leaf 0x12622c41803) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x18620c21803)) (.fork (leaf 0x17e27c4781f) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 54 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14e8ec)) (leaf 0x14e29451883)) (.fork (leaf 0x1a21842884f) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfa1742a81d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2744688b) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e62dc59893)) (.fork (leaf 0x1ae17c2b847) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021e43b869) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d63346588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023e4748d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1558fa)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1aa1742c855) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac33863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a25449815) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b21e42c855) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1d239464869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d21a433829) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4d88f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x176ee65ca)) (leaf 0x10d1a7)) (.fork (leaf 0xe615c2a853) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b235462855)) (.fork (leaf 0x1021c434831) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1be17c2b81f) (leaf 0x123896))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x2023c4748d1)) (.fork (leaf 0x11318f) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xf21642b855) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61cc3585b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x398370680ce18823026) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023fc60881)) (.fork (leaf 0x17a2844e88d) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2b9)) (leaf 0x1822c4568a9)) (.fork (leaf 0xee1642b853) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ea1d432835) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xea1b434865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f22e45a899)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x19224444809) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c2344668c9)) (.fork (leaf 0xda1ac3284d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4e899) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 56 6 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(start h 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x168eca592)) (leaf 0x1422744c821)) (.fork (leaf 0xc214427849) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13a2444688b) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1762dc598a3)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1c23746689d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d633c668cb)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x128820))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1b22644a889) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1548f8)) (leaf 0x1762b45588b)) (.fork (leaf 0xe616c29843) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1b235c69857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd619431843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1aa2644a893) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21642a819) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021f43a83d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de33c6584f)) (.fork (leaf 0xf21a433849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x6a054)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 52 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1736df2a0)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0x2a03403005109c13024010) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021c437869) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xce18c23827) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x18ff1862e)) (leaf 0x17a2b44682d)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d432835) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1ca1d432863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f22e45b839)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de3ac718ab)) (.fork (leaf 0x18624c41803) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ac2582b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 55 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 91 [92, 89, 95] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 63 7 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14f86e)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xc214426849) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b235469895)) (.fork (leaf 0xfe1bc3382f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc217c2d81f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xee15c23817) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021e43a839) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1da344668c5)) (.fork (leaf 0xd219c31827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762744d893) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x15687c)) (leaf 0x17a2b4558a5)) (.fork (leaf 0x1aa1642a815) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1be35c69857)) (.fork (leaf 0xfa1d439835) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619c31823) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1722dc5a839)) (.fork (leaf 0xf617c2e85b) (leaf 0x11d88a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x10e1e9)) (.fork (leaf 0x1021fc3783f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61b43584b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1528f4)) (leaf 0x1722a453889)) (.fork (leaf 0xb615429813) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61ec3a873) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842c821) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1a224446889) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xc21642b819) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de344678c7)) (.fork (leaf 0xe21a433865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x7)) (.fork (leaf 0x17a2844e81d) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x63e)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1ae17c2c857) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc39857) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x19231c62889)) (.fork (leaf 0xea1a432845) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc798d7)) (.fork (leaf 0x114197) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f62f45d89b)) (.fork (leaf 0xc21742d81d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1f63ac658ab)) (.fork (leaf 0x11e23445883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e234466891)) (.fork (leaf 0xe21b43284d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e821) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(finish h)⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x165ec4298)) (leaf 0x14227c4c821)) (.fork (leaf 0xa213c26849) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x10e1d1)) (.fork (leaf 0xfa1b43282d) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba16c2a81d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19623445883) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1762d4598a3)) (.fork (leaf 0x1ae1642b817) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xee1cc2b837) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b234464889)) (.fork (leaf 0xd219422825) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1422644b889) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x153876)) (leaf 0x1722c454889)) (.fork (leaf 0xe616c2b853) (leaf 0x1ae31c2b847))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec39833) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd619c32863) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc69873)) (.fork (leaf 0x340580a012223846010) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1b21642b849) (leaf 0x11b806))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239462865)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de37c688cf)) (.fork (leaf 0xd219c32829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x4f01e)) (.fork (leaf 0x17a2744681d) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 51 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [35, 43, 99, 107] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x16fed829e)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xc214426811) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba35469855)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea2e45a895)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1a433827) (leaf 0x129822))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17627c4d88b) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x188f0a2ac)) (leaf 0x15a2ac4682d)) (.fork (leaf 0x1aa15422815) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ee35c63857)) (.fork (leaf 0x1ea1d439865) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1aa334648c5)) (.fork (leaf 0xea1b432863) (leaf 0x12681c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1822e45b839)) (.fork (leaf 0xf61742d84b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x2022043f879) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x14620c11803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 54 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 61 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14e86c)) (leaf 0x1c22844e821)) (.fork (leaf 0xc214427811) (leaf 0xda19416825))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ba1742a84d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15a2744688b) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e62dc598a3)) (.fork (leaf 0xbe15c23817) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ba3546685d)) (.fork (leaf 0x106a0b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d6334658c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1b22e44c889) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15587a)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x1aa15429815) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1b235c63897)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a632c61883)) (.fork (leaf 0xe619431823) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b21642a849) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f23a472869)) (.fork (leaf 0x1021f42e83d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d21a433849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x176ee62a2)) (leaf 0x34c398570a814e28843026)) (.fork (leaf 0xae15429843) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b235462895)) (.fork (leaf 0x1021c436851) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfe17c2b81f) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023c4778e9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1722dc53897)) (.fork (leaf 0xb215c2a849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744a81d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2b7)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xb215c29847) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1b235c64859)) (.fork (leaf 0x1ea1d432855) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca19431825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x15224444809) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b435865) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 56 6 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(start h 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x168eca29a)) (leaf 0x1c22844f821)) (.fork (leaf 0x1a21442784d) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ae35469853)) (.fork (leaf 0x1da1b42682d) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfa1742d81d) (leaf 0x120890))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e62d459893)) (.fork (leaf 0xee15c29817) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1c23746a89d)) (.fork (leaf 0xee19c2b837) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa212423809) (leaf 0x112a23)) (.fork (leaf 0x1722644a889) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x154878)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xe615c29813) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023045e8b9)) (.fork (leaf 0xe61ac32863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63cc718d3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc21642a849) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021f43a86d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d21c434867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x6704e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 52 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x172ede2a0)) (leaf 0x1ca2b4548a5)) (.fork (leaf 0x1a214426811) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021c43786d) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x17a2d45689d)) (.fork (leaf 0xbe16c2781f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x116a2b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x19a3144684d)) (.fork (leaf 0xee19c31827) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x13a26c4681d) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x18c7112ae)) (leaf 0x1da2b45282d)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d432855) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1aa33462845)) (.fork (leaf 0xea19431825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1722dc4c839)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63b47586b)) (.fork (leaf 0x14624c41803) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 55 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 62 7 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x16ced229c)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0x1a214427811) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b2354698c5)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc217c2d84f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2744888d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17a2e45a895)) (.fork (leaf 0x1ae17c2b817) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021e43a869) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d633c6584b)) (.fork (leaf 0xde1a433863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17627c4e89b) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x185703604)) (leaf 0x1622b45582d)) (.fork (leaf 0x1aa1d42c855) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1d439865) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619c31843) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2744c895) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe1742d84b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x1021fc3785f) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61b435863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e26c4781f) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 53 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 60 7 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x152874)) (leaf 0x1622a453889)) (.fork (leaf 0xe616c2a853) (leaf 0xda19426845))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1021842e821) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x14224446889) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xc21642b849) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be344678c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x10114b) (leaf 0x85)) (.fork (leaf 0x1ba2f45089d) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2bf)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xbe1642b817) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b235464859)) (.fork (leaf 0xf21dc33837) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1131c7)) (.fork (leaf 0x1ca1b434865) (leaf 0x12789e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3545a875)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc21742d84d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d638c5586b)) (.fork (leaf 0x1922a444809) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c234466891)) (.fork (leaf 0xda1ac2682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844f89d) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14d86a)) (leaf 0x14227c48821)) (.fork (leaf 0xe21442784d) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1da1b43284d) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xba16c2681d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15623c45883) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xae14c23817) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1181d9)) (.fork (leaf 0xfe1dc33837) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1d436865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b22644b889) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17def42a6)) (leaf 0x1d22e454889)) (.fork (leaf 0x1a616c2b853) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x118a2f)) (.fork (leaf 0xce19431843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1a625c49883) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b21e42c857) (leaf 0xb8569236))) (.fork (.fork (leaf 0x10a139) (leaf 0x1da39452865)) (.fork (leaf 0x1021f43d875) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1de3446784f)) (.fork (leaf 0xe21a433849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x5b036)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 52 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 58 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x150870)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0xe214426811) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea35469855)) (.fork (leaf 0x10a16f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1822f45a89d)) (.fork (leaf 0xbe16c2b81f) (leaf 0x122894))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e2444788b) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea2e45a835)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1da3446684d)) (.fork (leaf 0xde19c31847) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x10ea1b)) (.fork (leaf 0x11519b) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1578fe)) (leaf 0x1da2c45682d)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d432855) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1b432863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16e2644b893) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1722dc54839)) (.fork (leaf 0xf617c2d84b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3ac718ab)) (.fork (leaf 0x14622c41803) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ec35863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12222408809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16bed029c)) (leaf 0x15629451883)) (.fork (leaf 0xe214427811) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e635c69853)) (.fork (leaf 0xde1ac3382f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ba1742a81d) (leaf 0x121812))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e62ec598a3)) (.fork (leaf 0xee17c2b817) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021e43b859) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d633c658c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e4748b9)) (.fork (leaf 0x13e2744d893) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x184f022aa)) (leaf 0x1622b4558a5)) (.fork (leaf 0xb215422815) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21d439865) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x19a324628c3)) (.fork (leaf 0xd619c31843) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa25449815) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239454869)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21a432829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4b88f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 53 5 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 60 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1776e72a2)) (leaf 0x1161a7)) (.fork (leaf 0xae15429813) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021c428831) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x10aa13) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x10b13f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x12223c46889) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee2e45b897)) (.fork (leaf 0xb215c2a819) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61cc3583b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023f460881)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2bb)) (leaf 0x1622b454831)) (.fork (leaf 0xbe1642b847) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc39857) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xda1a432845) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x15226444809) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e2344668c9)) (.fork (leaf 0xda1ac3282d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c4e891) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 56 7 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(start h 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1696cb29a)) (leaf 0x14227448821)) (.fork (leaf 0xe214427849) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3384f) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xfa1742a84d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2444688b) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1762dc59893)) (.fork (leaf 0x1ae15c29817) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x19e3346588b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1722844c889) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1816fb2a8)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xe616c29813) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x18e31461883)) (.fork (leaf 0xd619431823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e638c698b3)) (.fork (leaf 0x16a2744a893) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21842c855) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e23a472869)) (.fork (leaf 0x1021f43685d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a433829) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x6d05a)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 52 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 59 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x173ee02a0)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0x102151) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021c437851) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xbe15c2781f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13e23c4580f) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1ec3585b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x17a2744d81d) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2b3)) (leaf 0x1da2f45682d)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d42a835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x10e1c5)) (.fork (leaf 0xca18c22825) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1822e45a8a9)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de3ac7186b)) (.fork (leaf 0x18628c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1a233c66851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 55 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(bitC h 39 0 0 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(start h 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14f8ee)) (leaf 0x16a2a4528a3)) (.fork (leaf 0xe214426849) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ba354698c5)) (.fork (leaf 0xde19c2782f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc217c2b84f) (leaf 0xce595242))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1722d452895)) (.fork (leaf 0x1ae15c23817) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021e434839) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1a23346284d)) (.fork (leaf 0xee1bc34867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1762744d88b) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1568fc)) (leaf 0x15a2ac5288d)) (.fork (leaf 0xba15422815) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ae34c63857)) (.fork (leaf 0xea1cc32855) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x19a31461845)) (.fork (leaf 0x1c61cc33863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44e895) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba16c2984b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1111e9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61bc35863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11620c05803)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a6ed2a4)) (leaf 0x1d22a453889)) (.fork (leaf 0x1a616c2a853) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10218428821) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1a228448889) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b21842c857) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e63ac71863)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21a433865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x87)) (.fork (leaf 0x1ba2844e81d) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x16e2d459893)) (.fork (leaf 0x1ae1642b847) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23646a859)) (.fork (leaf 0xee1cc33857) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1a232462889)) (.fork (leaf 0xea1a432825) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x117197) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f62f45d83b)) (.fork (leaf 0xba16c2a84d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13623445883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1a233448851)) (.fork (leaf 0xe21b43282d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xba1540e815)) (.fork (leaf 0x1822844f899) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 57 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9a6134904086ab09a481f40ff81fe34a2157c2af1a6d0d2e4b48a48868f3cdc2058f38868b399446e8e6686873e245378f8a868339944718e66867b3a8c1968ea0867739cc7328e6718690ce679b89ef1e710cde3988bc2866b069c155809a83db07b45e2433396b2281c5e641b18eea06c2198c9950e2e26ba197c84b10a20252196c94517850cae0c482e686530fec5e5432590a6215404a42958c3e0a52190c09d0e150b1e4c68b19136d0b1679b841b1e710346190832301b203dc07a8dbf01f603446a882c51ab2358c6b640d19ac60b1c6b88d8701a23682191c0eb1bd10c866fd8df9064203be0778dea864303d418ecdbb029e058418ac0eb1bcd03d6097831d062a361c07a82c71ae50c766ce831b862a0c666c18d78862b03d46b7830b9aa203cc6aa40f581e60b146ad40f3822e0c1c18580d781e603d418080d6861703fc6954307855e34e2180c301178633e43988cfa86032f2c5e28cfb00ba33e2172ceaf016a3ac216fceef01663bc216ccefd05b23bf45e783b31dfd0b665e589911dfd0b465e18fb704a63ee2167d01316464052134c269207a198c81d426984d22f42166d05d0196417a165d065019a419a163c2c50237357c08d82af01da34f2162c119057203fc08942b9855e34ea07fc0ff17810ace77183871dc10ac60aa81f303d90abe699825b1a690ab65e88b6f11022d6a155c963136d0aa605383a506c20d6a151cb0b19362c1214fc7990e261c2a14ecff90b963fea14dca3f17990a665e88b53193e2d6a085c44102150a5e3278bd0852b0e142d7429395662ad404a428f8fee026a146c7cf17810a2e4cb899901290a1e2e085c301310a165208bcc84ff0df42e0827d8b72306c2d9426d9022204c5ee426b8ea21f22134d03b207a2dcc5e6426787f22f2a132ce191c5d098e73282ab1ccd07be5e281ef183606aa12fd027017e40a212ecb7f170607aa12dc777178509667ad8f7084af3f0c05b8fc484ab411c12a42198432414212ac219209d094e5528531179509461748c2905c909164e589c51361090e3cb874a846b2c246538b0684673fe42e28ffa846326bc64b89ac8433412c061904c840b08145e142098d7a2f3a0ffca1503fd08163f38c7d0fd1080e44a88930129080662984ec83ff284c04a41ef83de2f120fec22305cd07c62758bce83d727a44f58bdc83d313bc5e741e595222f320eec5b5188216da0ebc3fd1795072e4c581c792b626ba0d8cb85118d06be1768c3105d106ae0f48bc4834f27b44f3809a8347151432a41a18f9a2f020cfc403081202620ced06d20f904160828ec882e30414763416f820a3b120b2c1051d85058e0828ec081b303646ed416181b237620acc0d91bad054e06c8dd482a303646e940f781ee37320a7c0f71b9504ee07b8dc8826b03dc6e3413181ee371207dc0fb1b5d04be07d8dac825b03ec6d5412b81f636a208ec0fb1b4d046e07c8d4c823303e46a5411781f2352208ac0f91a8d044e03e8d2c81e703cc68e411181e6346a07ac0f51a1d037607a8d0c81af33fc06b80dd19e1043e06b8cec821b2efc419410b888a024a084cbcb0c2a041e1c283f4820b3af40538ebe820707945e2410195762af404a40ff9a4a349c07ec761179903ee6d180a11b4903de6e08dc301e305845e240ef9b6230546d940eb9bba062c6ef40d99b9e02bc6e840d181a203566c48d7881a303ec067c0fd01f2353c0768d4101ee34c40798d2301e2035406c80eb01de0344067907b20f232ca067c0cf198103460688cce81df03bc66c40eb81d6339a06cc0d919ed035606a8d0681e303c468a40fd9aa2358207dcd751ac5035e06b8cdb013a337206bc0d719bd03e66a180ad1a8903b603e80f71a5d01f607c80fb01da037406b8d011a0633ec6778cf119d6337c03e8cdc81f703d468840f981e6347a07bc0f701ea03c468940f781e6348207acd090152342a079cd17013e3462078c0d501da341206ac0d901aa33d206cc0eb01b23392075c0ef01d6335a077c0ef01e241e483b8cb081e3033c65f40ef81a23332076c0d501ba33ca06ac0d901aa338a06cc0eb01b23352075c0eb01da41dc83a8cae81db033c65e40eb81a2332a06ec0d501ae338206ac0d901aa334a06cc0d901ba41d48398cac81bb033c65d40d981a2332206bc0d519a2035c06c907120de32a206cc0cf196d035e0688cc481ab035406b907320e232aa06bc0cf1971035666380d1977a330a067cbb9196903360048c690015032e0048c670015030e0048c65001502fe0048c63001502de0048c59001502d60048c37001502ce0028bed000d02be0028beb000d02b60028be9000d02a60028be7000d029e0008be5000502860008be30005027e0008be1000502760008bdf0005026e5df8bbb17b102665de8bb917ad02565dd8bbf17a9024e5dc8bbd17a5023e5c8800a811725fc0034089907a001a042c819000501f637e800280f3001c37c800480eb001c37b800480df000c376800080db000c374800080d3000c373800080c3000c372800080bf0e5c002405b82e2001202cc0cb0009014e061800480a302fc002404d80fa0002025c0790001011e03a8004804f01bc002402580da0012011c069000900860028023000d007e0028021000d006e002801f000d0066002801b000d004e0028019000d0036000800d0005) (q (ReplayFast.packedGroup 6 0x13ee0f984fa8bf72f445c2853a8bf32e1434684ac8bcf1fe43fd8bdc8a4314845e045dd97861fd43b483688bab185c2f745d3936a26dc3908b230371090e3b782428b9f00e401845cd97861dd410245cb834e026c4b289b68b9314e44db45bb882202622d6c2331ffd16ae0aa85c303b916a673288e71ccd03ce6b180f2878b0f141e381b88b4f3c54795459d9c2607ec70a45999f1213247c5458b8b6630fc2db45898a46160e2a981f08b0338ec721456f829209c22b5cabb0ab5157e73288eb1ccd156e4ad83de8aaf188c5e2455387620eb40494551843e088404945419f5613bc7d6453f9d9625ac766453d970a1dd40d88089119914ee1b78ca7071d14e663789b48a6f25a416345359f023e52299c32f160914c67f18ff11ffd14be80e8623203d14b61938bda8a572c844d845299642149e4d88c8f1365148638d87f7051914765e6896916f20a1228dc71f165226ba1eccbc115221c7c5e0875f12560f6228bcb2d16222c3228ac38714c6128a289cb2d16262c32288c7150641143e18f82ee8a13213442480948a0715242a380928a032afc2af8bd089ff2f043ad87f503410f8e427891081fb03f45e0403f83ee00fc1f144fb828a06fa27cc1b7183e06e227bc1f303ee026227acbd116da2ac41b644f38f420d92277ca93179913961da83b70125136655b8ab90129135e55b897507bd13567cb8f7d09a73d7c7b443f59fa63ebc1fa44d19f1a3e7a267cf651efd13367b28f7889973cf47a944b99e223c9a25bcf111e590b6617282d8896b39ac73f44b39cd63a12258c4831ca912be71f8e54893b38fc72d4481890238ba23ec47d1c11126e6f78e08891f11f4701448d9bde380a245c48b086b10d47c7448b891610ce2198f7a8917122c218c4311ecd122e214842b88563d52214c16f084f10a479f416f82de108e2138f2882df0acc211816382de058c76942b385663c4a211c489027704ec2118e968913121c210c4211d01121e242841f883e39b2242c483082f105c72b44838906102e2058e40890712041ffc3ff1c61120623f815182a2386a23fc47d026304c4702447d88fa03ae0758df0859f2e9c47c40f381e6043e6bf810f059e365223ec0f3059b04741668d8084bf097c134443984be10e223dc3fd087111d67fb900488e33fd4802446f9fee400a236cff5200511ae7ec8fe888d33f647f344679f4e0fda232cf851f35118e7c38f9888c33e147cc445f9eb63dca22ecf331e91116e79a8f4888b33cd47a54457884a3c72082ce8b02091156746810488a7398c73b44519cc639e2068c0d11c4d112e0688e2481e711240798d568893354c6b5419da0aa067221fd053033910f682a90588617414c82c40f581ea383209ac0f51c15034607a80d11c2103d609a831502c2053c18580f51b7904d609a8df6887704d46fa419da0ae067210cd049043109a681c8268887340dc1344355a06a0d5221bd03306a9097e808825e87fb403c12f43fba0160ff21fcd00907f50fde7da83f885a33ecc1fb42579f62095c1688fbc84af095c7e444359eee10ce7b184319ea210ae79d84299e4a109e1598f0e884b3b741f9433d9db20c0216fced502e10b66768816e8567058c16c82df1d9e0acc77242df85be3bca16cc2d91e01041674f810482cb3a740b241539d32054a172ce950275058e211816305ca3a4c19e8ea485cb0b9475944239cfa1086734841f9ca6105e71e840b9c5a0ffe70b81519c0204c60758dec823b364c08740eb859e03ac0a881311b6a364408e40eb81d63782167cd7d059b354c6b340ff99d603fa165cce901fd06760ce82cb059a418a165c2cb20d506760ce82cf059a4182167c2cb20d1097e12f9025059e406a12fc25f205d0ff61fe9023059e40621fec25f20590fee1fd9021059e405a1fdc25f20550fe61fc82d11f810fe612b8fcc87ef0fdc1688fbe87ef095c7e543f587ea0b447dd43f584ae3f1a1f9c3f307ea0acc77643f585be3bea1f9c2d91e110c0618083f305663baa1f9c2df1df10c0616c8f0682e305c418082b31dd10c0616f8ef682e30b64782416f82de05c41598ee682e30b7c77a416f85b23c0a082c10502de0cf4756416f85ca3aea0b2c17102ca0cf4755416585ca3ae20a9c16f02a60cf4754415385ca3ada09dc16502760cf4753413b85ca3ad209ac11102b20c2c095cdb9027504460758de4821f043c0a98135025636da087c0eb1bc503fe08a82af01fe037608880dd021e0c02129c25317850a7e197828b012a1cb414f43338cc219d419943f185ee052413b43ef85462c2c3108bca827302842a4813f02710fb604e829e87d702840c6815b027109ae5e0879d04d5090e04f824287d312a462084aa87cf0b9c61182ea87cb02bc2e1815503e605140bb43e3837630440de43e18ca22f421efc0a712a90f7606586d487b713cc5e743d98f922f021eac7c717810f4e3e58bc0821b03c408643d1814e0d6a1e7c0a90e850f3605081388797027c03f4031813a00c21cec0b307390f26050881a87830fdc5e543bf81962eb21d5c3ff17950e5e1fa8bca871f2d5c5e8437996b62f421bbcb5317a10dc65ae8bd086df2d645e8436d96aa2f421b5c64b17a10da63f68bc286cb027c3a543638fe22f0a18dc7e717850c2e096831b1b32358c6bc8d7f1ad20c2a1afc68b02be0a52180c30119f9) (ReplayFast.packedGroup 6 0x1b22452c8190166084a451ce4f1ac62f045e18d79113618fc34184b5068a38ea3e9ce450fa51aa617b86a88fa7393c3608e590fa522867be8690913f3a0c339489d809609c244dcd6317822f0c6bc863f096110e633d843886ff0dfc1e84885897a0294255448989120b6240ac1a7102921fe38d89b090fb08045e748799ed63df438c8f5e90e30d1c78547fb89721fea434c101053105060a083cc90cf2d8c36f473391221cca432c09d053d21864b4829a90b3089444882f705cd10a63af8428907b2a44419c969135d209e2cc80990c573e242618f8a8bbb3c8c5e58f171e5618aa147ca91034e14da121c751048501e603c8075051e0d8c63885dc903339943e08e66902b149c38d83349027042c0f848118e261962407ca910cb91b4e369828d0e4206e2406c72d0a2103fe07f8f5e8db310dc3f0448b8f7e354436c40ff8ec235443df876b07ea186407f861b09163e7a3fdc7610995121e6a887bf090d1fce3b0845e8fdb1d8412c447d9aa211f2258cd510f7e12c2242cd510f7e1212247cd51091d12266a887bf09111a0e6a887bf0d0512066a887bf090103ce6a880f28fcf1efc13244838f7e354424140d18f7e03443f2ce371c991f8e3e182188fc31f0c12a47df8ec23d5a3eec7bf1c691f6e3df8e328c531d847ac4083814a020c1e5451d8cea19841b64305860a07d40df4429952214720b7c7bf0ec235440b784cb0f8e10a221cc7c3087218a23ecc2631c9d1f4e7388e3b095d1f4625986728f9f2c645588b048f9b2ac422547cb8cfe1f264488bd08f8f3c843668f228f87410c34690448677397c19d47c185820af404c43e184460f823dfce29044a38aa35fcf950d7d1ef63578ff08f7712d416c447f9aa22f0c6bc863f08fd1a766a8869c8f731bfc79746bf8dce1afa3dbc993132a02523dac19f056e18ea3d9c85307911a662618a7b0d311ec63398e6f1d051ab610b82ec80b70bdc0a483f10cbe06fc029805b050e1ab404c46738ed619ca16cc76b05b11ebe3b5816488ab1dac22a47ad8ed604120b7c76b02dd10a63b584288d331a6404c4791895a014425147838cfe1a341bc474385ee1d0a3bfc79b123624423bece7306760d142c0477b8cc219fc22182230ca91de679b8f39058a16ea3bbc0b301351dc630f8bca89ff2f043868c6b09fd1dae748830d1d1d03d607a87679bfe381a3b0cf4f0e263d323acc79f0a211d56196825112791d3e0fc81f517b51d265868c8116051d1e14a861f070a316c2d8474585ee15441734743842e143a39ac32d063e2332399cba3127a1e6c1f1472f97460c9449e87298f36244238ccf911f260d0c7ba84cc8e27111c5e7470b80da1c2a387c72f0e5a0e5a386cbc10eb61fd414645cd97862a842e6470b865e0fb2384cb6d0d1d0f865e8866107c114ce58d853288a7114c2288e651cce397461a8e4e8d1f2f441b68c8b06e10fae0a083ea87ef0fdc333467187ee19c2339c1530d1d03d607a8e228ccf199c33946898cce3f92212c6890c32109478f47038d123c6a37fc6891e310a4e03782928dfb2f3c29183a107b51be64c9856a8def1a3428a44d79426135a37ac8850ea613ca154c54708820e0c15446ed8876126a374c969163226ba373cfa30cdd182630483dc8dc71b8c5e846e595622db41b846e3940e2dc444085fa8dbf14ec5e8451b92d2146a36dc6930ce11b6623f84810dab099409a405d80ba2f12348cf910cd719ac7d086908da72f040d08c6b05191b465e0863f17850a4e149896107bd1b3e5e583388d9b3cdc6268f38883327bc20c8bca89a313441fa43e197a20dac62a83e08d9307045fa81be87670ecc5e589908d8f017c04c405384e2014c13b46c19c9e0d1472c8e6e8d7f19ec35dc6670a610ac61588bc4867739d419d8e4f1cb1084e2d4855f01350846108821317b51abe3338fe2866f2f2c7a08338851f1fd4147405d80ba0cdc5e546ad86ce1632354c1490d4300e434fc18703711a760798d788d3302bc04d4695951a2a5c5ee46938a82119a1fac6210a820fd21fcc2cb07f11a462a082568877186c21d42d98c320b62347c61905bd121e30d80ff090e3a12344c61906791a1e30c845688fb03fc30d847c81eb186c07a416f8c36186407f816e8963186c07f84b0890b186c07f8484885303fc30d861908523d4a247c0ff0c36123a244c61b01fe1222341c0ff0c36121c73f44818c3603fc240447f8c3603fc23f40f38c3603fc07944838c3603fc2418e5a8cfb0b2c23d425f8596097a21cc2cb087119ee16583fa8ce7188423546718c4211a2337c54105a10fde2a08fa907ed19ae3108fd48ccf18847eb4665952e0efa331c96b1799197e0dc8025037d06360c68191012519765e680950ca2256c14246598a4607c2328ca0d141e025225ec4bd098a2f6a327c6c317460f9a326c3a50752024a325cbd111222e141bb463f9b1e1ff46c6463b880a101c5ed4637833e0dec1d546358e4e1c3c1904631978a0c7c0af81ec8c5f3c2c78a462b9e823d0c1a38f0b097118a610c843704aa182a313cb210a65189612881af0d860a62100c20103d1112e58c8b0c81a3186c22580d1026b16746fe40d1826a0342310cfcf0a023f4230dcdb1029636ca165c52f178903fe07f8bc10e420b2a30cc53f1799182e82d819c8c0f1c5c198808b136117f60c486150bdd))) (q (q (ReplayFast.packedGroup 6 0x26da34ec69d12be2d0e6ff887e964b254c57bc7b115a6098e1318af6962f2f0c6bc863f091d2c462ce88ae961f05ec3564aff89ee12ec260874e95f321fc4574af79c9e22ba407c80f179911f64e588b281e703cc23e4af59e8e259a576cf4712d92bae7a3896e95cb3d144b64ad78e063cc256ac6ff152d2586738896095a739c444f40f581ea391a567c0f51c91034607a80d08917122c24e4ab7891612ba376c48b1c891a7634e86ec88771a7421d4aa587de2a9254dca9b17a121864308bcc90cf088c55b47b590ce2f42037c06f0f692ae60bc8ab8953f283c54f475980da1d62563c6c3179d1c2e4cc870a81e703cc21d470b8e5a1c2a562c15f0e8d083672783451515082e45e820b041a2402561c2f703f92afe3bd8bce9573056c09c486196f221824e5c59d17890cde4e5833711a514ae3db852a956f08942fd4ab38c3e041a552c2a3160a0ecc0834a9f912a090a54dcb8504060dda438cf2317962a5c22e88710dfd041e5e58523020d2a6655d8101157a2192433cb7f10cd248e48b892317b92a5e22c845b0f8e3cba43fc69d0919172e2d4855f034e21fc2e54a959c0e2372545ce5d1ce529d65e58f21067224d2332c92317361992242cdff178a37ac24247cb8f961e0a539c443088e2f345e88ba30e111b9638a883c8c6f2f2c0cf861f0dca18da535c0210036050c27b88a894cf01742ab8102890b16742424a638ada15cc1384a3f97960e8451f41c79522071a530c8551311297e38a86e894bb09fc04c41a38cfe068a1eccbc307ab2f041ec892b0ebe31f41ea47b597a228343da4a5b97861e6c5e04a55874e285a499c2f7126518de31b809886d72f0c196877506350a5e5e8836b052d28f655d81010e5a1d6251dca3b136d25160bf85d4821328f408443f18cc2088c1f843338cc20ccc5e845d391221cba241c5c90ba512062408482858b0b145e5475980c21d622aec3af128905062ae8140925f2f441bc8ca106d91dde47587768da72dac49741a183420c3436940238756008c1cb4a4d828e09da51fc19f03af2f2c0eb8bfb07550f3e4f683ce947b0ebc5e542458f3e144438a82448bfb150c35e83af0bf928ee63689b28eb326541928758946f016402882a088eb40c423a41099796148c08449b9937a26e251ac6b5179d22b645680988907120c44f4a2f9f2619aa513c17f144d28a67218e5f0ef9289e2fb84fa944b2c8c59081be9447148c1c28790928b0ecc3e744838d3a10ec70388dd1c8a120c4a28484941324f429e49ab8a321d3a135cbc1152209aa4cdcf0b1409181e303809a8fa3140c13e44878d561acc5ed44759fd611d2242c69d0876381c46e848d0fce266c71d8485090e1f643e845fd8bee17f2149c7b705260252456c28706f616e21eacbc115221c7c1ea47b597a22db426c836c8e5324f44488728881311045044403880610243da452d862e14b23dac18f0f690b1646989ab115a0b1440c87ba8a372a4428d4a1f95221c7c118443d97a22db421e4729923e1ca250bc1930d7a17ba372c04f04cd089e3728bd0831f0afc15d80988283063c113815b0281162e0aa85c30b15223673789608eef239c3bb87c08e371bfc44643d397821c6c3fb83d291373d144b742d99ac62f045e18d79113618fc16c4a15931a1f3216cc7bb068a0b62508c3ad0e89282e1018085036112c616c84b1068a1eea4eec2f713b928261d6837e940b2f2c79083390ff527760a481be902b263440a49cb97963c8c1a38934939302941e5443d89b21a3a0cec43d03391ab618f86ac935b1c0c797426d9b1e09b46c649ab9e462f2c78b89911e563c2c1a388d292fb25f421f49a78ea20a12360c6c1113d0dae62f836a911b3cbc410cf4512cd1ece55a888d104220c43d949a19fc23fb4800867b04be10f40ce835507f208cc7fe499f9e1626424cdce3b1c861274493497592ea1be24cbcf831f29264625b88d312920ce479184b885b338ec24287bb0fb20b623dac7b5056a18ea23ac6891fe208cc7ff8475087101e603c8bc28e67247c3994989931e1e6440643eb8a92087c1f549818f5a10924bfc4550d0d1f8e3d68686887b1f8c21e497d8fc60c2a4b7c6290fe525b63148f6e92cf18a47b640f581ea1f724b0ce890f5d257e70f87da8da71b4c5e0477b8a8a1dea385c0610e150a4e036829292af150c0bf85f70ba910a62148bcc8df3283437c487990f22f3235fcf810d7d1a0e0bd874285b31a0c16c49559cde1f42243c4870ce51ab617b86ac8adf19842b749538fce12724a4cf430fbd25161a28e6e91c7238c256492f97322c744978664928319342e7420584a6081249fc76f0de924e642983250f6e156a366c6891fe10cde3ef86cd066d1dee35c877a926b3cac46949338aa20bba498c6690b7e1642493c7d31213098c73749079746155c558844b120b26343b8490397a215141f049019f123e2c25fc4bf098e2f6a1f0c3e117a123f630286a091f33a1c3d747718ee22f12471c791008e1b1a46ece1d0fb51c265e88ab10e11228e45182d891a73d043ef43b387662f3a45ecf891f16209c26384bf04212056548881491671f9c72248b1842e0fc2457c7e7095d1f867c48f8b0b321a6203cc76900f10d561aa87e08d332a0434c43d78c0a0f5c0dc48ad9e6e104479c45dd8bba1f7a312c2ed044a1892454c2f702f6) (ReplayFast.packedGroup 6 0x12144528bdf09121774607430d881a1d3a167c1df07810a0e0e38bc317821e6c5e68a07178a2f2c5d18a9111222fd45c28775127a0ccc16782f70292085c458805305062dd2167c8cd059e0c3455d8b52859f2f0454f85d3122e24f43ba8b8511221e6c5038ba3152228240d888cd061a192c5a587b5157a1d6438a810d0e4e1c3441a8777059e23da186c22307e20c343bb41c7978a2f3c5e08bcd182a2f0c245847507d615bc0858bcb0a461dec1c28a9f05ee17f40a48a910c3e1c7c59081c7065e216435584ff00d21e644ca83310a2214ac313866300ba140449884090652154420a84190c0d216654f832f0ade2f2c29183850c3e0ba43a28c21075a1e644ca870f0a2111d66f58bc51cf62c3c727877b1f3a11d231ac6ab0d660fac08585230ef60e1417b8149040621a434685f909461e4457f828716ea27743e8856304422272303c52d05d913fe5e58385153e187c101810110d2189c34685f907661d1c3c883ab02aa1b1a245cbcd17862f045e28bcf161e393c5e585fd200e167431f8c151ac610ec71d87f51e1639ec3f182331e463f6c07a83431f3a122c60a8bc317822f145e58bcf179a3e741a18b0f153e393c2fe9007087638ec3fa8f0b1cf61f8c1198f231fb603d438f8b21038e0cbc27f894316963fac3cc89951bfe18d45f088a51c8628a472c88f90f6221c43dc8f1517be2c5c58882c5134e2fac26944ff97821c7c59081c715221d545618859169614f43cc899509fe181a245cdeb0d3a390c5148e5911f221c43dc848b128635e423f8ab7164a0b1478a8bdf134e3fac5f58f6b1bfe05ba23acf231e16358c21d8e3b01ea1a7451488f90f72390c5e2859d178211fc5928f151cb218fc6bc8ab7058a269c5e587f50fc621c45ef85fd200e2f341198fdb1bfe05bc7b58f5f08e9122e5e585fd200e122a610cbcb0406040414c868d0e8e077c0848bfa982b2f3c5e28bcb158e0fac291856f021628440f8448b978a2c3c2ce8f9d1cf63d7c7ed8bcb1ac610ec71d87f51e161f8c07a8bc51af22f045e1863f01e628a447c88711e461ee4721847f164a2f7c78a848b1c9e22bc16289a7179a3052608c997182130760a48c0b85ee05ec0e0456f9796187c02a83b1020d148633c874e87a705ec1d080550b9d0c361e98521061a03f42b7416f9af23c8c16c816e838f264c0e342c59e462b4c2d382c497db38ec4a98262949b2f2c1d081d7147e100c52647f581ea03420d0cbc115221d6c3fa81a09697281c54f8c0a80b718144b0805a8d7f3c5c5a5846517da1b6c7b4846d133e2504364819d04161afa602c9a70c77134c5f6416f9ac605ba17dc2fb0c7505be71d87fb17122e1c40c816e8da3358c5e08bc31af230120b7c6d102dd2c5e6b18b1717812ffe02584a297bf226c5a883470c5d21a654f886892c318145ef45ad9ed216b2131c88d04c625825efc21f04420aa4354809288eb133c5e986e717be0d0c231869108e92f7e7ba8bb9099a1b6c5178fdf17bd11d636d847497cb08cc7ce8fdb1ed2303c1a18be48b5b08cc2678bd30dce1dec2d6834317fd16b67ba8bb9099a1b6c51785ac8d431a842a8805a98333fac5c08f21135a3e745e78fdb1e1629546078c159ed20d0c23189970db63046373877b17cd303e7ce8bcf04663f6c3bd8be89817040454d4a1f92d22ca450f4c099642287a603c5350dce0fdc26684d11efa1a444d04c058c7e05ba4d0cfe117ae3fac60289a097bf2f5c5eccbd917bd30167f5847098071dec36c432b85ee0caa5ffc4630d221b6c2d64bfb96420cbc5524bf983a2070a5fbc6bd12ad2f9e7f58fdb04662f9a5f4cf1517722ef45f449438d722f3a49dc93b12862f725fac5010a8a192a5f5c463132e19c63388bea97bf25045ef4be588c6265c5f44be18b3a2a52079c59d01e52f562388be48b5b3f7c5ec8bd50b5a25045f046bf8d7e1b625f9cf211796117419c4bed88ca3df436d8bc717d711b437389410f7a2f7e0ce8fff17bd2fa636d86e717cf11b43de8be592822f8e7ff8be192fa2f7e33d86d897b31a242374bd78d123fca5eac6af1fe52f4e7c18f9688cb3e042324bc79f023e5a068c0d108a52506818867c8db340c436c460790a2181a376c00d1281122e376848a80df01b403746ed8d3a1bb22fac5430c2e17d25bac61f16e925162fb84e5128903ce07988dc896337ac2584a559e162f1a2fac5f514a92f267858bcb1e420ce438d4bc79e2a29d2303cb210c6a181a5decf7509aa269c7c04bb99eea11945d8cf811ebe2dca4d3cae5134e2bb25d7c443179d2e865d0890397a22f3c35c890297033c845e589ad17012eae221844709e92e865e08b919786221c5d1893d0efe214c42a8b90973b110c223868e866f3c5c795833697232f345b8875f0ca224fc4074b8d86fa17042d84b898042007c5ab4b87802600645ab4b8190420ce25becf0b133e12dc5764b5996b219aa559cab31795296e52d891096f708bc2874a8d951a27a44d84b758b1622b25b9cf1516952b163458ac496972b5c5a544d79316135a5b5ce3b16492d964298b0496c3083471d8a2896bb13944ab44d792ba135a5adc5f70cbd2d667ba887896af1de43674b5397a2284c3254b519136269c5754b4b90422bd44d3c7c71e550ca61948c490781147e5e68a0f134d10165e584050a3e0eaa4e6c9cd138e)) (q (ReplayFast.packedGroup 6 0x1f8c10688f915aa1ee444d8e4f1af22c5c17d430d9fd639ec7858d6308762f146ff8be1159e03443f1820d11f22b547278bc1200e08cc7ce8bcf17a21d1c511815516ae0c341b5ca15138e14dc5e6430d9e462f0c3dc863f1af22c5c44d82fb88fa1b0478a8bb91e163cac4698bbd0dce0fdc2368941033a1b6433d8fff0d9a2f345ac83d909621fea178cbc505b70bdc1f342cf83e21c4c214429795222f443478a9f048b0914328428d9796358c5e08f691ed63d844cd8a1f0f7637ac55b42739cca399c1a085cb11da1a5212fc855132a2c12122c7b714bd01e603c828e81e72f045e1863f1af2358c72180f31789068650f8f60808f011c5e88223008e2f445e786b9008e2f443308baf052d050658b8b1080b70bdc0a488fd0552258408580830125011e5e18047048a2f1407e81a1179a2f3c12f81410c0a052417b817b07d60c1435488a900b60f5c1e2810b03f219a443e826b87b61464243414197821c7c48f826b0281097e5e783a717ed09165e08bc5008e03f45e181a1179a2f3c54f817b05ee18140a483eb0552072c0a086a911520f5c1e286a102161d141ed86690cda1acc4d541cb8d7a09120a0ca910e3e2a640a041a1978a2e8c0bd82f701fa18140a48ac7179e0aa41288745075200e45fc85ce82832c844c687490c4e1be44ad89b881fb240c16d8bc5008e2f0c5e08bcf174629842ce814901fa2f347ce82331e163f6c21d8e3b0fea03d454f873305ee05ec51e8deb0d3a390c514897f059e401c1868dff1fd62c8c512887f0cbe13e40fd8bed0e4209cc56a8f5f0fda050454f8a3d17462f3c50381a10c9505067ba8ac50fc211845e486db0281068635c8b7a81fb011c16d8bc3179a3e745e0879b179e08cc7858bc51fb610ec71d87f501ea393c4488a9f029216740bd8a6117461ccc51e82f71bd60bec34e8a8b1c8625fc72c888d15aa3d7c3f680fd200e0c346ff8feb1646289443f81a10cbe13e40fd88af05e21c84139895514122dcc5dc8f750db61f840a0c46d0a6a1b9c3de8fff0cf6097c601819c81fb2f043cd8bcf17460bdc3998a61112205ec0a48a910a8617dc5138b5b09f21c840a088690d1a2dfc5c18a5d03962c7458985e70d7a0a341f5894501fa088422289c88397263454f8a91151a26c40e589eb1246174a186cba3131a2d941518b0d0346025449c895b137a28ea16dc04717862f045e782331e162f147ed843b1c761fd407a8e7b0fc60b6c5e681490b3a2c3c17b817b1c9e0bec54f8f9d151623e456a830d04121ae435986ab07e237ac34e8e431cb21ec478a8ad716a20f3c4c68bc1179e2c3c0bd82f702922a445508a0712ea2e145a587990e5a262438a870d06d60bc41768625044a219c57387b50a7a2da42938a8d13d624ea1e7cf751ebe37ac34e8e431cb21ec4803843b01ea2a2c47c8feb0d7e1eec4578b42861b358c21d8e3b0fea3c2c73d87e3178a011c5e18bc1179e2c3c72780f5179a0bdc0bd82fb151623e456a8f9d153e0b6c31f82331fb609146bc900701e6390c72c87b11e2a2b5c5a8830d1ac610ec71d87f51e1639ec3f18bc5008e2f0c5e08bcf161e393c07a8bcd05ee05ec17d8a8b11f22b5431f8d7901e6390c72c87b11e2a2b5c5a88245200e3e742ce82db1fb60d0c6ff8b17115e1eec4c88b7d08c61b6c1e78deb0da23dac608430d8ef60c341f8c98d18122a644ad8626879f25d43858bcf0ef62d2a16dcd63087638ec3fa8f0b1cf61f8c0238bc317822f3c31f8233178a3f6c07a8ac7179a2c3c17b817b1c9e35e47ce80f31c8628a472c88f915aa091480382fb0f623c5456b8b51079e358c21d8e3b0fea3c2c73d87e301ea2f145e08bc30c7e011c5e78ac71af203cc51488f915aa2c3c7278e431cb22f3417b817b05f61ec478a8ad716a209148038f9d153e16747ed89751bfe3d7c2478b7305b622bc6f587bb0da226442d643cf8ef60c3454f8c0912b60b6c7af430d9bd62adc3dd89911fd62fa217dc1490b52157c17842dba00e26345908283065e08d44e38c18848b05ec5fb8229876a0b6a0d1ca911746283c5068325054604044c68245046905062a18661028228d422181a304522512178ca91131a20540d38a25090607ec4b189a9013609ce3fb827285b70edc3a242cf84121a0a139c72b079d011e4818047178a2f2c30f8bc107d60bdc0bd8bc3179e0e841e98273070a0aa4291810b080a075c0498407010618dc53583e50e660aec15a848705cd09ce1548550838f2f2c291838507d615bc08582a90aa2024c0418a3f028e0e840eb8403149a071c139867917fd071e17882fa808f2f145e581c7009e2f3430f8bc1179e0e1455983290766106c0138047183a0a0e38f8528838f240c5e2817b178a0fac5e7828317862f345e581c70ade042c17b81490a461dec5d18bc1153e1ccc44882cf05c21acc35582db07e215bc0858bcb0a460e1430f875900ba1c3c15881ef0652154c0fc81f511c6221433c830d01310fc6080863510d2029c50686f90126147444e86f6859f3c2c6b1843b1c761fd407a8bc1038e2f145e58bcf07d60a0c5e187331bd61a74514897f1c862f343bd8ac51c9e3fac448863f0ade042c2fe90070b3a148c5d18f231af211fc5f688710f720fc45e583850c3e1a342fc87470f2205545ba80990a8e017c167893287e321a43ac87271bfe) (ReplayFast.packedGroup 6 0x1a46bc80fd09023c5c19b89ad177a3da445080fe80f32f345e78069178a2f0c1ea83d302f60bdc0a483eb07ae042c37e406980f201a45d0407980f2088c5e88069179a2dc403c80f3140e219a079c079042e2f140a08f9d0b3a3fac0348bcd200e03cc5e583391e4239ec785843b1bfe2f8456780d10fc611745b088f90f72226c5e18b1707aa22cc07e86c113363c5452a8bb916b22ef407f4141978a072c5e740fd978a16746ff8deb1cf62c3c45140f380d203cc5d040f59eea3012079c0f3042e01e2079c07904462f3c07a86c300d22f340798f9d0dc639ec785843b178a37fc5f08acf01a21f8c5b088f915aa393c803859d17862c5c1ea88b31bd61b0416c8f15133e2b5c5a88bbd17721b9c1fb8be700d203d43618bc100f2148c10f82210aa60b3a07ac069179a03cc3718bc50b3a03d407e8bcd00d21b8c5e88b7117822a4403c822515622eac3c1830c81fb3f6c07e40f5978201e40348bcd02821b8c1c2852317a22dc41128ab109ea2eac3c180f509460284026858282833fac0798bcd00d239ec785843b178a37fc5f08acf01a21f8c5b088f915aa393c803859d17862c5c1ea88b31bd61b0416c8f151ebe267c56b8b5116e62f9207ec3f100d103d65488a0f048903ce2fe8bce80d301a45e7804700f2087c170822101e629cc07a804700d201e41118bc102de2f3207ac589179503ce03c8bc50442087c5e784e517ed01a65e280f300f2087c5e780fd1796167473d843b1c7603d46ff8be1145223e410b8e4f1c8639640a08ad31e161fd43f18ad51e461ee45ef8bb903461af41118ac700d22f320d1c0fd00f22f145e5821f179e08840d0c5530ade0caa07ec339087638ec3fa8f0b1cf61f8c07a8bc51bfe2f8451488f915aa068479087b9113601e410b8e4f1c8639641118bd11f3a2f3c079804717822c64558898d01fa2b1c35e8a150a2e401c7f58b2f04e61ec478a8a5517722ef407f8b59179a266c28d87bb1bd6167457c41a1979e01e41118bd1008e2f0407e8ac70d7a07941b540fd978a16747ce8bc103ca03f45e28079179e087c1108b5c81fb401c7f58e7b087638ec07a8bc51bfe2f8451488f900f2085c7278e431cb226345e080471632172c3d88f0b1e2a2b5c0798b1716221eec4c88bbd0fea1f8c56a8b511772088c07e8a1f179903f66f586d116b203fa079c07904462f440238bcd140e2db4433407981e62e8402380f3157e03f45e58bc100f22f320b7cb1917a22e8c0d1870881ff08cc20240fd979e03fc2918abf17a203cc4488bc501fa011c5588ba31632097c5e08bc30e6605ec5e68b6d00f201bc54f82970ade0c940508907070a157419580230c6903fe55f8bd101e6011c5d18bc101fd03f6079816f01fa2e820b7c0f3157e2f445e08bcd15222db44b4851f03422f2c5488bd102de22445d18ab10a6e01bc14c89eb13d209741928b8316fe248c49b8a5a80f32f0c49e879b17a22db45d18ab100f21ecc14b41a1979e2afc5e680f3075e2f445d187090d7a20420b7cb67164e199207fcbd1179a2a4450380ff12d22db428f8b1909ea089c44b8a510f6e1b9414940ff979a2db41a540f3979e081417b8047157e2f040b78bc502f62c3c176832d01e607fc35e82e681e72f3c1628dff02de2f2c4c68205008e2c6455f8bd11562401c7ba83391cf63c2c6b1843b1c761fd43f18f2108ba03d45e282f7179e05ec17680f3067623e43dc889b17822f0c31f8d79062e0c9c5878e4f0b3a3fac7ce8b1702822dac78a8a5517722ef44d386e707ee0b6c56386ab142a145c5978273051a1eec4cd8b59079e268414e80ff120237ac0d08c0683ff2f0c5e88bcb09ae17343968ab116320b9c5638a9b03fe0a8a0b7cbcd040a011c55f816f179e2f145e88a0705ee193c384416f979e0b140b744058dce0fdc1e7416f85f605bc5e643cf8d9a2f545638bd882df081471d80f31c9e396473d8f0b08761fd43f180f5067623e456a8bcf05ee2afc5e88bc51bfe16740a08ab915a63c5456b8b511772193c034cf0b17822f0c71d814115a63c545e88a9f008e25a45b68a9116322ac414b806902de273450a432b979e148c40942c58d7a0caa0ffca13141607fa0b7c04704662f3c2918bd109b2401c71d8b17115e2f0c7f58f9d1e162f04162856f177a042c37383f708da25040ce86d90cf63ffc3668b59179a05bc21e8a0d1bd62fec02784fe840b2afc2018bc305f62f1455f8bd1040a0f3a201c6e317990f3e55882f11fb616741e7420585e22afc5e88ac7040a22044978bc3178a2afc5e88b8511021dd40bd82f7114e1cd41764205978a2c3c1788bc5040a3f6c55f859d07e32f0c1e7ce7b1e1610ec5e28dff17c22b3c06887e3041a23e456a8b1708fa1b0478a8ad716a22f347278bcf0d7a401c5638f751f3a39ec78583d51bd63fac16c823313222df431d42fb961e2f12102cabf17a208144408b6f178a24bc56382da840b2f3c17886bd157e2f445638bc1178a05ec17d831f040a2b145e24205979628542ab86310d16057c5c68a67040a13da17dcabf17a20bc456382ad17062dfc3468bcf16de2e745e086bd03ca2f142ce8feb157e2f445e086d3200e08cc7ce8e7b061a2f2c7908339142a2cb413682fa840b1a2c5e88b6f146e02ac5ce82ad07d222fc462820485f73c2c6b1843b178a37fc5f08acf01a2)))) (q (q (ReplayFast.packedGroup 6 0x2c0a1b3c6eb1a510d2e5e6896915262902191c275182e09e218ecbcd0a1a0d2a18cca7917b90ae65e88aef15e62d5211cc3850b7101162838044846f2c6c151412f86ce17042c9411981ce2fc4071411385fe0b9a07dc239046e024a07bc60717a1015e02b8731179503be5378bcc81b312847ba40bb81760504049400b81de0c8c06c80f7022e36fc07d800b1aa2044c6ac848300fa35b2005c48300fa04646b88d8700163682077cdfb1bf203bc18e8117825e0c6415c8d87022e04646b943199b3a0c1e18c82b9822e35bc08dcd5101ae355208bc0d70226356a06bc117060e035c3758d2a8233046c089c1190572044c375cd25012e349a161ce650586399a372cf311e8a3d1c79b8f391e56313479042fd9d1e0bf474846dd951e2a245ee46d791b2235c0d346d397322c7c58246d1941e1d443a546cb979a0a6c64f8a468d7f1a8c47881ea8d4723cc47a81a68d433e247c58a7f179905ae251816b0951050e0a181f3037d0c463e2831101c5086e10d807e8d3b151c2c8828681a327e44ff809a817b02f406885b48d370a9c04c469794f62a0404d46958b8605142c9466593262aec58243d7937a0f5c4d9465390562b2a31fc8e917b918ee63887f08c6f29245e645cb96fe172a31ac7f910ea2532319c1eb136118c6412881a8c5b30b4173460992c62922275cbcf088613aa303c653185619222fac523179513b62768bce8bcf2c844c6884f160d177644c88970129173e5cf8bb28853160c46384290b972e0c5ee45ad8716026a2c1c8d1191623222b6c98d160d157606186a28a431d8c5e6451f94e2026a28bc0a11112208c40d451182be16ba282c2f9010e038a27fc0a11046212c40d44d791de069a258c925125a2f72247c71d13da26ca245ca6914da026a244cc33115512164f08bca8907002c6cf4481977e25da07ccbbb0e4503b65b8875f1155011602280de81ab235446b88d911b6026c4fd89fd17b9033e28684f080fb363c6c68c0d1ac9002e06a80cf01f203b403e8d751aee35946a88d5d1a9a34fc6968d251802349a004c00b176e002223fc00b176a002223acba9001510f65cb800a88772e5400544299726002a20ecb8f0015101e59a800a880b2ccc00543f1955a002a003c987000d0fbe4c2800687b3260c003400392a2000a1ebc94f00050f564a5800a87a7211c00343cf908a001a1cdc843000d0e664208006872b20fc00343939076001a1c8c839000d0e3640b800287171e4c00343898f1e001a1b5c78d000d0d663c5800686af1e2400343538f0e001a1a8c785000d0d3e3c0800686931d04003433f8e7e001a19bc73d000d0c3639d800685e31ce400342d98e6e001a167c70700050b163828002852f1c040014005800e1bec002428d800e1bcc0024273800e1bc4002400180061bbc000426d80061bac00042458dba0022113c6d700110816365800883ff1a6c00441e58d2e00220e3c6330011068e3168008833f0e6c0024175873200120b9c395000905be1c9800482db0e44002416b871a00120b4c38b0009059e1c4800482830d64000413786ae0002099c353000103fe1a8800081fb0d3c00040f586920022079c33f001103460ba8004819305cc00240c782da0012062c16b000903060b48004817b059c00240bb826e000205cc1330001023e064800480f7031c0024079818a0012039c0c1000901c605e800480df02ec002406b81720012034c07b0001019e039800480cb01c4002406380d6001202dc0670009011e0328004807f018c002402f805e0002016c02d000100ae0158000805300a4000401d800a007400340178002005c001401580020054001401180020044001400f8002003c0014039979e1dec5e880391746016a01ccbd100b62b1c01c8bcd140e00fc0238bc505ee2db443383e680b700fc5e68bd1008e00e45038708807f2f34371803980722f445d18bc500722e840238bd1179a2db45e08bc300d22f3c1f582a915621f2c01f896100b605ec0a482f70c0a277447e830509ee07e4049810b06fa09fc2b68a630096128c25385190a4a2bfc26084870a0a182201fcbd111221ca454f806f0a1100e601c8bc500d200fc03c8bce807f2f3c0bd860513ba00fc17b83eb0d561acc02d8961050e13dc57f82ed06fa0d9c1ce81cd03a6107429085b080f301e45e283eb17a200e45638bc3008e01a45e086bd0d561acc1548ab116362f345b68a9f0e122e745068533065e0ecc15183ef179615bc0e383850a46024c2a8856d0756020c2d5819e80730bc45e78221043e30a45e28069055215440c682510c0a052401c8bf90dd901e60478bd1178a01e45e782f70c9d023e0348bcf12c203ca03ccbd1110201e47908e7b08762f146ff8be1159e03447f58069011e3f6c1198f5f179e17d480380f31bd6167443f88b3067623e44c08bf30fda39ec6b1843b178a37fc5f08acf0b3a37ac43f88b3067623e40348bc1178635e407e863f09023e744d68f17066e03d2079cbcd07b1023e03c8bcb131a3c845e88bc10da639ec21d8bc51bfe2f8456780d11eea3fac0348b6f15620de45e68f5f15221d7c5e783d91f3a21846f5808f0b3a21fc459833b11f226045f987ed0bea401c3e68513165e09b407980690c0a05ec2cc862b09ee2772079c4611cf6358c21d8bc51bfe2f845678deb10fe22cc19d88f91eea) (q (ReplayFast.packedGroup 6 0x78644e80af00ea2f3417c8b6316d22f2c0668bc30a4a141c277850b09fa05ec12883170f8a078433c8c4110b202fc30885b501e2073446788df084e2f7437987d70e0228c44db89b51642228215dcbc5179a19d45b68bc30a4a141c277850b09fa2f2c0bd8251062e0aec3b4833516461f1445142bb918e03c40bd8251062e149428584fd057619e46208859114f18443e542bb89fa142c0bd8251062e149433a879710b206c415d81e0914705242ca48a180861e220f0c4fd0a1614940bd8251062e1f1433a84db04fe1c3440b81e10c22078c2a88859036200c401982bf013122764668089118d033659780cc912f156c04a4885834e07ac3ff87690dd51c3612883170f8a205c2db855103be16ce01a80308a3f25ac2c8449596422c1223bc0350aa10d2e26d85250a1613f418b87c5102e16dc2a881df0ec50b1e28384ef058e1cdc1b5834a80af1a345e184db0a4a142c27e817b04a20c5c3e2827d102e0e1c2a8870d00ae1d8a0d8c7c517b616cc23b855c83472f344128bcb179e147c4128b85179e14642928499092a2f0c0d880f1044616bc2d9853b03462f142df88590b7e19d40d182f902f6094418b8bdb10ff180c1ee451f89e2147c5508bc28a3f21fc5e28bc316c62da42778b85179606c429e877501e2122c4668a6512e6310c04d838911c2218443389d3165e2cb45ee8bcb016e27a44f18aaf12e6147a43fcb8510eb088c29d47cb90c21f2a433c4ef09fa03340bd81eb04a21c041938bdd017e2162430c6790b7e16ca3f7c4691f4621043f78fe290b3142c5ed817b062e0942423c96b066d08ae115822d0125211617f817b05d1210e78a8e5905be39bc74181528feb0c5471a83671c8e041472e84571ce61174743825902ca118419e84671e3211a479787f510833fac119846d1fe23ffc185483990722c1a3e2c5bf0f8920fe31185af0266024c017802d020520ee7f18fdb156225a45654839968a2c2240ec81d079120ae59f8b08887f1a8426a84671f4611a4168843e8fef23543fb482597a22094324c67f0c9114e604d833512c614e2412c22317a1182653d86088ebf00ec04c45218a421d7c06f41239b1e363409181290131206e1e48094902f0e0c13e4815864e1874183460d8c1a204e2f885ee8ff7026c24587f992e629923fbc8db17b9020604083ca8feb3d147f18f591fae3db41688f810fe33e547d1414d9b6605346d847ef85a23f5a3f5c0550ec50b6618682d90dd51fa60d18bda8a6325944d9447b97861bac1b4872d0f4910fe2368fd7061614c21fdc19317890c2e23d83fb043210dc1858255087d1f2e2da87c58b7a2f6a3d9c8d901351ea65e784f1189213b23d3ce431cb114a638e85288f331d4c1b242c7834e026c4b282c68f2f16f430885b68f2b1c441904793963225a419bc9af066e26da0d7c2f5062e06ba3c7cbcd16f20d2a3c6c67f0d1a0dda377cb2f0ddd1e2e55d8101064a0c82215c5af094603c412d8582845f08bc21547898376304c0e04787834e239421343df92b225c41ef47858e2e0c8210dc44504350d7e0af868b06be1bdc37983870c4616ba3c0c35107120da23b2c95d07bd0f8e48c83e28e631d94398454f8a9a153a3b1c03502fa00c23acc38307a11d5e302814909f110d60e084f68867213c218cb21054510ae18f82ff02f60bba10dc0b1010e086a11bc84f046d109e0f588df034d024604882c104dd108e2df86790b710b967ee8fee82570b9409543ff87fe39520a8c1511c5d03ae0758e08884303ac701441f886a0ace21984310856058e213813b88460acc0b1813b0842105e20f840b882e0ffe20583ff02a30544098c13101d70b340754635925202d431a474b84a62a9a3a0c92d01962a3c5958b7717591cfe4a387a88e7b2aac3d3473b966225ea39ccb8b15bd1b165d38adc885f2e9c54243fd974e280a08ec6c5085d035e06b811c821f035c08742cd81ae0b32134c3fd04d11a867c38f9a88933d747b843f39e663d2a0b8c1711e390d9e7308e76862b38dc72543019c72393208dc11b1c4d058608d8e24801738940058e0e823b35fc08e40d78892035c6ab4117822e38320a7c1171c15046e08b800b1c2104460888df2822f0c0418a8161029e046c08b8dbc860304446fb42af822237d20b8cedf07e5056676d830082573b5c0b840dd99d6037208acce901b904460888159023604aa06ec115055e0d9c06e42ab91aa236446d88d701361b7415543199f123e2c35083188e6f2f345b6831c8e63027c3a6874a8da3027c3ab874a8c73032c5cc8bac80ff027c043807e8c632c842b642398cfe08e22e7c09f0f2e1b422e3c0a10c610d8604f80b100fd086e04f821a86b7029c1b0854706b50f5e05b8a77155d000e00183d6819b03342e7440f8c1e02fc2e3840f0c71129e03c806b094d1ca6037808f094d1c8e3ae80ad11ea29f43ca46498c922f42390c0b512991c3e05f8b368e1b276c5e544f189e22f3a383ca4317991c165228bcc8e0302dc55746fb93ca2f2a37bc9e317951bce4ef8bca82ef02bc0bb46f1817e18e20f3c1e7178901de0548076869b02d41a646ef819a2eca376c7ef17851bae3f48bc28dc31fac5e14307819a1b82096c8d70b05046e09683071b2e366403e8d791afe35a408d454f8a9e024a358c0cd0d621b82303ca7714fa2f72241cb0b1932) (ReplayFast.packedGroup 6 0x40c417c82fd203e20942838bcd015e1a345e5833909de15047af8f0b0a1613f47ba8e4f1e4235447e78e2b1f3a39ec0bd881504fe0ba40918317178635e43e28c7104fa205c1c38551090a027401489ef022a07143468dff069507166ff851f04b61dbc1f48101038a1cdc58481cd09890796197881c838b1f14591899d0c6e131c2648bdb09ee18443784057979e141c2778f5f179a142c27e81a3179620947ce805703e207945e7805703e2141c2778f5f179a142c27e81a3179620947ce8b8316fe1a340e28b3916762db45b482f9043e088433a84e5200e144c21682a3161a2f1440a819507720ba40e68bc3098a03c44688051066a0e244708515085107165e28bcf104a2f2c0d18057038a1a340f8850709de2f3428584fd102a0d3c412868d179e2f2c0d18057038a0b1c40a81f109de142c27e817b05f2087c110825109ca0c5c5e187c504fa205c1c385510df600a40d3876905a60c5c3e2817b179a03c43cb85b717b6074c3c48b211072021408688370e7a07841ab874d0eb611ea0f2c0cd0d2e2db45b48b6305f2087c1108675085a139431a900716da2dc433a82f9085a088c81882fd1fb638ec5b48bcb019a411429f833909de15047858f751c9e3c846a88fcf1c563d3c73d889d04b607945968bc51bfe14bc1f482cd119e0e6446f88e7073636cc18c8e651c2a053c0b08e210fe9079617c84ef178a227412d807516c62da45e580cd02f60ba419383171786079444e876f00ea2f2c06681330aa2027408083870df6109c4678831112d079625184ab03ca2f6c05f870101e2229a380c8cf11be109c5ee86f314f21c0231ac3350c6a2cb41eb88cd0ecb1da45e14635979e2f145e68b6316d22f2c0668bc30ed2233446383890716238443381eb07221bea234cc410b690f5e1c488e103d60f5c5ee439181e20e1c43042cd815e14fc2a08f0b01120e4c1c88e671c2a36cc0b0814f062a38841b38e35020a391c22b8e5d08ba39cc12c8e8702ca0cf478c8f2f1e8a3d647b68f810d42119c23488411fc63f5c1688fa31f2a13547c583191eae28c42618f41135e048c79580431e2a045416f81531d0639bc72c8e431c66387470382af02220b3406b8deb1aca18d46bd47018fae1c0234bc82510e914560f583d6898b1a3412d84a30a2a04cc2a8876f00521fbc3c4442d96422c8c0a4858f01fe1544017802903710d4e7c486971f150d3e111821f04420ee407883bb066a0a142c18353069e1c121ddcae115c60db21dcc6230b6e20fc18b87c485a72344142c38b06b21c120f0c669179a0a14382896b1502164411d855c838b2f144128bcf0a0e2f34057868d03e213bc7af850b09fa3e7440a81c504460be415c900700a2096c46084a309521454099811d0aa202745e1876f02020db4578881d112d071605788250d1a2f3c2838bcd04fe048c40a852f03e22f2c19c84ef0a823d7c785850b09fa3dd47278f211aa23f3c7158f9d1cf605ec17e822305f2087c11082512062139418b9007178635e43e2827d102e0e1c2a886fb013a00a44f781151bfe0d2c28f825b0ede12a40808737183607340f08b210fde20e2096c7650b8e0252028c221043e0be46ff8623015e1a3413f8123102a15047ba8d5100a2088c81882fd0a5e1a343e1853f17960ce47858e4f1e423f3c7158f4f1cf60b4c18b8d790f8a205c2db855101e2073401488d1025a384c08a87890732239c71d800b0a3e2c846d98e65062a14dc4d8814f01ae0d9c7ed871f1c420abc0828d651c6a381c22b84211c8e387422e82651cba38cc12c8e451ce60ee2028c251107e064407881c50aa22344099881711ce128c25687c5069a014409280988773396474384c4823b188c13f884502f60c5c3e285b7039a2f2c3c481e1005200ec4f780fb085a0ae408e83bb07711fbe2ad832e8e6f1f143468bcd0f2e16dc5ed81d3098e1e2431b8b2112b61c3619788388a3f40c403a87c316fe2e0c29f8bcb0672393c7908e2b1e9e2344096839911ce0e6c2138e3b1b66399470a8b99029e058406b84f51c420c541578fdb1c6a0d9c7038e47020a387472e84571c6639cc22e8e431d0e096472c84c582ca39bc19e8e831e32054c79782df1e8a3c547ac8f2b1eda3d047c08f5708f31a8426a84670fdd0d2e08a8bcf09fa142c2838bcd0f8a02bc13f81230a5e1f0c29f85411ebe3c2c7e78f9d1e9e03c4044839507260e443cb85b71cce38546d98bdb03a6002c0a780d70cd21e2471082af164238d470383011c3a0d9c71981051c92115c72e845d1ce609647438165067a3c647978f451eb23db47c086a108ce0d2c2778bcd049209042ae84c70e6e147c31b434b9c76390c72c8e6f1d06054c16f8f151e563d047ab84d505773e8c1688fd708d620ec42041e18f1200ec04c84c517b617fc3784057979e068c7ba882503c22f3c5e2868d00ae188c1a5884483c321d415d8bc5104a3d3c5e78bcd16e22db471d8bcb09b6149428383391ebe142c27e8f211f3a07843118dff02f614bc111903105fa3f6c822853f0a823c2c7278fcf1c5639ec128870d062e19e462084790f8a2f6c2da8f8901e207344678e130732239c0058db31cca0c540a783671c42041471a84571c8e117472e82591ce61184743846702ca11a419e8f191e5e3d147ac8f6d1f023e547d182d11fae3f8c4208813200d))) (q (q (ReplayFast.packedGroup 6 0xd4c0708d65047a3d7c73282591ce61184743846702ca0cf478c8f2f1e8a3d647b68f811f2a3e8c1688fd708d621047f18fe51fb63f5429b82570dba3e844048f911b1e3df42108f691c3e3d5c7198f411c86210c79544c781e2160a1ccc84502f60c5c242802901260e62213c6c510690eee0a4810e87272494455410f84fe12140878029037e024c30187c5102d043e5e581cd03a613dc2d780ad070e069c37d40d78ede231a03ec0d700fa043a103ce131c2a07340e98207050e16da15dc0430e3e037a15ccdff029e2f142ce8e20825b2f0c4e28884822b215c42e885f0a4e03760d381eb0ffe23843904057822a010c06e402f904a21d45e680af178a20943468051057609fc0918bcf0f522f2c19c852f05f23a3c2788bc30a7a3dd46ff8d790a4a14647278f2109da3eac6a88fcf1c563e747a78e7b0a7e088c30d903107760ae40a79007023600bc5e2868d179e13c42928519102e05ec5e282f905d20c5c1c9402f8aa2027401783a900520ba47858115062e035c2428427055e38ec70383151c4638d47238e5d08a2041422b845d0a2a38747198e431cb239d47438165067a3c647978f451eb2117c02b853f11ce0f4c73284c70ad5015e02b853f0a5e14f47ba8fcf1e9e399c2b5868d1562131c1ca8c6111a209f43b78387025915ae7378fdb1d06147e23c81531eae0b7c7a085a68a2b384c43b8e1488f31f0c23c44c7956225a432944799ede3e0423c42bb979e014427682bb07370ea41d285508577131c5e282f9179e209402887a9179605ec174831709e22f0c6bc85250a323c842768f9d05762f1434684f1179e149428c8399902e0e4e1c987c48577154401483b7179a401c08a80af178a1a3429e8f75067205ec785827f02460be417483170a5e1f0c7478dff1c9e3eac6a88fcf1c563d3c73d853f0446186c818814f01ae046c1578e071c4638d418084271c76391c72e8451020a115c22e84851642015c473839907360f4c7328e151ce638747438e3302ca390c19e8e591e3239bc7978e831e8a054c7ac82df08be3c547958f411eae3dbc7c086a109aa119c15d44c7979e209402884ed09e214642928bc505f21a340bd82e9062e131c01483b7046a2c843c48b23039a074c0dc85b70afe0f743e244c78aa21a345e284f1179e149428c84ed076a205c11a87c5164619b41ee44c582f60d3a02bcbc507261a3402b856b065e1dbc2e7858301be03c4125823d0f2e06c2242c789029207340e981b90b6e11ee30187c4884f1a3412088d7049e092412680df084e1e240dc81f9039a180c0d84427905203b649580ec872719b443f406381c6037c394806301310e465808afb06d90d5e071806301bd0d3e04c84f7069700ec3c44051850a085c0284319812603fc2c742fd91d6026a169c08d050d0b3659188a2858f023415b832280a30144142c2f902650786346867f0a7502fe72c858080a301445e7852303e20ec41d6855080a32f3c28384ef179a142c27e8825017e2db433a805102922f144228327062e1f142ca85911646211a08ec82b160d02fe5e58bcf0a0e2f3428584fd104a02fc5e2862300a227b429482ff108a05ec1f38327062e2f0c3e2872b023a2f3c27e850b178a0c9c18b87c502f60bfc311850709de1a3402b88170b6e1bdc0e682530f1207c40218029136203ec1dd411d8a76190440b85b701f6073408e41c585f20f9a08ec0350f1102fe5e7882500a2047429d82230cfe02fa028c2f900a204ce1f38bc4823b2f2c4f6850b09fa2f145e58845064e0c5c5e180570e56121205fc6610ca901d64f6852880af1f141c3868d04f901465e7850709de2f340d18bcb104a3d3c02b825303e201440998b6d16d22d8c11182f9043e088433a9031085a02fc5e7825303e213948038bcd16e20bf45b68fdb1c762d8c5b490451796141c19c84ef1ebe3dd47278f211aa23f3c7158f9d1cf6227412d8075165e2cb45e28dff0a5e0fa416688cf11be071203ad00716e20bf45b68fdb1c762d8c5b484ef1aa239ec5e1889d04b601d482282531c9e2f2c7158aa3153a37fc08e901f17960ce47ba8f21072a0e4c1f482cd13d61c3a08ec8cf11be0e6c1e98427023902fe19a80bf0eca2cb459788cd11c207165ee8a9d178502fe5e78bc5179a0be45b18b6909fa2f2c0bd82e917860c9c6388aa3153a1da446688c711c22f740f580bf090a0e4442c413380a21a5a08ec70f17b901465e7805704a607c428384ef1ebe2f3428584fd03462f2c4128f9d16fe1a3408e8b3916762db45b482f9043e088433a84e5085a401c58682a313862f140ca89b1102a0ee4174804301e207345e1878902661314028858311c20cd2099ca9d15462f745968b1516190476412868d179e015c12981f10a0e13bc5e6850b09fa068c5e5811d02662f1440a834e82672f3c41281a300ae047412981f1178a2f2c163868d04a613bc5e6850b09fa05ec40a82f9043e088412884e5062e2f0c3e28c7104fa205c1c385510ad6121401481a7050a1da42c180f10f2e16dc5ed81d30cd207843c4842d0e9a1c3208ec8250d1a2f3c12981f10a0e13bc7af8bcd0a1613f45e58f9d015e07144e88bc50ad6205411182f9043e088415c83b9200e03c4028825b07d2128c0998551023a02745e1876f0202079404a41c5978a087c5e7825303e2088427290070446) (ReplayFast.packedGroup 6 0x53a23dc61b022103ae02b861b01d5045e30d81168277186c30c805702750ffe30d805707fd102e30d805708150ace02b86190c360aca0b1c0570c3618640b18f528843015c30d842082a3186c02b81508263186c02b813080fb186c02b807c862b046c18a430182360c0223cc4fd01c511ae3ce879f0201119e2838356833306640cd809281cb03945f780e288bf1c1c647870488af0104184875688a3141c01b80de887f39941608e66885b1e34448442781c22ff407243d58292010430281c287773c8c5e58f451e8e0d1e1a38f2b0c5d035e49e888f01ad0ee61928b02874f262c4c7809487331b0c35c829884030be435c83e682c32f3c1d381358a0e080208dc61b02c204d40a7811a86a30bfc01a80de867b0e14178c6150b5d0b7e01a85f705a305240dc42cd830e16ca15cc6230c2e2c1a0cac193032a2c12132c4a70e52039a12bc6230c2e2c32127c3850a4612b2124c36905e20c6a103cc750c6d01260198049006106c60f181df0b6d068e58c82cc819b2e0c0664171964626c20a9cb1d0c71022e4d8808b135d029614381dc81030294040414d8cee195c32a412d90021ffc5ee412b979e0ebc32c411d834e14c404d40c98b5e16dc1be80c9013104560d38538821f3d5c7b78f81087d043634086548147028c04040dd8be22f6a005c2f9001501461a883890dd500be249827c801704cc10b8bc5179e0144276839b005e2f3c02884f10a4a14643d48bcb04a613b44128f4f01ba14bc086852f0f522f2c19c8f0b1c9e35e45e18e8f1e4213b47d580571aa23f3c715853d0b523dd4095851500162f32086c10d179a2c845e780510f522f2c3e18dff165a2cbc0178e4f09e235e45e18e8f1e42094c27688251f9e38ac7ce8f4f1cf62dc45b48b631c7604b4111821f0442186c29385292062139415c814f0576068c8038e35023608f47ba83011c8e399472e8367020a095a086cbcd108a0c5c0bd8b2f16da2da45b1812d0cea087c1108149085a149c1cc80430cf21e240dc81f9049103760178bcf00a213b44128f4f01ba2f3c41280510f522f2c017901f06723c2c72784f11af22f0c29285191d1e3c842768fab00ae35447e78e2b1f3a39ec29e8f75021a1454111821f0442186c81884e500fa058480382af1bfe0ae47038e351c3a0c047198e491cba114408285a91ce63a1c0b2817108ba06c45e6410d82f60ba418b810d005219d40a4855101fe2f345b6858f0b2211ea086c78903a607340a481b90c061f2c248848481bb04345908115179a20945e7805109e2094c3d48bcb019a2c840178bc309da2da45b1821f0442139408e886310b60374293410d8f5213c42768fab021e38ec5e68bcb06723c847858e7b1d1e38ac2ce814d1bd6044408b8e211c6a015c5e78d791aa201f424d8e1d1c6639240b083011c9e397422881051c86396473a8e8702ca05c422e821f044213948038223206205ec17483170a4a14647ce853f16da0cf47ed8f191e5e3d147ac845f021a3a0c0a982df1e2a3cac7a08f57203e094c7e783bb040e11e2124c60317b5056607888ce801737fc0058f9d179e39ec29f8b6d16e23f6c71d8223043e088430d83152062139403e82b906ce401c1578e35020a381c72384571c3a397422e8e331ce6390c7438e5902ca39bc19e8e831e32054c79782df1e8a3c547ac8f2b08be11e47a08f56825714bc6ff8bcf1af23a3c3d48f21179613b47d580571aa23f3c7ce8e7b1bd605342ce811100fa0ae408781611c0e123471a8e3b062a38741328e470446087c11083671c6639142578e5d206213940828e591ce212d473990071d063a1c0a9816502b204ac0b88f191e2a117479586e51e823d647ab845f08f23f6c5b68bcc81bb069c06e81eb0ed20f54466420789323dd2086ce4f1ce212bc086826483630ce47858f4f0a7e2db45b8833d1fb638ec78c8e431e5e39647a28e6f1eb23a0c22f851e822b2ce459d8b0d076a0edc2a8410f96e22f32017cbc5179e0144276839b005d04366ff848c8197074c3c4402f979e014427885250a3213b40178b1916422c8c422817b062e10b40a486690cda06fc0fc8bda805f393c5e7805109e235e45e185250a323a3c3d48f211796094c2768057104a35447e78e2b1f3a3d3c73d8223043e088430d90310a76139403e8b8517062dfc80382af1eea045c3e1852f0d1a046c6ff802f057238d4180810d165a0e640658253049a0aec5e68527025a24b45478638819738ec7238e5d08a204140878bc3034e04b44e2876901961bac1dc8389098d043e12b8bcc821b094c111853b0d1a401c5bf8b830442087c73d817b046a0ba418b810d1796094c120824f0492093408782bb179a149c0d389eb13d21b5c3b4875d0b0603c43cb81b1019604541c98bdc821b38ec1dd8bcd1d1e38ac30d82b91c6a391c157811702360c047278e5d08a204146ff8e0717960ce47858f211f5614fc22b845d10c614fc425853b0d1a14bc5c28f7516fe2e0c81883391e16393c7e78e2b1e9e149c0d389e713d602b43b4855f040e39cc70e8e871c660594721833d1cb23c647378f2f1d063d140a98f5905be117c78a8f2b1e823d5c23c8fdb156225a427a823117321b7408a88e11596160c630810d084e2b6212bc61b00ae354403e82af1c0e0ce47858e8f1f5614fc22b845d0a4e14a4021871f0576)) (q (ReplayFast.packedGroup 6 0x3f6c8188f9d200e14bc19d466f8afe13f4169433b9cf637ac23d811706021f7434b87db1c92114c3d68687178a37fc30f859d091a2f2c79087e70672391422e833b1d0e1ebc37f8f2f1e8a18a43f986890fbe3d047958f150ce63a0c3e986ac84872aec101824302010fe633783f88b03155c28085810b19167e30f8bc48617167c18586750b211a662d0859f0b86067a0ffc44b03fe2c322facf951ed21b9c7be83f70d220fd22d1c6a90a0513ae45c88c50dbd13261cd887c848b17d4275416389921a62079c6050292164c2d185a10b1e19b434a86a9055215442d282f705da197c36487e9048a067c079851902c51fa6154810b0fcb154409e458d8a02166c34786750b1916962d2859f0f950a8605582a08fb302341374135874204d23e1cd8f1b1a048c53d80af0e191efe23d81170fba392419d87b39c8a14bc3b9c48d0fcd041672281048cb319645e7476b808601044d747619612320c586473189061d4458343f988962c34591858e86ab0fe41aa46d59e2e3caa35fcf410fbe3da2351cf2b021d1a267ba8f6f0871195e00d8021057a083c73787e71c8a39620cfc4ad0f22067a21ccf810d42135436d86e708da1abc7f88fff087118ee3368bda83ff2c8c0ff42d3884e00ec16980e48c6b1b9404a872d0641186e3d0873089af1a8c26b46198a160f72305c50b17b5134628c860a85672f445b8863480af015c1598f75068613422f2c8650129130e44787730da90f3612983e882ef3e247c5859909860d4a09ec13d079903de22180f682af055c0bb414b829606fa179c2f30bc30c5c17444858cae196c5ed44378cea2db42c7441f8ec21f0c21b42198f8608621fac7c30d121212098c7bf1aa204c202bc7611aa21efc3b583f50c32015c30d841f1f3d04163b087c3020912663e18498821f1d843e1810e8bbf1f0c24240eb9aa203aa1ffcd510f7e0ffa159c7610f7e35443b582b28843354421043158f7e0c5208dc7bf02361f922eac5df0bb2178c2f285e10baa2f121b4c63b06d1135e35f84d703d5132e46b87b2827f04fc1e641ff829219842c741638b261fa42c781ff0b2504ee3df87611aa204ec26587c702c5105e28085d488171efc6a88e3b081612cc20b87d88feb2c6c4278b048f2b1c9c3ca47f196462c120dcc60503710f8e02e83c080cb24f443d83e2808f011c03281ee8fdf023c03386c686031efc71a83008faf06045e244ed979e141c27647cb8b2e305c2c9479f80ca02623b3c6c30d720dc23b2cbcf07b6312c278475b9b1e3634405880917b91b163288bcc8d77391472c89088d3f17dc451467d812e1c1a305c4fd03d1112601a869e861707841014259808601044da41658d0a0c1a0aec14b037104e60ae8138820b1dac2298e5f020a39cc3438e8708ba059412c86ff08c23cbc36d8f4508da3d64362830a82771dac09d41638ed6058a1bac37507a110de78a8f31077611647ac84491eda11847c086db1f2a11b437386bb06150eee79883ba84ab051c2e1859484333da47c186a10db611b433e82190c16095421b867b1ffe3fc435786e71f2a135438ec3431ee9129e174862d094d0f660d383350e3a149a1b5c36b146628b41ec475196462b04280858e85e33cdc4f98f3881830bc430a80c10b711d36297848c8e7b03c427f47379112222c04a40d19e6e034479c4117822e1d9a395c4d910351c36401880701351c164f7841117951c06021830903811bee02d803f807e0702378c50b09fa2f6a372c7a10f46025236ac75106c91b3e35e819305dd1b167b68fff1f023fc434dcf950dce1aba34bcdeb0936387470f859d1bfa1232349c2ff0c5b18b417446818cd61c6233bc2f905cd19be33a868e857b399415e8e668ccf19d413846538f421e8c080452f9af201f66a8807c87af23a41eb40258b2606fc0dc8025050d143e3498666829f053c7104117822e388a234cfa50cdd0bae17c855105d50f5635e82f90326143a165c6c30595078e18483d48363077c0f18469036108be35c822e88bf256c5e6429d9ff23fec14e852e86c3117c5e6422d845a11141b046419106208c42483c889370abc24d408b9642022a31ccb7106dd18d6443836c8c5f2db45e846238322188602a80308be304041bb4419940e2f4220ac04301cd054620a841917b504c609881510da9046604681188ba324f448845b7803e006c09145b39f021fc433744199e6e106479c44159e723cdc20a86ce8b0726342c0cb231619061e0c18187012515fe3e28121024e0a1a2b5c6170b6a310428f4541919631dc46743bb8dca0eea29fc03b03ee070a29dc2a50d3514e67328e67068223b45ee40dd8be60372298c031012514be2e88bda83770bfc0dd451f8c2e16da28ac93d118d131e4438b7116bd130e05484c3013112d61848270807b00f404c44a7865a233a1ecc9b7066e0f6404d421581be01cc070420f9c2638541078215013103160dc80c5037509d65e186e118ee1bb2063c271018e09d20cfc19f013112667f5846d0cfa08642428ff11ffe19ec21b8255174a182a249c07b00e609ba086c661021912463d1884d0e5a1e12165c6b909e9081e5e682070e0d043e16585410c423d1c7ac8f41021d044630d8dff178a37ac2ce81111c0e3872242c2cb10810c2e165830a84d30b2c13442af8c360aba20bc61b00ae105c742414f8c36) (ReplayFast.packedGroup 6 0x8cc7ed8617200e393c72e90311f3a16746ff8d791c0e01f446e81c10efa18a447c8feb113e1bfc78a83bb1e5625bc469896d04323d7a16dcbc505b62f1430f8bcb131a2f141108225179e05ec5e183eb108a1d5406580350b47140c085800a886f052417b8bd1178a05ec30288a903a617541768033044a08842fd85a3086d0e465e886e311022dc41c8803283fb2f2c78583391e2a3d144b781fc8d331dac0734697809a128a34ac4fd0f891a26548871504611a1e28386fc8bbf1de4163815089a73f6c78a8f2b11a625b423186db0bbe1abc3738f951f06134a168c30905a11a062a886768ce7084c05488188c3319b430c434b904e22f41a541858ede0c6a09ec185027905760ae83c88cdf21ec26588aa891b01f42464661889a113c0ed46498886192220fc41f1ed117d67978f4512de11842fa465b8082141c06f45f59e56259c4698f810be9195e26786808c87039c07080970f1d10e64b684388c7b0e1c13e44c38f3a130a22ac2f70d720b9a122c245179d05865e786bd02c1109622a8424829f053c3ee4117822e1f72216c5bf085916362c68bd089a313445e7462d807604a407343d5842e0f52180c6a5060112464c7849089030e1c24046298d761f4a28ac3250f6e2c1a0ffcd8f1b1a07fc09143d18eea14521b9c37307a1092649e824882f305f40bc80928b3721ec488459791e2026a2c6cb9916d20dc22c1c61f179626341928635134a0ae20dec1bf17de06f2088c1110fb51606021852689e3200c3b4872289672f4408082c8893b14042a282c8883f3c5449a440b8716292a1fccbd104861a3a09dcbc51bfe167409d4135826a2f3a1b5c2ff02f609fc1a7434d80b21292189c51917b50c2e2cb8c130b210c06301865b0a160c4c1ee42d392c6279c4da42c997a22e8c159424b8d861ae41b68b7117a109164c683b30489032e0bd82c90195084626588ce83ff02cc38641db830e0b9a034c06901bd07066f58bc51bfe16743b9410585fe06e2019c03312062e8c4838149042224c41138105179e2f14308861f0c3a2f2c4c682b91646164c2d285a10382240c0198557020a2e8c5e2848307f10706184842d02f205f40ed8c1f021606dc01d8699050e14643948bdb056e0d32087c98d076619645e541058066240c5d18907029208440ff82331fb622447ba8deb08f6045c3ee83010aae401c3eb8855178a37fc088861f0b3a1f6c5e58f211c92263419c8453020a2b9c0808feb179e14bc3df848d08aa1f9c72284571e161a1c22e8bc30ca61dbc27981c11f3a1e642218e3b20623d7c24e87ed124e3a243d786ff1e5e3d1408786291e563db478a8f810ce61a8436d84990e861abc72786e7095e3e542598f8b0b520daa0e0c0331206241c0ff8ba3029208443eb8bc502221f6c30f8bcb0aae2634082885502022f3c6f5859d1bfe1efc448852f091a1f9c125847b022e0c043ee8e4908a6115422b8f0b0d0e35947228feb15ce24f4329876f09e61e6471d849d124e3a243d786ff178a187c5e5898d0c3a18446ff8227029224c48038d790382094c28c831b17b61d3c02e831703dd07067ce84571e160c2430e859d044e052449882331fb63dd46f584f11ebe2a4c27e874f0e0207044d7803b01a628cc34c8d8d1f16164420586610ce640c420f424b80662f1448188550aae2e8c48381490422187c5e5898d020a0c2a113c1490c0619b42c742118aae14042a2858d0b061dc20ffc0331206241c0a48ba30aae089c5e78bc50c3e2f2c4c681ff020a0b4c15c8731164619b433485930b4a1a542d085c107f20c24216817902fa307c0858211036e092c01d806309ba1a62216c309029206fc182866f0e9d0fe630f8bcb08d62f0c4c6880d04850b4e6f5803310aa240c2ab8ba3120e05245e2861f179626340ff810515760c942ce8dff02221f6c3df82d30fae3c8460d8bcf044e0fe419c8deb08f6045c18087dd1c92114c22a8309029206e4785868708ba35942ce88910a5e12343f38e45013e3fac1198fdb1746401c5e18d790ca61dbc37a8f9d0da238ec24e842d2062249c74487af0dfe3cbc7a286290fe61a243ef8f411e563c54339840b0b6e0094301830902920b8409e82710cd215d440b809306a200d427e874f0f1110b6321863d04e10fe642a830b84862f0a169cba3085a2aec18541ff8a8a1602082c1ff07f103ce27b874f0a321e42019c2d3179e03cc17b82e704a20cb410f82250066167c5e5898d0016042c01a810483fb2f2c79083390d4506e602081b881ef2f4433f80f680670bdc07981fd17a21ab473d859b1ff240c47ed85470c5a1d141288dff1c9e167c5e58f21067200cc01481058f12074c5e240339f3a0bdc0a488fd1e163fac7ba8deb08f6045c3ee8301200e3d7c019852f0d2e123432b87db178a02bc2d48e490b3a0412019c0330df600c2082c8270fce041232bcfeb1eea37ac23d81170fba0c048038697091a1f6c72484531cba1eb43be86871d0e11743d787ed0dfe3cbc7a2810f0c523cac7b68f151f0219cc3508e830db6195c24c81770d351ab617b814905ce0884354c5670892140a079c0f305a705ec5e242118b8216840858149044e0b4c3ac8093010e0204031828709fa00ec10881b685a7089c27184e705a61a6419dc1250afd03ce5e786b90d861c240a489050b0203cc7858feb0466))))) (q (q (q (ReplayFast.packedGroup 6 0x1fd450786410f6d08c60b0888112d22ca41048bcf0e2604ac5e58509076a21f428682310e2e13645e245098412142428f8199178a136404e868089b325a45948a0f105e2dbc32884d91596150c2e2873d0ad5147e10485090b4a2f12284cbc304121c4c0958bcb1562283c5068509110e20bc5b78b2912d21244565872b0a861714078856b1789145e38b851e89cb1db45368a64877700dc1dd420184460802242c0970d8a0d921eec8910ba10c0e18183dc873f055404c413f876e0ed409f84e483872cb459787f681f703ec5e6414d82022f4207dc20912ae242c48780fb179e2f0c3d184470386327c32986510f060284272854304fe0bfc2fb81890292088429f8081024d03ee5e785f7031208244ab85430c2e242c486890f075e0ed41db81c317962f0c3d086530f1a0bfc1cf82c9088603ec180814d0caa03cc1778317064e12143e2874f0f2e16e4078838702960e9c372439f85fe17dc0c4877b0292154428e87090a7e014c2f9413f82b604fa0e1cbd10aaa1adc1da83b701f60e7a09fc0930a9e04fa0a2c1f3028a070a0a5c3c90a2e052a052c5430149081e3838207012e037a2adc18702250e9e1d3855a8c8b0894322443785f210da322c64506ed0ab65e88ab10559152e078815f118d0f865e8854b0d6e0f82330cba30202125207bcbd10aaa1ad407b43078a4a0c1a324c14503e606f212acbd10ca20aca0a3c2551876051a319c5570c2a1d220a7c14f1c26045c23d8deb184a38521c8c5c515b503e602180f8843b22441c8410d843a0432314c3250c51079613681e4877700443194005800a0eea2eacc570cc111fe23f85d481e703cc5e7439f8c922f421adc39f06b50efe59583be88b311645e1466f87621faa077c0ef1f1119ae010801b041d197e10a84f68a23155c34585108cb7010c06f46598d1609fa2ddc5bb17a111a638c84688aff0c9404a87b70dca1e12152c2a507c903be7c580ee8357013c0d5433b8afe0cec08f828683cb20c40f2403f89ee026401f81aa8c9714344d741c185f2070230cc3870b61016e0f6805b020506de184814905a2307c0db41e7983e079a1adc38106b51256427849481830e14060412781320a1c093459b80a613da06ac1f303ee13dc1be861880f3166c4fa80d480d701e403584a88c73023c03784a88c6706343104157850e026429d81568c530a2c31a442d8cd210b230cc19f04f917ee04384b48beb14944d545f38a860a1c34f45d591c21e1a2ddc89106ed03163c480c50f3d169611081c485bf0c2416f45a1857a07fa2cdc7f713ee035228fcb2910650156291804f00aa042c0cf4147828e170c2c84515850e1f2a26ac08701cd0c3e2f986a7061e186225ac1490969099e20d85ba82d3099c0b4839689a7263431944c3927a166a253c3090cb511e63f68460877f24841df445b945628c42e444598dda31fc375445582b6042a1dfca8f077d10e65e888870c710efe5cd8b69077d10b60c7826e880315740c7412782aa147a03bc12700ed05b60b3816d08010fce389865885e33c845e5845d07e63cdc79c82f11e5e27c437f8213111902160428abe87eb23fc47d8b0287770a34416866e8723283c39742278eea2332079c4fd0a321d92042c557010a2f145e882db1746089c5078a0d064a187c5e580f31646263415c40f3978a155c0428bd105b6089c3898a07141e28345e781490c3e2f2c30e83251746155c184898d0906241c3988501157a1694334866d0b2609fc2d080f3036e010c31a8bc2844f155c0428bd1174622445e280330e12187c30e86e30bf6192c5e586750a022aec55e814906161d441138bcf0b8617044c687310a2a06042618309069e124c046826f056e11e43e242db8c2e2f120e0c5510d9d02160e0894303822f1430b861f17961874042817b17a2263411a8b23163205245e786c30d56120c2808abd0b262f0c21689890ca2090a0e0cbc503820bdc11183e683832f142ce8deb0a5e126c46e8e4f08f6045c7248e5d0efa046c2298e7b11f2109417b8617200e187c7908bcb010a05ec5e890311f3a070416d8bce83833c2c4c683390dfe08d422d8f2f16462c647a2814312de052432f81c10c52227c41384d285b7129c5e241fd8032004c00e834e810b2f140bd8bcf010a088c22a4085978a185c803861f1e422f2c2ce8deb08f62f4416d8dff1c0e237472781171c9239743be811b08a639ec47c8425140e3dd48188f9d179e08cc21c8bc50c2e401c30f8f2117960bdc2ce8deb08f62f4416d8dff1c0e237472781171c9239743be811b08a639ec47c8425140e3dd48188f9d179e05ec5a68b47173e2e6457e8ae90d8614bc0e08629113e1c0c7978459010a052417b82a911fa1d12042cf0b06723c547a28f2b12de234c4b68f810d42135437383f703fa25a41fa866b10f228141c889af0f2626dc14b89eb13d2279c3288539010a1eec25783bb1c7507f630f82330c2e401c7ed8feb03f910e62538f0b131a0ce437f845b1e5e3d144b787cd1fb63fac21c88d31e563c5444f8629038214ba253c14905ee05ec15488a911fa074c21bc55105d90eee26584a6872328647af8f8b0be90b6e5e88bcf178a05ec30b803305b62db438485fb0d86089408942db979e0b6c3618deb08f6045c08d83911c76391c2298e7b086e3c2c3f18bc50c3e3c845e5833908ba) (q (ReplayFast.packedGroup 6 0x1d3203bc4f700ee026210ccf5f179a3fac10c410382062f12258cbc301be03a43cd87fd06d112be2fd8092841f1eec10788ae895323e443844a78e9a22ba24dc5951876164203ec07d12be0c566ff848c85ef0c5417b443b877611d4229820d087503ae21a80ea891f1c0c54b44858dfe3cc2240ce5d1ce9053e0a78e4688ff053c724411b829e046a08bc1171c8d11d608b8e488777045c08d4131826212ba1d3c1311c890abe297849a843b14bc157407d80fa126a0a5c889029500fe01f8bc4825305ec094406180c2121209fc17f027d061e506821c820f306c5e5810702b6154a09cc1870271000600083a687470e8c1dd41e580020792205c3b308150da61b48bc2889f1dbc44784f2889b14043224009801211fa125c651049510f65d1865307b904be0f1812f09ed0bde22982f6887723e44c042f785ee260221ac07d055d08de5d18ab1046d10be3998d64828b18140a2441d839a077220bcd8f10163632205c5570bc608d2203c4ef01c510163438bce87a7007c00982f90a76023410b832284932f0c3728248872b0e541e988d0862321ec489831081ef0ed41db85ed080a2e8c07b44058aa2079a1c7c68d0cfe0e3a1fec8d312921f1c25c43f1810e129a09cc22b0272024a0f3c6bd0ced06be0d7831706da1b0c174408b9522022a081c1e702050fbe2a8807e844f2e1411343d182fe17dc20b43cf8126027c04381010a3a12d217bca2911f1076e17b81da87272f3c28687a88717008c04c4375833e16e2103c309103200ec103437393d627a423f863f0f0d081e732843f047610d20c2cbc30dca061404a40c9979a18dc549820680b7016c06481ec86c3142c34a40c581c20854062434997a22e8c2dd408b8e3e022a19fc023033d0c76038805909510c4649b891085d701741d983850a46187c4e78396859722441bc42918d1a03c414880d685932e8c5e842ab97461f3a14dc5010bb61fc2149c67500a509d65e58f230ef211720dcc149037106ae5e281f70355091644883d0846307cc3c441bb8eb215f440b416386ba0dca0a9c35d06e904ce3ac8577102d04a604c84f7007606ea08ec30902861d7c0dd410d978a0e0c288407985ee13e2003c88116de2ac40678007179e0b2c03c8afd048a0db203cc82f019e2dbc5588007132626544c68bcb00f20e3c086872b01e21422086c753019e0ecc5e782cb0f1e21f203ccbcf019e0b2c122400796de033c0868a93151e2a24003810d15122a3c5498b6f019e146c14d8969105e2ac456589a3080e04742478349067e2f2c03c8bcf1562033c5b78129105e24943908873065a213c3eb82cb04a104a65ee841d16be0e3c5d186c30f52113c22686470ab504764b4882f1596101c4d183ef179e2a3c549811d025220bc3ae88ab124a181c1b0412981362b441e786dd124a22ac43980970ea60c2442787d701be0cbc01a80a705961d12003c5270a5204a45b780cf053625a44178ab1159610f41e9813307a625a40678b6f11e2026c00382f90cfa0aea099cbdd159a026c3ae838b06c104a60218bcf105e0be41658521057622ac12689190265047620383ef087a0f4c2cb86dc821b2dbc067851b053625a44178ab115961e4c41985c906620fbc08683d301361d74205410d92d22dbc4178ab11596033c08e80970086043409483f1055504a617c82ba821b2dbc0a98969105e2ac456583ef019e04743ae809b15a2101c5ee875305f2190c29082ab019e25a45b7882f15622b2c1f7809b072a13fc1498bcf05960be40948a5114a62d7c1c788cb1746088c2a285d5021904a65b78ab1105e25a456583ef01360e5427f80cf05262f3c0948a4f1376120439d8aa90e9504a649282cb05f2025405383cf15a2101c3bd82c9062226f44df827502c604a45e18721065a1d5417582310ec208d40c582e884eb2a0c543873f0f4a2f0c40482748623026c057848112f20ff42178a010fde2a0a155c31d179d0a6e5588b9f16be2e0a0a9c74108ea054a118c197178904762038a4b115610ec1f884b0819f20bc5b78a0f0e2628345e7823115622c6c197851f0da614cc5848b4d0d862e7c26c8969159610140678231141a283c1978ab11636147c5848b6f105e13644b48acb080a14cc5cf86d3091e047426b82aa823b08c45068a0f065e2ac458d851f16122f145b7882f12d22b2c2028bcf0a662e7c5a686d305f2193c08e875d11560934492860705362a4c18886dd09e22f0a14dc9690d9504765e78a0d0462283c558851f0a660cbc58d8b09178a2d345b782f90c9e13644b4848f105e2b2c2028b9f053625a4247882f15262884455824d124a0aec36e8ad102390a6e08a833109d9033e5e58523019e1e4c2e4833107de1cac1ca809b0eba0a6c2a783930c0d13b61ca872a89b31c4c11884d90a3e28345078ab10a662f3c36184ed07520e945e28551038915560ad81dc8a9f2b2c36580070b59147e506851f0e6e265228fcbcf0e26147c361810e8a3f0ecc5068a0f04620cbc58d8ab116160a8c2ab8bcb0a9e147c0788713140e2f3c2918ab107e60e6434688b511760e1421585610b61153e5068a0f065e2ac42e387b68a3f08c458d8a0d141e0cbc55882a301e22f145e5868b0e8d136626c80f1179e08c45d18ab1046e2f2c29187f50766221c38981f1073214263468747178913661188ba31562) (ReplayFast.packedGroup 6 0x1b941e4881f131a144c2418b1d0aae04b40d3835f0dee316c30c415d813a05f401a815d0ca1052e5e5814b02b224f45e78b71000202d44438ba3157a2aec329828b064a2444188822f123a13ac21c831b153a172c5968b13160d052e0008ba305662f3c1174103931a029c08683b8818b15242aa4001818a00045e68b71109e24644438ba31786019421e8bcf0f4612543c18b9d0a4607c43a3873d049503165c88001018a2f3c5e180b5179a0bfc0bd866f070a187c4438b7102b2040c0a58501157a2aec3298101084616ac1928995064209640c080430d0a1e2411c82148297221c3378b710206056417f817b03fa148c1c2861f174613cc3c185f91446128c3a3828701e20554108827d0fa213141b6804d00be28341d583c1064a0ecc0e781df05361e24177814b00860864125423983f207d437842198dca0c820c0c5ab05fe05ec0fe893d050e0dac0ee868d052206043ca80948423151411c40c580022f3c3378bc3127a0bfc0bd83850c3e02d44438bcd16e205644c68abf018a140455d865302021e2c21185ab064a1e54021878903f207d408182590d1a1a140c086f1042906062d582ff02f607f414384c503ba02cc07882108207111c08581e102b61d1a062c98d178605645b880010a4624f417f8385016a221c5d18b9d0f06144c15987470946288c50680f102aa096c19288d1098a0a8c58188d501662c744eb84290996201422c4001979a000448d888717462dc45e1893d0efe061c42a810280032f345e18bcb1746000448c884f000710f4219400197862f2c5e783451c9e359410e83bb06ce3c845d190071bd616741578475041a05ec17f800306723e746bc8001003e16dc06283a71e1639644bf82f1111a1ee444d8dff030100065e580b5178626340bd82ff03fa05645b8893d110e2e8c14380010a022af455d865302020c943ca8273098a0dac059868d03c2132c38988cf119a03c412d81dd0aae02142c186f302de0f32000c17b05fe2f2c5e1800303fa0a1c6bc8f9d067226341198fdb1aca08746f582af08ea08342ce815916e20d1472783bb06ce3c844438ba3200e1e0c6ff874d11663964446842508ba000417f80410ead000678587b9113609540218001090609cc2ab84c506d62e34276849d01e240c450682190c52234c1e48f2b103e3c540ff856a84ab0bfc0bd8bcb17461e240f9836b093a2834192851105a1060615783a71cb23c2c1198fdb1e420ffc4aa8f151e56234c10c877b206100065d1885310aa0c9412a86510002151431e4159941e24fa002c88d0f71000e17f8bcf16e202d44438ba3156229cc3c181590556285458c885310aa194449f8939064a0e1c4de80030a6e010c277864304ca14845e78a7315620bfc0bd8b71127a214c42a890d11f61944002898d127e0c941ef870d0f120d8c37084f704b6094c0b54159846e115a05acbc3016a2f3448d8887174614cc162877f10a619445b88103957e0fe205acbcf17862e8c05a8919109e2c841758b05087902d65e68bcf178602d40ac8ac517961cb40c08a0f02022e8c0af82eb020506060ac8bc3179e2b145e5872d127e08bc259415982f62afc81880b5179e2e8c1a28d65043a37ac1578475041a393c5e182ff1f3a08cc1dd84530b3a401c7ba81fd08ae3c2c17587cf12fe09cc7ed882702b21f546c78d79074e39646ff859707fe2b544aa8f1515ae2d4423086db09321abc3738f95176105665e7888717862e8c05a82ff03021c4c1758273141e24f402e83010a022d24080809d0e4e1cb45e58ab30c3e0fd405985c1099605640ee43f597960d3c1d683eb0aa202042a94301816a2e8c5e184c3123a0c445e7888716e20bfc0c0871308ae0bac3e78fdb04e6359410e83bb1bd60abc23a8453041a3c2c4bf8abf20620d147278f9d0b3a01742798783154a0fd458985570b9637fc20b874d116639642cb8ad50602148c511824f13b20e141a7805f07810c06157874d116639641198ba3200e2f2c79083390f72226c10c852f1e2a25541ff8d7884b3288c1b5418182f62f0c5e7849d110e2dc40f0893f030209fc05a8ba305fe171c1a78a2317961cb43bd84b283030174221844509661cb45e58107052902d64438b7110aa214c32881e1093a06045e78bc3174624fc17f8325020212cc0fe84c708860c045bf8b8305d61be44ad838704fa170c2df85bd050e067c51185250a322f2c3a78bdb0a2626fc3c480b50dba0962062c5070082181406242738c922c8c14d82b90b550346139828d01a1171e2c586490b562f2c2ab8508899b266c26642cf8d2e154a081c31f02062c0a162c2cf058a2442081c05d0aae040a175c98d05d62f2a2e2cf2b0af916b61fe8f688a5f27144ec852e8b2f0d1444642ab931a0aaa2bec8d315d915b64278b2117462c1a28dc9c513b2146a297cf390a5d15ae1ff89548ac326b41a3454f9166254a29dcaff095914ce5e1893c8a5f3c8449a4529875e12520a9c55302a5147e5968b15160d146e79c8f210e35144628085db16460a8a284cb230ad913ce55f8298817f393c44080be868f20841a38af484332b9410c434386863dd47be44f18c2e0292276c54504fd121678a848482ff05fc29f41e98a1a07a225bcf17096d04c609887ba89b30e8c04944d585f2135226bc6690c7512561d98494855f0abc4af84b99bfe))) (q (q (ReplayFast.packedGroup 6 0x22041a28e4f05fe05ec2ce8e7b016e37ac0fe847b04221f8c22e806b1fb6044423a820d11f21ee412586c1116612e2061cf5f179101ae08c8bd116e20bfc558844b16321e0c2ab85ab018601ac31c80e901c6010c41e40b7814a3e7400086b30d56138c5e5802f06723c2c1198119179a1b8c7ba85eb200e3fac0458f2117a222041a28e4f05fe05ec2ce8e7b00ea001c7ed8dff023608743f18a9508ba11d410688f90f72226c0a48f5f1042119436d846d1282067436c867b1ffe1ef437385350fc20d4c01d853f1052235c2ff80ed12020494070402f979e115c17f80a509c601045e68521075204645e88b710bd6022c1d98bcb110205ec01785010a0609343a48b1f10d621bc4558489010e0e6c0a481e3038609ec0fa81f9016e03da017c11901162f3406780a507520e9427384e917a21b8c5e58881045204645e88abd157600040bd829b005d08a608c8bd116e205ec3c183eb03c6020406a40f78cd2121a052cbcf0452029408c8bcd0dc63dd45e580f70672000473d8d79086a08a46f5807d087611d410688f917e63c8478587b9113605ec1d982ff000611841198f9d1fd616748038f5f104214d437383f717aa1b3418842299f3a04645e686e301ee2f440038bcb00ea00046bc817b0b3a39ec7af822b045109361d98bd10a0217a458282c506d908ae1a28e4f086a084478587e31e422f2c19c845d0fda08cc7ed8f751fd62f4444090071bfe2a541268bcb06723c847858e4f068a08443f1845d0fda02bc3358353152a118423a86db041a08aa126c475041a23e45e4831b08ca1b0436d824d116503de0008272819f2f440678708811704641d9832101162f343718f7517960ce41a28e4f000235e421a82111cf63c2c3f18f2108ba37ac03e8475041a23e43dc889b02f60bfc00184611f3a16747af8bc90a6a1b9c1fb80f706231a447be8f6914aa1b04459831481ef3fac1198bcf158e1b345ea900701ed0906065841c81170d14727800102322f445638d79086a084473d83211e161f8c7908bcb067211747f5817b02263e74440859d011617a48038dff152a11d410688f90f72226c5e686e3000e01d47ba8fdb04660c6c36088b304820f947af8bc908ca1b6c126408b8642000408c8bd1158e2f3c422832d02f6044c5e183b3179622045e6808b068a393c000811917a22b1c6bc8435042239ec1908f0b0fc63c845e5833908ba2f3c5e68f5f0fda001c1198fdb0dc63dd403a8b7116423fac7ce8ca71102167450785a507d625148038dff152a11d410688f91792119436d8bd50f7a1b9c29a8f8b06a6287450d8a1903ca0cc432e408b801604dc26f808b006a1d12126cbe70dce14d43158353024620a446b83110841022e03a8b7111020bfc290824d0e8a037c04e808b153e203c265882301d90c860008ac704e62f3a18dcf211e161ee452a8be8862303b46b24301931a2c845078651065e1c5c31882f5938e149a175c3b102150b16428884b0ca10ace8038bd4853f1af43618748853704645e882a905f20fac0468081013a11440808289953e2f0a040c5510126042c040402f8552141c1f58289053610dc2a883db01261acc35583170a3201fc3e28497005d0a6e1f582f90a0e0ea4326809f010e2f0c14f80df08ce0f0c1de85148513141c43e827387360712136c2f50bc1092e7858f751796295478a824b16a22ef4232867084cb1b640ce42599fb608062b9856709f104660008201179d00f6213811900790956803867a80eb263403a424b95ca0ce211ccf5f0d7d01de04c804f00ed08be47c8bc881a33df406886be81d71674075422b91f22f24236853512821b9c3de8be284331b644be41039e16040a10ac6af08dd08461dd83668237046c1b341eb8776114a0d6c11b08a5061e04b8364830b003c3f2406184da0182066c613019906062fb8508800f2c6c003416b801a0e8a0aec561170100060008abf080505660408092829717fc2ca413f817a0f92075c0eb11b904e63f68462825b06b432f41039e2a29d47b440fb97562f32066c6850d6101963318590800303340818bc300022e8c07d8064820700045e780a58d7a255c1db83b50c2e064c17f81fd0bee154449989dd07d604fc0e6810b01020292066c3e10001030e04c837d06e902d66bc8d65084101de209807681631614042400383fa166431588270fc213dc32489ed0f122c8c2c040019206000c56280008157140c40b40a3927a0612001cbcb0146213c48c8ba31786000a051cbc3179e028c48d8bcd030e2e8c5e680b1157602aa058cbcd0ef60aca055c91b02b2174a051cbc3179a00043458bcb110e05640a582ff016a028c05880ab05020a241f28ab9018614041b540c3941a0c945d184f30546230c591815d0185028e5e18ba3179a05640a58a0d064a0bfc5e5871300021a2c0b584a307d20e0c4c680cd0a0204040bd809d0b8e0d3c09c822b014503364438bc317462f340ac814b141a0c9417f8bcb00021a2c0af84f30546230c591815d063e05ec1158273146e0d3a061c5030206024a05acba302b2052c506832505fe24f45e58bcf00021a2c05a82530a4a1464066812d0a022af4329843d0cb20a2c314817b062224741af80430b8e0d3c0f58789042a030c285874e825b24f45e580cd110e2e8c0ac83250d16057c27982a316fe2314461831b08b2) (ReplayFast.packedGroup 6 0x1b6210cc25504310a9e25b85ad1ef90a860548826830b15f419c4083888a08840414183802e060c0c2429b843a2f845e2427b978a10d45f042559ffe0952139cfdf05c909a6803835484c3401c4a0424da00e09a2125c89b08c9091e575846484571fb4232422991361182109c89b08c5083e5758462841b0ff47b541e191a63daa032c675159201920e1c86917a106d61948bca82ef03ac6ff842108fa05dc5e241b385ee2fca0bbc59d12a503ae0758bc482e7006c00c815509e104f62b7809281c315640ad821f027901a6193806880b72f14345815f01c2016a0b7cf150b8905465e28dff0b3a129a08ccb890231037634280dc82830e1430f85b0825f2ad45b24125842627d429c40a381462f0a091c8e705f9046e25d839c82332e1c0c781508227098412382ec81db17fc2c7859502e6175c04c40e18d16085c18f815f054e0a8206ac55302d1033e04587b0819b265431340c59efa2e1c35f40b784261ec205ac5b118b616ba057c821068e2e245c388190f61022e0458bcc814b38ec2cc862b041e022e2d482bd02ed01de154809280d31494066404d8d7a066c128402f9fc22f5a001c5530a460f6a000c001161e000c08c8bcd0dc601a43a3815502b60e1430f82ff02f62f3c337852302161e44251802f0a02108c5ba827f04fa035401d804f0b7a01dc026850b0a5a07ba026cbcf0f520f6c35586b30aa60cec02580e8805f000c08c8bcd0dc601a43a3815b179e19bc0858001070a148c2518791095a17f40aa802f17a22dc417f817b0d1e283c50680a50a06013408982ed0d5607340ef8bfb098a130425d808b0a5902965e6811917a22dc4017868f141a01a43718003179e148c1c2874702b619bc0858791080a17f40aa80f10c3e220417f817b16ea0dac27f80a480d30fac034800302322f345e88b7111020784389802f179e148c3c18abd0ca2027433c80af03ea07e404083ad07b607c427e8486815f000c08c8bcd005e2f444408b710f062af40f08651013a01a42808a0f0e261edc0bd80af179e1014291850105fe1e2402181490102289420483ad0cc6192c1ed40af82322f445e680030e262f3c2028651013a2c84057850d0662198c2048080815f2f3c291809d07b60eb40404069800604645e68bd116e222040f08713005e2f3c20285fd0c3e1e0c28085ab157a2aec1c282ff02f6029414380c5000604645e686e3070a187c0178bd111022dc43c18501179e148c2d581e10e2600040bd82ff15762af42fe8405014a0a1c2da86850cf201a40fa81f9039a211417686ab090e2bfc27e83e907b601342a940699ebe04645e686e30006187c0178bd111022dc43c185010b562d5c000868d179e2f0c55e81e1141e1c4c20287b71e1617f48038f9d055a3f6c55d8233070a3dd47f582ff02f639ec4138287013216d407880af02322f4450787b70a461944389800105fe05ec590832f0e2e0c0429384110652075c02e81df0aa60fb442282ed09c6013403484ab036606d40b78592815f37ac088878908f610ec23a8043041a23e456a87ed08c21b6c2368941033a1b6433d8fff0f7a1b9c29a88210f723c8c0a48a250a4e1b5c2a040a5941e1edc32881fd009e2c8438b83010652099c293408b8bfe103a017c00102322f445638ca7179a1b8c0018bcf02f6044c3378b71110200bc1c78811142100be5e78523070a1d1c0ad810b059e07c2003c0350a05000e08c8bcd0dc63dd47af83451c9e001c6f5847b0422000473d80a51e161f8c7908bcb067211743f6808b131a044423a820d11f22f242328dff1f3a2f3c7f5802f05fe05ec2ce823317ee000c80385350dce0fdc2368941033a1b6433d8fff0d9a1a447be8f6914aa02da052c00708ad022e08c8bcd0dc63dd40038deb08f600bc5e5800105fe05ec73d8ac7179e3e747af8d7900fa21f423a843b0a0e263410688f917e62f243f68465011604645e686e31eea00040178f5f1cf6001c6f5847b158e35e403e843b08ea083447c8bf30fda2f3c43e8507179211940bd82f309a22114193850b053a2f2c4c6850d1f3a3fac17f859d0f2607f43f085351bfe1b9c24683f711661b0452a8f691efa1a443668bd512ae401a045cfdb12ae000c36d90070a6a1b9c5f34007979e00bc7908bcb023200042ce8e7b000e2f3437180cf1fb608cc5fb900701163c2c03a8dff043a2a5423a820d11f21ee47af8bc91f3a3dd45e583391e423c2c0008e7b068a393c6ff811b0fc6117444d84651fd604645e888810b3a092c36d86c108da22cc4a0819d0db219ec7ff87bd0dce14d43158353015e20a446b812301da02d2045c02f0232001c5e680cf17ee2f2c04585010c0a05ec0a4829b025d022e5e88b7111020db4507806b941a0cbc2184007800200bc5e5859d02322f4473d8ac71f3a35e45e68f5f0dc621f4283800700ea255c115402f979e2f2c01783391e1608cc08c8bcd0dc62f445b880a50bd6401c7f5808b07663c8444083451c9e00042ce8e7b1f3a01ac280814106da283c50686271bfe04446f5811b08fe1f8c106845d11f21ee4070800102322f445b888810a021e0c2a482ff02f615cc2b88567037a02143248449086e02040e68b8d025103867ed824b016f1b043d9406b814a3e7427384e90002138c5e5802f06723c2c1198119179a1b8c2f590071fd6022c1d98f2117a2)) (q (ReplayFast.packedGroup 6 0x73c785807d171a0ce451487a70366081c47c82468037001c1708e7b05aa2f3c35586b30442322c5c28f75157e03845e280cb02f61a3400d801d0042007c1be802d044200fc01a8240807f2f3c28c85230002085c7278f9d0b3a0be471d803f1cca0b0c11d874f181500fe6f5847b022e35e403e8a2911f206cc3d3862b0f620bf401f8f2108f6045c6bc807d145223e43d387b1135a044a01fc5350dce0fdc0f0402d87b6067c2fc827d15fe02ec01681ee803706bc00382e11cf60b545e786ab0d66000410b8e4f1f3a322c5c28f75157e03845e280cb1bd611ec71d811703d616740bd82f91fd61a341038a8b11f2109401f85230a323c845f98d7900fa1e9c3d889ad008e006c2cc808d05fa047c0008e3b042e393c17c8043008200d47858551067226341c1812f00c62c6441e8bcc823f03a408f829d030a3f6c0a481b70b0e124a0c2c6db04ca1b9c29a8113830a1eec4578314808f05ec27b811d1646011c01d8099131a055412b81ec808f05ec27b82f90f1100fe73d817b05f20f6c19c81a9142a155c158803f05f202343c88639070611dc074403f813200fc01d8047022603a20d4c0011c7637ac23d8117042e393c0bd8207151607ac47c8425179e088410f855317e63c841cd8f0b1f3a06a2123c7b102e50906281827e83c309fc12c8354835f001c1708e7b0002085c7278221043e3e745e78c8b170a3dd455f80e1178a032c6f5847b1c76045c0f5817b0d1a1404558845704fe3c2c10383390fc62a2c47c8ad5025e0f6c2a98f21035305cc3d8816f82221e9a097c47b022e07ac3f18a8b11f22b547ce8bcf0a463c846bc82e902e5001e00082171c9e087c5e78c8b170a3dd455f80e1178a032c6f5847b1c76045c0f5817b0d1a0afc1758f0b1e420ce40b780070a022ac413f8207151625fc22e8d7900fa1e9c6ff81ae800f05bc5c282bf06722f3c000821f05d63c8478582171c9e322c7ba8abf01c22f140658deb08f638ec08b81eb1bfe044451487a712fe0bc40038b3d035e13d45e64007800238ec6f5847b022e03845c282bf02de04445148bcf043e0bac78581eb12fe085c72787a705e237fc19c8f21131a322c7ba8abf178a032c2ce836d1af212344578263000e2c64097825f0d8904b65e285010d1a09fc0a4817b05f2042c5e6809d006a11240808789051206a409641af8002085c7278deb0b3a38ec6bc848d115e098c003cbc3127a08847ce82f90d1a05cc4aa8e651cce10fc15e823d116e0dac00384b082e73f6c3dc8f75048d05be5c282bf06722f3c000821f05d63c847858f9d19163dd455f80e1178a032c6f5847b1c76045c0f5859d02f60be43468e7b0fc635e422e807d145223e43dc816f057e3c2c5e78001043e0bac7908e3b1bd611ec08b807d145223e43dc833903d61f8c22e82171c9e08847ce859d02f60be450a8dff0aae123445783110b4e15f412581fd02921aa41198feb0b5609fc41382070a6a1eec373899b07ee07842368f7d04c21a44156819c82df3f6c0fe8173104e08a436d83551bfe1b9c2468535062205ba065c17b05f21a345638ba3168e329c59c8bcf178635e432781af0eaa263412080ca857f2f3c28384c88483087c5e785a5108a0be40a485a3089200d42b3857b0482302a065ce7b000238ec6f5847b022e01f451488f905ee2f3c4228327043e2c3c72785a51f3a16740bd82f91fb6115c0a485a31e16112401a866f06722b542ff86031816032c7908901039a1ee41148dff171a1b6c2468207056622bc188834682ff1c2c1214159800215441e74127857e1572070cbcf01c21a341de814905f20edc1da810b02b22f142fb854302fe09fc09343bd8412255c5e240e181c22f120acc55102b10eee6bc8bc31c760c443d88421077316a42d0439d8b52157c08a4173800238ec7ba82bd02e605542e182a50282393c79087a70f721ec4123c5a70afa091c36d839d06a90e9e32884f4874700047ba8f5f054e393c56282a505410d1e3dd8346854f12141d1822b0db60a9c1aa4197876e065c024425d931a2c8412e4345855e1e9c0008e3a842308440f583451c76045a168c5f705a1097612e8526874b3dd43488a2f014a13321d1c15d0f8e20821cec6e701a10b9623c82e4833b25f4563819c81a3169c7ba80d085433c843dc8f5f1eea169c5c0820f0db60d54373853505420312146c47910420a321c7cb23164211221c5c60917990dd6430837517b50bae3d482eb10f90dd630785bd03b90d9e02182d2800300045e243659792086623c821885673fac7ed82330f7a0aca1b1c6d9046609521afc47916e60a3636d853506bd0346068828d01890d7e37383559fd608cc1324347830a16ca1a1c775170a1fea062cf751ebe2f3429a8bc7018a1f82068cf5f16e6169c7af8bcd0a6a2f1c068835286532894380852682eb05d41c5420d8f761a444cd820c86433c842d3431b932e0d0c5e942e98f6201f43d342b58a5a0ba208cc2b502310bf679089ad05f906b60a781ac8623153c57b407787d601da180ca0709ca1fea153c6e70a6a2f1c05282a685cb14d417242fd979608a419c41859e422f2c36a818484331b6c10c42e58db61b9c132420d841a3df2167c4b70b59083e107871d048d09963de821504c90ab636682ac84cb098412a8264843314d423686e704c21ef410c42ad84aa) (ReplayFast.packedGroup 6 0x6c007800102920fac17c8033002a0e0c2a3881704822f342e18287011a2f3c08582a90eb206ec3c8866304de149460482b706c2018a019cbcf000215445e283eb012617ec33a8bcd013e1a345c28abf01c2001c00d800f010200cc280868f00d500ce143827f04fa02641c385ab0aae18c437c832e801f00040a483eb02f60be429f898d17862f345e78049021600cc1108551001e140c2bb8758806700cc049809f0bf6158c2ba827d070e1be4313810109223e7402d40338a8e04ca00dc0330036001c0708bc502f607dc0f18bc307662afc5c28f9d179a016c4278433077e10f4436891504b9016e7af8bcd000205ec0fb81e31e1638ec6ff81ad029e35e413d8a2912fe052417c853f0bfe180c00c80a91fb616747ba8e7b161e23e47278ad50f4e00fc150835f0c3e06ac7c48f8b062e0c9c25f403f9af209ec1dd87b11aca2a441ce403380022f140bd801b03ee078c7858e3b01c237fc0d6814f1af209ec514897f02920be429f85ff0c062e1c1f58fdb157e2e147ba8ac7174639ec5e78f9d11f2211456a82f30b4a0c9c2a989011e421ee411486db05661b9c29a88211ebd006e1d9800701c22f3400d8f5f179a00045e283eb04663f6c003817b01c20be471d8abf170a3dd47f58ac7174639ec5e78f9d1af2193c34984350b4a0e6c72781170aa63c2c03a82111e420ce43f180848037006c5a48a0f141a189a00dcf5f179a00045e283eb04663f6c003817b01c238ec55f8b851eea3fac645868d179e3e7400d8f0b00ea0ce445287e11bfe06b40a7803f0aa63c8401982171c9e2a2c4bf845d05ca2f2402d829a80672f345e78001178a0fac3468c8b170a001c00d803f0aa63c8471d80e11bfe06b403a87e1114a0ce47858f9d1ebe08cc7ed859d02f62afc7ba8feb01563c840008e3b000e03846ff814f035a2f345c280750fc2229419c8f0b1ebe05241198fdb178a2afc7ba8feb0d1a140413f8033000e2f140bd800105f22e14346808d17860c8c0bf807b01ce039401a84fd0a160fac08582f90a06024c40b83830b7a170c2df819f0a5a1374177403389ee02640ab85ab1c9e155c54585e712fe39ec22e88f9006502ae2198e7b043a1f8c54a845d00b600ca042c8a50fc21174545822f043100fe1108b2100020fac0068015010617ec0ac851d10a21404205803e80b7000471d8dff029e28a459088f9111a39ec3d3884f0866393c2058501063e016a01fc5ab14b9006e0008bc507d6001c645839b0c9a17ec1f8851d02fe2f0a007c22101561542003cbc502f6000417c868d179e001c007801f06fa006c1f5814904fe27745e68449060a07e4120810b043617ec33485690cda02145c681cd05de1acc2438aff0a3217e200dc00f000e2f14346801b02f6000417c83eb04fe1e242a38563006a12ba019cbc905c9006e3468c8b170a03845e28f75157e032c5e78007001e006c591837d003e05ec00082f90c0609fc2808563131a17ec12b8241171a07340e782ef0ec61acc273853a803705ec17c8447088a2f34120827f006a15943c48033171a07340e782ef09d21d8a007c007179e322c5c28f75157e03845e280cb02f6000417c868d007e00340078035017602b4223801b025a05243c4851d0b3502b65e78035000205ec17c80ad0f1102ee01f8035036e2f12056c1f709ee0694046827904e2063c18e82050be900fe0038bcf170a2f14346803e808f288c1cf8140808300ec0fb8c0a807f05ec00082f907d607f40a4810b005a140c04988170706170c143819f00a60b1c28c85250cda1f12016c001179a05ec17c8083043617ec27b84c5023a158c2c280850b55001e7ce8bcf170a3dd455f80e1178a37ac23d80011c76045c0f5817b05f23fac346821f0442085c72780070a1a141c4c68f0b179a3d7c119802d03fa010c01a86e905a6154408582410a063f6c3398383102e0d14545888d0b860a1c0cf897f15aa209c51184dd06c900b655f80e119162e147ba8bc501962f3c003898d0a16088410f817b05f21a3400d8789007e007c1be81b7048209fc591850104ae2e340e681cf0ec6138c26d8307005900fe5c28bc500020be40bd8bcf000e141c3c481f703e6209c0fa868d1eea2afc070821f0442006c19c8f5f1e1613f428582171c9e3e746f5847b1c76045c0f58feb040e2a2c4bf84f7007e2f3c003850706723c2c6f5847b000238ec08b81eb042e393c5e2817b040e2a2c4bf866f1e42117404e868d19162e147ba8abf01c2032c10f822100362f344c6850b1f3a167417c81f903ea13dc056808d1786010427184db0eaa20543c88639097a0e1c07383e90df22a7c12d8101012a35e46ff8111091a1e9c457826312aa05cc58c87cf16da25a4147838d072a2b2a020c3391e1637ac23d811703d62a2c4bf8bcf0cde3c8422e8f9d0b3a1d8c6bc81d5039e01f46ff87a7091a2234457895502e606dc2bd820103b900fe51185511e420e0c22e87910a4a13746bc829d00fa1e9c4468bc904323f6c0db857b0fa100b657f85f8803713f4285817b00020be4629844109c2042c26f88150a6201240a4878903e61d3c0ea81cf0cd22e34262818f0fb1001e00082171c9e087c7ce8bcf19162e147ba8abf01c22f140658e3b1bd611ec08b817b05f21a3400382e11cf6006c27480fb021600d4337876303721e246bc8f2103aa)))) (q (q (ReplayFast.packedGroup 6 0x3ea007ca07179e3e7438981c50b4a087c2c4810f001e1b9c73d80011c7637fc0a7801b11f204ca00dc1c5057e2f2c19c8f211e16085c7278e7b000238ec4e587b91af209ec3d380c51bd6123418885a70afa006a007c713140e003c5e781c5057e169410f8589042e393c73d80011c7635e45e583391e423c2c21a811704221f8c22e80c311f228a46ff827a801f3e742878a07179e071415f85a50e26087c2c48bcb06723c8410b8f0b1c9e39ec7ce8f75023a003c5488a191ebe35947c586911bfe04b47be400f823a044c5038bcf038a0afc2d28713043e16245e58339021e3c8410b8f0b1c9e089473d80011c763e747ba8abf139635e41598ab10f2602ec6ff8b99173e09ec09387a70a2e00fc3288f5f0b4e079435f8f7d06a61a440074137829e04ce514829a818b0ce47858075007e169c2be80c481872f2c19c8f211e163dd43dc824b018504b6031841e824f2f3c0e282bf0b4a087c2c482171c9e39ec6f5807d062a05ec0208bcb0672043c7908f0b000238ec17c8f9d13960c4445785a7023e0ca40f9882702431a447be8238823f2f2c78589ed13d604943f0820c823b044c08acabf001d026e19a811501362c8c1b381b68227044c5e78bc503962f141048abf000e22445d183d10531044e2f68bcf076e0ed41d982090d02044c55e8bc30e2608240958bcb141e283432886e509221cb416880430f15044e5e783b7076a15441048681157e327c0848028801f3fac0074109958e2e8c33b40fb8002021c11683cb04f2096c3bb8007119103de00080bb06e219d425a40e781760a4c1b840e586460394137407b80f6124c19180e58cea08941b740e18cb626ca064cbcf10fa1344064850b0a5a149430e816481971acc35584bd090e1f1433c8669024d03265e7887d09a2182a060c1cd03a616d205dcbd1044a0a6400340b98392074417640ad8ade042a055caa10ff1000e0018bce80df001c037408f9122001c1b7406f84060dba031c0011c7635e413d87a70b3a0eea01bc00d002a1a02018c3a9006e0644018405f912214f202ac50b0605012e5488406808f2f4400385ba80570be41c7402997a2001c165402185d62f3a003c007179d0016002828c803306dc0a480290a060c62003c08f000e2f2c5c2852300aa0e14346802b00de17e4251879100020064010800d002a027c110804b178a187c3a380ab008e00b41b585fb02f6017c2b181b5039e2772023c3b3147e0be45e58b210a52189c0ca83e7086e138c0ef82bb08be0f0413389b2804301bc0038b850d1a018c5e240198d1a2e140038bcb00de006401085c3008e2f12055c1d700461b1a031cbcb0e8e056c0aa861f0a460e140318553067d01be3468007178a2f2c2b784550e8d00ae35e8b850d1a001c5e585230c2a150c06083af070a16e419f8bcd011e01545ce8b710cea042419e802b004622b42f7857905f201ba047cac71746023c22284410ab6001c04784410aa202a62b78bc4811f2b1c0038bcb0a460be40f883b1075a15443278bc480df02943ec406397960e142b787d080ab001c5e585010d1a01542c58bc480ab000417c806316762d245a28b85000e2f2c1c28abf0d1a2f0c5e68055013202345e785231446110405283230aa202741fc80a9011e01bc25240a985f200d407340a580e20d3202acbcf00aa001c5e583850a46008c2cf4055800e2f2c02a8087179e154c0424055800e2f2c02a8bcf026e11141d8808b812602161f58bc480ab0ecc5e68bc300020be40318b3b169214045c2800717960e143468bcf0a46288c12783a107620eb425180990aa202a4191828100aa0d5c28684e30716048c5e28b85000e2f2c1c2868d0c3e071449e842a80ab2f2c1c28bc50c3e09f414a815b00aa0dac0da841b050501ae2a98bce805702e4015810a80c72f14280868d04fd016e1fb800e80933d7c14640339bfe0a6a00dcf5f179a3dd429a831b01161ec416780a50e99003e366847104c20d8c0ce4007979a001c0078b1b1562038455f8c8b00662f1400380e1001e08dc0008abf179e2c3c7278b6d1cf6167417c8e3b170a3fac6458ac7168e193c4c68bc31af2087c15f84351e16287c03a811704220ce44b487e31bfe09ec51487a711f200fc56a8f0b1cf638ec21a811704f628a447c84851aca2f3c422832d0b4a2c3c7278f9d1eea08cc2d180350cde03247908f5f0b4e057406286bf04961b9c7be83f708da09840ce86d904aa1b3434883a51f1218ac00d403385460b1427a401b8f861082007c007178a05ec070800105f238ec55f8b851eea3fac6458fdb04660fac00d800f158e2e8c5a38e7b179e3e745e18d790c9e1a4c21a898d0eaa169415f8e4f022e168c7858211006a01243108bcd1ebe0ce43f18f2100ea0212007cbcf179a006c5e28033059a00d43468b85157e0384003800f00b600040a4817b05f205140f1850703f207d40ea81cf171a026404680e90926048407b887c80b73d7c00d8bc5006635e421a80011c76045c0f5803502f618847908bc30d1a2e1455f80e1000e003c1198fdb1eea3fac7858075067222943f08dff04f628a44bf845d00c6000471d8435022e03846ff827b14522e0c5bf88f900b610d408b8dff04f628a44c688f9111a39ec0bb884f077e147c3ad406397923e74172405b885e39ea019c68d170a2afc0708bc5000e) (q (ReplayFast.packedGroup 6 0x2460cc81e6811f05741a4408997a2226430d400797a21f5c000830917862afc5d1884f10aa02240008149109e2e8c3eb8309157e085c00385bb011e02fc3334089800e16ec448893d06de00b4280865315ce19d405d80d7089e1dbc0a481b903fa02441ac8089012e0da414381a701ca01944d9830d0eed00160028bd08393023c5e8405f80be2f4202dc05b17a101be0378bd0821304245e841bd800e2f420ddc3a717a105fe0bf8bd0835f0d0c5e841ad86022f420d5c22717a106a61558bd0834b08dc5e8419f953e2f420cec24517a101860308bd0832b11345e841858cc22f420bcc3dd17a105de4ba8bd082db090c5e84165920e2f420aec65317a105663998bd082af19445e841538c9e2f420a8c46b17a1053e29e8bd0828b08d45e841438df22f420a0c66517a104ce1018bd0825b2aec5e8412996822f42091cb6917a1047e4498bd0823b22545e8411395622f42088cb9917a104365cf8bd0820b2af45e84101800208842fd40e186ba1a72066c2130db6265c373867f06a901e65e1876900f2233205fc08d061214041528659069d02ee49e876f119902ce13e830b01fa059c0bc834e809313dc605402f809200ba01dc03b036d00be10a802f04e609547fe824d04d2067203fca59113a122a03cc38906d101762ee8bd0807b170419d803c8093133c234402d8be22f4200dca3b01c1003e013806701d100163898a07005a2f140078113157e327c5078a0d17960e1430f8bcf0ade1aac3598ac705f2000400285010a0602ec00d8029010e020c4ca82710c4e05ec3348563037a050c09480b90e9e10340da400597962b147278bcf17860e1430f856f080a3c2c2918f230d561acc56380011c760be47ce8f75084616ac02d8deb008211ec4138117042201745588101157a3f6c4ca816f090225fc0248e7b064a0b84372810f0bbe1e547af8275114a0012024cf0b158a393c6f5847b0422000471d8117090225fc30f85ab0082209c0bd838508460fac17c88f915aa1ee402482210aa2047a02ec17b00822f2c30f85ab000e0e1429182f9000202ec00d80290c4a043c4ca834f050e06c406081b50e0a0ca2024c5df0091016e02d8b211796187c2d58bcf07d62f0c1c2852302022af44ca8717018a149c110808304ce0f0402e804f0afe0a1c0d885b503b20bb202dc0cd003500b63898a0d141e281c089800f158e2f1402d850102022ac455f8bcf0d661aac05f8fdb169e3e747ba8d79005a085c16e82e11c9e39ec0968713141a283c5038ac7017e3e7455f8104805b35e421a80011c76045c0f58bc31e162ac41f58101133202747ed8abd0a021aac3598ac71eea272c7af807900020be45e18999013a001c00a80870106086c03f82791c9e096c082804102f600b414380b306fa0474466854b024616d44f68711065218a40e982ec80f3024c03c8ac7065e18c4082810d1c9d01e66f5804102f604cc03e83250ca618a4514879500861c046ff897f114a01e40f9848d0302153c131810d15aa393c08841339e1635e421a80011c76045c0f58e7b0fc60fac04e809305f23d7c1198feb0d561acc5638f75161e05ec72782ed020a0c5c6f5804100fa28a43d388f915aa04cc30f86111792240417241338b56209c1af82e502660a1c3e28519021d04ce3d88bc903622064291855302da0dfa096cf0b086a000471d811703d61f8c10b8e4f020202742a8822115620fac4cc8fdb0a020be46f5804100fa28a43d388f915aa049c08fc11f1ebd049e10587e113da0ca208fcf0b04663fac1af82e50f622f240a98206823b0cb449e8436820b35e421a80011c76045c0f58bc31e162664563832f0c622c8438b80330e1612442ab8dff026e149c3d38d651cf616ac47c897f138e0bc403182a0817f02745e782f90a0e01dc22b8221010e020c03f832f0c622f0c4c4855701be0d5c2d58a5d078e125c1ed405b941e2afc5e78113001e2b1c5e28a0d193e006c01489991bfe2c3c72789cb043a2a540038379017e047429180011c76045c5148e7b03663c846bc88f902f6189c6f58041091a2bdc457810506723fac7ce8abf140e3c2c02d8172823b35e44e58abf001e2b1c5e28a07193e00a410e8a0f0226283400d89991bfe2a540038379161e02fc7278e7b000238ec08b8a2911f20bdc17c8f9d0e263fac0bd86271bd601042468af7115e123c08e8bcf0a0e0f141ed411d9e16016c7ed83a280b73c2c4cc8f9d140e3dd455f896916321f343e78b2f052e26bc2938a8f1432271c7af8f8b1e42030c5e485a70a6a047c373805a82232b1c0008e3b05f2272c4578955054e0d7c73d82e30695043e046827900b201c41f440c5813a2f3c001855301262a4c1bf86630661006e003820306f1003e5e28a0702262834507800f064a2e8c00d8bcb131a3c840008e3b1bfe053c0d68f9d157e327c1558339018a2f2c33080fb89222f0a062cdeb08ae010408886831e1628a4727897f00521e9c22e81011786194c3ca88a502a222344aa8172807f2f2441382188037044c5068a0f001e0c945d18bcf157e327c389813507e631241c983b3075a0ec400d856d0c4e19842ab8501157a1c5c2d5852b070a0fac4e38bc3010215fc13383e2803715445e787a909fa142c5d182f9008205ec1778bc3065a0c5c19380290a020404329838507d60dd43ca858901e2) (ReplayFast.packedGroup 6 0x11c082812d0a0201040bd83eb061200ac3bd8bcd029200140128683005e072433a80470a02001c080817b07d6052459181a300320c142df85bd0191001e0de845707d604040358f5f05ae023c184817b0eaa041409687c91f3a01e400d810b039e001c7ba805f0eea012c12481ae800f000422b8f0b1c7637ac23d811703d635e403e8a2912fe00943418e4f0f4e0bc44c683eb005e2f340a4877b000a072433a810116ba3fac020817b04663f6c2ce8dff000e123401a82b9056100d6131803e80570bbc02984b5050e025c185844f00ca010c314806a803726343bd8005011e1f240de809d005605342278a390ede061c44e81a7136e143400d402f85922afa012c00108ae3c2c184814904663f6c71d8deb08f6045c0f5859d1cf60fac0bd8041179a1f8c0128ac7006e2f0c6bc807d145223e456a8049044a088c0028111179e04347ce81cb108a1d54193806b0672263403d809d0cde0664015803502fa3c8430187b900de000422b8f0b1c7637ac23d81171af201f451488f91e421ee44c68339044a088c5e68149000a085c184817b17862f3c3aa87b51f3a393c0f587e315aa01047ed859d0eea06ac0a7804b06e607540fd81ff1bfe1234028852706222a447af82d90b4e359441088a5041e1afc09d80570db60c6c32b802e80a3115c1b98bc30eea26340b889b705b2258c04d81ad00a21e041eb89d30f561c3c07c83910e721c92037c1271eea030c36d8dff091a0c442d3857d0a6a1b9c08a8120804b2afc0128bc280d72f2c0d0404b84a62a845e5866f0aa6154422081f0809305ec55f8108804b2f3c0128bcb0cde2f340a4817b061201245e5861f037a001400083eb011a039c0728501056e012c1108551047e01ac2208381039e000c29186b309fa0d841d580cb038e1652025cbcb0c3e0fac0e282ed0d66020c0568003070a148c035836103620e5a024cbcd037a00945e5866f00963e740008b0f179601247af8e7b1c76393c6f58d7900fa1e9c79184571e1611ec08b8a2911f21ee4057815d02f60c24176814900820a1c7f5866f0c3e072c1f582331fb62dd4037862b06f60b942da80d903be02b400a810680df187c2d581cc8097052400285010a06021c07b40498cde187c0de8bcd029200141f58221032a15442a984410702058c09f81cc804b000458781bd1c9e072c5e68149000a115c7858e3b1bd611ec08b81eb1cf61f8c0bd830904663f6c7af804b05da35e4196807d14521e9c47c8ad5004a16642db843f01ce014c3d8812d0cea2dcc0378feb02721cb47ce86db06be09947ba86e70b9a0c6c6b28131059d009600084571e1638ec6f5847b022e07ac73d87e3009635e403e8a2911f22b540bd830905da071458781bd1ebe072c5e68149000a010414380b30cea1d9c28080b100022f340a48005037a07140e5817b06120bb473d8e3b1bd611ec08b8d7900fa28a447c84571e1607ac3f18ad5016619d43b3850100820a1c012858502ce03040df402580022f340a48005037a07140e5817b06120bb473d8e3b1bd611ec08b8d7900fa28a447c84571e1607ac3f18ad5016619d43b385010092010c0208287062e1acc4c68025164617fc1be852709ae27bc08d40b1839a055427d80b103b901260a48041050e05ec18482ed00921e241be80c08167000422b8339037a2f340a480051e160c247ed8101096a09dc05985010a060ddc04e866f006a04cc790804902ee1ee43158f9d1eea0a32059c10102920104143831707d603b41858065006a036c049844101c203fc0c7826a80cb05ec184814900921e240b380c08097000458781bd08ae26347af83391c9e072c5e68149000a3c2c71d8deb08f6045c0f58e7b0fc601041848225044206541b786751f3a01940008bcd08ae05240028b0f037a08941b781230cea1ed40ca898d1ebe0ce472781cb07d639ec78583091bd638ec21f808d092609bc0258059058201c40598001061205245e68005161e06f4112836f0cea023413782c1056e010400f842d092610fc2cc84571f3a048c3da817b1cf63f6c71d8b230bfe180c06684fd090e0ad2066cf0b1bd611ec08b81eb0fc6393c54588f915aa263407480e300862a34293816f13d61ec449d835f03563dd2059c1b70b1e010c33189b513d627a449d81ab025e0fa40cc810a80cb00ec143806501661a240e140b3855e0d1451488f915aa078411e81d901ea02cc000814900820a1c2ca8603061603b4184844101c203f407f81cd009210b409f80d30c3a0c4c1ed40b38aa20d440598a930f620cdc45240b388ae3c2c7af8b73090a0c247ed866f006a05f479081d30166169c07786bf0199078600084571e1638ec6f5847b022e07ac73d87e315aa052402082870442072c1848fdb1cca0f943d881cd016612145b9862b01c203342a886bf0cde0c820ecc04b0d3100ee59181a300760a1a0ebcac7038905f60be823081bb150c2ec842301ba16e20eac6c90651039e002800101cd06be20c8aa1035d005600a83ee83a70a845e6407b8b462f3a039c07300f506b60de81ac826f37fc09b41d185360eea0e1c1bd038501fe52b807e839f16245e741cd85f21312074c2f901d101563558054837306f41a4419985f211220b6c00107a50516385814482bb28a417b84a8828b05b454d40d7931a2c840a240bf87f61d52047c1bd011d))) (q (q (ReplayFast.packedGroup 6 0x2c5e6800505f208945e280a50166001c02c803701da0cbc038805f1cf6000471d8d79086a045c6ff827b16c223e404180870646071435586b300920bdc22280611786393c14580e31aca018c2478b2101ae1c5c7ce804d138e1014293404d9e42036c1f88f0a80772f2c29183850c3e02f451f805a806f089417c8087178a2f3400280a501ce03a200ecbc507d604f2006c00d00b20074038809d0216021200ec01d00b2018400587b7179a0014059800d00be2f1401283eb015a03c4313401d801a1114220805f044a004656381da801b017c112800d001f075c5e2400d979a017c00280b3002200ec0068405070a002c5e6800500b201843db852300be089417c8b21009a01cc03880a700f602c4319818b0cea2f1417382ed07d615bc0498081010e005401b84a1016a077c559801d036a138c0078098809b002c5e6805900c210143db82f900da189c280806f00b62f1201dc00d080a016403087b7179a03c4039803b16420cbc38b80f90a4d00ee5e680050166017c008c025178900360058bcd000a3e740068ac701663f6c5e58bc31e42017c73d80011c7635e421a81171c9e3fac119833901e2004435986ab158e2f2c5e2850700162f340788073013a0014059806100b20a2c02f8bc3004a01dc31380eb002a1404282849f09420cec13e4011978a37fc09b802504f623e40758d6500c63d7c78581b30f72169c5e6857d00761afc36d804701a1003602f82250509002e0c482db0d7a17dc00583b50a9a17ba005cbc50016070419383170326003416d8bc30d7a02fc073830f0a860fac085809301e600543e2825b0a960772006c22500be079a005c0a9178a01e40cb86bd076e21f428584d1001a0044048819b178602fc00280e70c2e01a42a18097011e263450b860d0cea0134136800b0a5a1f1406e867906fa11cc20040798d7a0edc04e819b001a00440488bcd10fa142c286816109a22f0c05f800501ce01e45e282df0c2e01a45908543131a285c1ec889d0ede01c406481e504da02543e280dd070e026a01bc00105f2088404380c680330064220835a803b001456380b3003a2f2c003861f07d60dec590816907820ecc38282830a4e010c5e782f9006e138c06f40d18dce034207fc44102c5023635986ab0002052417c8099011a09bc21682b7090e1f140a540558cda180402a402d80ca21440738005005a032c590898d0ede03f4431852681fb039c4f489eb127623341b98aa30ddd03ee0d3852707b213bc15d4091844a017c04840f9938e18c435e812a81ef0be456380f6800b2f340a4800481ef0afc0524045808a18d2014c029000d03d601780ef09e5007e55f801e80532afc0144089957e022206bcabf01ad03c655f817681df2afc08240ed957e04b2075cabf0289023e55f808e800b2afc00240e9957e03da02dcabf00b500b655f802c81cf2afc0de40e5957e06ea071cabf02fd038655f828c81b72afc0b940d9957e086206acabf06a9034e55f82b281a32afc13240cf957e0692066cabf033d032e55f87b481932afc0dc40c3957e0612060cabf0b1902ee55f816481672afc38440b1957e1a3a057cabf02b1029655f815281372afc0a14097957e1b7a03ecabf0b9e2f4203dcabf028101ce55f813280bb2afc02e4071957e0532037cabf0251019655f812280c32afc08f405f957e1f2202ccabf0239015e55f862e80a72afc1bb4051821a2afa025c0470dcd012608c8b56808f0c6c5e64041886a045c5148a8b077203aa01fc1750755007e009803f050e007c082812d0a02001c42780011c763f6c1198feb05923e745e6821d022e07ac020860503023c2c03a85571bfe06f414d8a2912fe0774078815502be0264727862b1ebe22943d3888d15aa2974023819d1785011e7ba82e50a362f0c148857e8083004c01f8287003e04142808149000e213c2c985950cea010404f814d01f5010606b8557008206f40ee8bcd02b6024c3e4809d02ae1b7a020c35d01fa04fc04c403f803e001c01f801f000e213c1648151123e05e45e1403f9786041409686e50922053402e8309127a1dbc1b480610c59007e1648bcd0f920102009cabf0f922f0c01f898d05922f340b681bd05320bfc082812d003e004c000808d0292001407280730f8202ec01683250c6a262420a403f82da00fc1128001011a2f3c0de82c91796004c00f804902920c2407287c100b201c4291838500960004009801f00920b240468149061206f407287c1007e08945e780470a022f0c49e80bb119e00b4078809d0306042a025c4ab178624f40d54049829200145e64047979a010614c81bc807f2f2c16487c9007e1a345e785230002010201fc7c917960e141648bcf0a4606f401f808d061212d41918333014901060468309029212d433a83330dbe1c4c087403f837a0b245e686e308721c4c5114029979a0b24089862f005100ee2be820e806f2f2c046808701aa026201acbc5000238ec6ff8d7904f61e9c5e687b100c6399473383411aca23b436e8a3b066e0492015c0cf01a1006e115871d027100661f584d8800f2f3c003802505c22f0c0008bcd02921dec0028025005e01041f583090392011c33a8501025a04140808053096a00ec04b844f064a1edc0a682b9013a16ac04980e10399001e5e18025005e00045e681490ef600140e486750202) (ReplayFast.packedGroup 5 0x2b1c06a40119eea3f6c5e6801b0db63fac06980d900561b9a007cbcd001a039c1cc80031796002419688448013002c4c68bc3001200145e1808f127a2c844c6800d179a0be4073876f011222740c380fa80131244061400380122f340738005001a025c33a800f073214041f5861f0ade02b42d58101179a039c002800d012e015c1c283990a02148c33a85530126000c01180ff09fa0232007c009001e07142d2821f00d50026005800f002a2c840068bcd01ce2634004898d001e00545e680e7001a03b44ad809b073227041f585c909de0082004c0090142212c07780d70732271c2d281cf0a4e154c08580430c450026005898d001e00545908bcd178600243b78095065e1c5c17a80d68013003c00a800d179a2f0c0048d6500fa1792004c00f1cf6000471d8e4f002a04dc47c8dff1e160be400480630442121405280108013003c73d80011c76393c6bc8bc3008223e44c685231e162f340738005001a025c03280cb05f22c846ff8063090a00445638051014a087c2a981e906560644311825100861cd426980090a4d00565e680e7000a003404b8057004900467858e4f1af210d41088e7b0fc6000471d8bc3008223e456a8339001626345e680e7000a003404b80571fb6019406580fd1f3a116c0168f8b0c6203844ea89d714ca3dd2007c00d00162f345e1800501ce00a401780f5019203b400784910bce27644eb80a2801f001406485010c3e16ac1f58385178600a405780130a46003c143803f009e154c0da8067004e1352007cbcd01ce001400683eb015a15bc30f8385019203b42808029164203d45e1893d03ba16e42a5829104b6025400a80c4801b2f0c0308011014e003c00c800b179a3e7419c8005016601cc2208017006e003402f8e7b00b2000471d8d79086a045c4e58e4f0552151c7858bc5000e00cc2f28b21018a1e9c5b08dff1aca3c840d988f903a2036a007c05f044a003a008c03700be089400880370032003400e8bc507d6024c04e807300be000411281c500c201641458bcd000a02cc003829f165e2cb473d8e3b1af210d408b8dff04f6063407380c105f20ce44ad809b13aa3c840d98035006202e40f14035978a002c5e680050166001c59080011c7635e421a81171bfe09ec5b088f91c9e3c2c01a8f9d01b5007602c8071013a022a00cc019006e007200ccbc5014e110400c8059044a002c5e6800505f20294059803b0a0201bc02d80068077017c112800b179a001417c80a50166016403087b70c4e009200ccbcb006e00645e24037844a0be4000808706461114041805900162f340028bc5014a02cc00380370a0201bc076803b001a)) (q (ReplayFast.packedGroup 4 0x140018abf0351003e00782868033001c00280bb0011005e04d8bcc802b2154002400d801a16c2000c15f0001004e42980048023001c0048005019e000a007c013000900363458000801700145e68009005e01740724009800600145e2801f000f2f3c00083d51789001600082fa80072f2c5e28ac500032f3c7af8bc5002e2f340738005001a025c02b800700062f2c7ce83391e423c2c0058bcd01ce0014006809700ae3f6c7278d79086a08445e180011c7637fc09b897f08ba002473d88f91792006c36d800f00062f2c7ce800b179a039c002800d012e015c7ed8f210672393c6bc843504223c2c0008e3b026e25fc22e80091cf623e45e4801b0db637fc5e180cd0021003e007870b00233594031810300960052007c00317963e740058bcd01ce0014006809700ae3f6c79083391c9e35e421a82111e16000471d813712fe11740048e7b11f22f2400d86db1bfe09ec3d38075178601c41cc800f01a608cc3738011008e1dd403f8103015602da00bc3eb002e05ac0858404802f005c3598bcd01ce0014006809700ae19d407b80530a02051c02a84570a0e2f0c17c8bcb01c600f40a4849a802f039c002800d01ee014c07780ed179a0fac22b850717860be443e8135057e0ecc3268bcb038a027c04380e3109e011200acfdb01a6) (ReplayFast.packedGroup 1 0x180020e1c00b8005002a000a002c00b0026000a000c001001e2f1400287d700050016184801103f9000600c800d00022f12001c0070012))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 28, ReplayFast.get4 done.1 0] = [0x840040020000080400000000000000000a0009000000820200054000000, 0x840040020000080400000000000000000a0009000000820200064000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x840040020000080400000000000000000a0009000000820200054000000, 0x840040020000080400000000000000000a0009000000820200064000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 28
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840040020000080400000000000000000a0009000000820200054000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x840040020000080400000000000000000a0009000000820200054000000 (by simp)
  refine peel_all [26, 28, 30, 45, 53, 59, 84, 87, 101, 103, 174, 183, 205, 218, 230, 235] 0x840040020000080400000000000000000a0009000000820200054000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840040020000080400000000000000000a0009000000820200064000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x840040020000080400000000000000000a0009000000820200064000000 (by simp)
  refine peel_all [26, 29, 30, 45, 53, 59, 84, 87, 101, 103, 174, 183, 205, 218, 230, 235] 0x840040020000080400000000000000000a0009000000820200064000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
