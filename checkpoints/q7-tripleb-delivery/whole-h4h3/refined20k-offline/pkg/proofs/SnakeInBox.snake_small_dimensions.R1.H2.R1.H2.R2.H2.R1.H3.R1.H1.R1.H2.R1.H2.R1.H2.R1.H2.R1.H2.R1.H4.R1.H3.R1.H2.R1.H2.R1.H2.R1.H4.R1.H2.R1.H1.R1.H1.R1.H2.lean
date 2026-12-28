import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1b21e42c857) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a4738a9)) (.fork (leaf 0x11218f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1a233448851)) (.fork (leaf 0xde1ac2782f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1da344668c5)) (.fork (leaf 0x103163) (leaf 0x128820))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x115623444))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1742a84d) (leaf 0x12581a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea35462855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x20238440861)) (.fork (leaf 0x1da2b45582d) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19e32c6388f)) (.fork (leaf 0xde1b43584b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x87)) (.fork (leaf 0x17e27c4781f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13224444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xbc5712e0)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c634c61883)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744a893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61d439863) (leaf 0x105603262))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22c454889) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x138840))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb355f2bc)) (leaf 0x17e2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e3346588b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x17627c4e89b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc39857) (leaf 0x110619430))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x14227c4e89b)) (.fork (leaf 0x16e2d459893) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a233c668c9)) (.fork (leaf 0xda1ac3282d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x14620c11803)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045e8b9)) (.fork (leaf 0x1b61742d84b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3b47586b)) (.fork (leaf 0x1a22c448889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b635469853)) (.fork (leaf 0x10c16f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb214424809) (leaf 0xda19416825)) (.fork (leaf 0x15229c52889) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1da374668c5)) (.fork (leaf 0xea1a432825) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2844e895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x102a03) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1d232462889)) (.fork (leaf 0xc217c2d84f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x2023c4778b1)) (.fork (leaf 0x1722644a889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d439855) (leaf 0x10de14266))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d61ec35863) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4e899) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x2023846f8dd)) (.fork (leaf 0x15623445883) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xc05792f0)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19e324638c3)) (.fork (leaf 0xfa1742d855) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13e2644b893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e61dc39863) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xda19426845)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21a432829) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1be2844f81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x20220438841) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11b806)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d636c678cb)) (.fork (leaf 0xe61ac32863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b62744d81b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c23646a859)) (.fork (leaf 0x1021e43b839) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762dc598a3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c234467891)) (.fork (leaf 0xfa1b42682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xda1341680d)) (.fork (leaf 0x1c629451883) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19a2744680d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc758730c)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x37c3f8600bf1742b84f03e)) (.fork (leaf 0xf21642a849) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23a473869)) (.fork (leaf 0x14224446889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae35469893)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3446684d)) (.fork (leaf 0xda19431845) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc3585b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b232463889)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13225c4a889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61bc35863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x5a034)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1be35c6789f)) (.fork (leaf 0x19226444809) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x11d80a)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1aa334628c3)) (.fork (leaf 0xc21742d855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1111d3)) (.fork (leaf 0x1e61d439833) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21a432849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2844f88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b63346588b)) (.fork (leaf 0x10aa13) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62744d893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762d459893) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a233c66851)) (.fork (leaf 0xe21b42682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x15222414809)) (.fork (leaf 0x1822844e821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x15a2744888d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11f88e)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1a631461883)) (.fork (leaf 0x1b617c2d84b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d638c6586b)) (.fork (leaf 0x16626c49883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x103e00260))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622a452889) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1da3746688d)) (.fork (leaf 0xda19422825) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021f43a83d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb155b2b4)) (leaf 0x17e2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1b22e44c889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee35c69857)) (.fork (leaf 0x1ea1d439865) (leaf 0x134838))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622b448831) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4e821) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x15626c45883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x11e88c)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1742d81d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e61ec39863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1a233c2884f)) (.fork (leaf 0x1121ab) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be3446784f)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023fc60881)) (.fork (leaf 0x13e25c4781f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c237c6789f)) (.fork (leaf 0x18622c41803) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb956b236)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d636c6588b)) (.fork (leaf 0xe619431823) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x114621440))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x1ba354668c5)) (.fork (leaf 0x1e62dc59893) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x13a2540e815)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x120890)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xc21642a849) (leaf 0x121812))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14224447889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x105147) (leaf 0x13a26c0e81b)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a23346284d)) (.fork (leaf 0xda1a432863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422744d895) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1be36c678cb)) (.fork (leaf 0x1ea2e45a895) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce33c63847)) (.fork (leaf 0xfa1742a81d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x133836))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xea1cc32863)) (.fork (leaf 0x1da2b45282d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d61b43582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x10ca17) (leaf 0x5602c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19224444809) (leaf 0x125643484))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xbd5732e4)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19a324628c3)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x123896))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e636c69853)) (.fork (leaf 0x1e61d439863) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xee1cc1b833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a824))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1be2844f897) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xb4561234)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d6334658c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e638c69873)) (.fork (leaf 0x13e2744d81b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc39857) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2d459833) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21b43284d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12222408809)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2744688b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc4d82302)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b61742d81b) (leaf 0x122894))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16625449883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e635469893)) (.fork (leaf 0x1021c437869) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722a453889) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1da3346284d)) (.fork (leaf 0xea1b432845) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021f43d85d) (leaf 0x1378be))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ee3cc738e3)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1d234464889)) (.fork (leaf 0xc217c2b84f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722844c889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be35c69857)) (.fork (leaf 0xfa1d439855) (leaf 0x10e615266))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1da3345688d)) (.fork (leaf 0x1622b454831) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f89d) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x2023846e8d9)) (.fork (leaf 0x15623c45883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xc157b2f4)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1742d84d) (leaf 0x124898))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1aa34c62855)) (.fork (leaf 0xf61cc31853) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xbe15c27847)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d21a432849) (leaf 0x12b826))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x17e27c4d88f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x12622c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8569236)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d633c6588b)) (.fork (leaf 0xd619431823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1b235464859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1a233c48851)) (.fork (leaf 0x10a16d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x107145) (leaf 0xde13c1780f)) (.fork (leaf 0x1662ac51883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13e2444788b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc8589310)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023045f8b9)) (.fork (leaf 0x1b61742d853) (leaf 0xce595242))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c54869)) (.fork (leaf 0x16228448889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x10616f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3446684d)) (.fork (leaf 0xca18c22825) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2744d895) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61cc2d83b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a232462889)) (.fork (leaf 0x10815d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1722644b889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x72064)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x13b846))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xbf57723a)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19a32462845)) (.fork (leaf 0xc21742d81d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x20230440841)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d21c434865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746689d)) (.fork (leaf 0x2022043c871) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021842e821) (leaf 0x12789e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235c4c859)) (.fork (leaf 0x106a0b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1b43282d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14e29451883) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc6d8623e)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a631c61883)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1d632c5586b)) (.fork (leaf 0x16a2644a893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1d439833) (leaf 0x131832))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22a452889) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3344684d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x10613d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021f42e83d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb255d2b8)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b633c668cb)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e2744d893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1d432855) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b435865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11620c05803)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d639c718a3)) (.fork (leaf 0x13a2444688b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xc357f23c)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xc21742a81d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3345686d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61cc31833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x10114b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1da2b4558a5) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3446784f)) (.fork (leaf 0x10a169) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x85)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xba56d236)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19a32c4684d)) (.fork (leaf 0xe61ac31823) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17627c4d81b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6989b)) (.fork (leaf 0xfa1ec3583b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x109151) (leaf 0x1de39c678c7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc3584f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e27c4780f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xca58d240)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b21642b819) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23a473869)) (.fork (leaf 0x12223c46889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1de1bc3582f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2b452825) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a23346288d)) (.fork (leaf 0x10c163) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13683c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1722d452895) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce35c678c7)) (.fork (leaf 0xba1542681d) (leaf 0x12589a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1aa3144a855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xda17426845) (leaf 0xda1ac32863)) (.fork (leaf 0x1da2b45288d) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12c828))) (.fork (.fork (leaf 0x10b13f) (leaf 0x4f01e)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be36c6789f)) (.fork (leaf 0x15224444809) (leaf 0x125643274))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xbcd722e2)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b616c2581b) (leaf 0x123816))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e636c69893)) (.fork (leaf 0xea1cc31833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d22e454889) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x390360680ca18822024) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x14227c4d897) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x11a804)) (leaf 0x1ee2fc5b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b6334658c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc2b837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c2344678cd)) (.fork (leaf 0xda1ac2682d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x18620c21803)) (.fork (leaf 0x1822844e891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc4581300)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x202304588a1)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x122814))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3ac7186b)) (.fork (leaf 0x340580a012223846010) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd214424809) (leaf 0x15a29416825)) (.fork (leaf 0x1622a453889) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1da3346288d)) (.fork (leaf 0xd219422825) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13a2544681d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x104a07) (leaf 0x13783e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1de3ac738e3)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1b234464889)) (.fork (leaf 0xc217c2d81f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1b22644a889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1d439865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e891) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x2023846f8a1)) (.fork (leaf 0x13623c45883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae324638c3)) (.fork (leaf 0xba16c2a81d) (leaf 0x124818))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e2644b893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61dc39833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xea1942a845)) (.fork (leaf 0x1d62ec5588b) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d21e434865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x20220430841) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb7d68236)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b633c6588b)) (.fork (leaf 0xd619431843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17627c4d893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e43a869) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1762dc59893) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e234467891)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15629c51883) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44680d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc7d8830e)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1101bf)) (.fork (leaf 0x1b617c2e85b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c64869)) (.fork (leaf 0x1a224446889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd212423809) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3446688d)) (.fork (leaf 0xea19431825) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2744d895) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61cc3583b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d232463889)) (.fork (leaf 0x10615d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1422644b889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1922a444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x11d88a)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa334648c5)) (.fork (leaf 0xc21742d84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b2354698c5)) (.fork (leaf 0xf61dc39863) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762b45588b) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21a432829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x110a1f)) (.fork (leaf 0x1be2844f88f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043e841) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb5d64234)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d63346588b)) (.fork (leaf 0x1021842e859) (leaf 0x12781e))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762744d88b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23646b899)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1b43284d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xca15424845) (leaf 0x19222424809)) (.fork (leaf 0x1c22844e821) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d239c718a7)) (.fork (leaf 0x19a2744888d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc658523e)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1c631461883)) (.fork (leaf 0x1b616c2984b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d638c5586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b635c69893)) (.fork (leaf 0xf61dc3a873) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722a452889) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1da3746684d)) (.fork (leaf 0xea19422825) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x10213d) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021f43685d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb1d5c2b6)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19e334658c3)) (.fork (leaf 0xfe17c2d857) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c456831) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21b435865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f899) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d639c718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xc21742a84d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe618c29833) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xb215c2a853)) (.fork (leaf 0x15a2ac5288d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de3446788f)) (.fork (leaf 0x107169) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14624c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xb9d6c236)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d636c6584b)) (.fork (leaf 0xe61ac31843) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x107151) (leaf 0x1be35c678c7)) (.fork (leaf 0x1e62dc59833) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xae12423843) (leaf 0xbe15c0f817)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc9d8c240)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xc21642a819) (leaf 0x121892))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a224447889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x130830))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1111a5) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da374688cd)) (.fork (leaf 0xd219431825) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1422744d88d) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1ea2d452895) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a232463889)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1de3ac738cf)) (.fork (leaf 0x111197) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xf61cc35863)) (.fork (leaf 0x1da2b44682d) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be33c6388f)) (.fork (leaf 0xde1ac3184b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x5702e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1be36c4f85f)) (.fork (leaf 0x15226444809) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xbdd742e6)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2744c895) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xea1cc29833) (leaf 0x106605262))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762b4558a3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4b81f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021fc3783f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xb4d62234)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d636c668cb)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762744d893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23646b899)) (.fork (leaf 0xee1cc2b837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233c66891)) (.fork (leaf 0xe21b43282d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1322240c809)) (.fork (leaf 0x14227448821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11f80e)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x18e31461883)) (.fork (leaf 0xf617c2d84b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a625449883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c437831) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22a453889) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x19a3144684d)) (.fork (leaf 0xea1b432825) (leaf 0x129822))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021f43a85d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb0d5a2b2)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1d236464889)) (.fork (leaf 0xc217c2b81f) (leaf 0x12681c))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22844c889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae34c63857)) (.fork (leaf 0xea1cc32855) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c456831) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f89d) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623c45883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x11e80c)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xba16c2681d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea35469855)) (.fork (leaf 0xf61cc31833) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x10f1ab) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be3446788f)) (.fork (leaf 0x1d21a432829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e27c4d81f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14622c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb8d6a236)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d636c658c3)) (.fork (leaf 0xe619431843) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1a2334648c5)) (.fork (leaf 0x1e62dc598a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x109145) (leaf 0xba1540e815)) (.fork (leaf 0x1c62ac51883) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2444788b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x120810)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045f8a1)) (.fork (leaf 0xba16c2581b) (leaf 0xced96242))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1a228448889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b635469893)) (.fork (leaf 0x108a0f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a23344684d)) (.fork (leaf 0xda1a432845) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2844e895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1be36c6b8d3)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1b232462889)) (.fork (leaf 0xc217c2d857) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c6786f)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439865) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9611421803) (leaf 0x79072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13623445883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xbfd782ee)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1aa33462845)) (.fork (leaf 0xba16c2a84d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16a2744a815) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235469855)) (.fork (leaf 0xee1cc31833) (leaf 0x132834))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba15426845)) (.fork (leaf 0x1d62b45588b) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be344678c7)) (.fork (leaf 0xf21a432849) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2844f81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x20220438861) (leaf 0x139842))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb6d66234)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d633c658c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021e43b869) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e62d459893) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a233c64851)) (.fork (leaf 0xda1942682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x13a2340e80d)) (.fork (leaf 0x15629451883) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc758723e)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a632c61883)) (.fork (leaf 0x1b616c2981b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1722c454889) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x10813d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb2d5e2ba)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d633c668cb)) (.fork (leaf 0xbe16c2781f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e2744d88b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ea1d432855) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda1ac3284d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844e899) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d639c71863)) (.fork (leaf 0x15a2444688b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc357f2fc)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xc21742681d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61cc29833) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x10614b) (leaf 0xee1cc2b853)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c4784f)) (.fork (leaf 0x10c169) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xbbd702de)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba344668c5)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c6985b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1a233c668cb)) (.fork (leaf 0x1e62ec59893) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e234466891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e23a4738c9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xcad8e240)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(bitC h 51 0 5 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24644dd8990877b1dd454887a68773248411b43ab84aa15d21d3c2b1050d0c7e56287e50e5a0c7a1d2c9a30cde1a5a18fcac50bde28d43a54319863e0c6411a436d86520db21d0c2450eda1bfc37c439f94f229a21cec16f072d0e6e12286ff0e521be21ccc287164e0a021cbc3f107da08e21cac1f9158d0e460048a4d15162ada1c7ca75150a29ba1c6c8d716fa236a1c4ca7914fa0eba1bdc9e113c608da1b9c8e711c208ea1b8c58b046206f413e436f936226f456d436d864608d21b1c13d027e08e21b0c39b073208d21aecacb128e08544a5435b87220e3c11a43599ef63e2a163c2c71b750d5e1638db886ab0b1c6db4353858e36d21a8c2c71b6505760ae8cce86970574666434782ba332a1a2c15d19910d0e0ae8cc684cf099c660431584ce32fa189c26719790c461338cba861f099c65c426984d2328a186c26919410c2e1348c9e861309a464e430784d2326a181c00b19250c061528c3c85ef0a9461d42f5854a30e2179c2a5186d0bc61398c1a85330a6460542e98532302214dc29b17f90abe14d8bfa84d72fb4157826b17bd0b861578bda85bf2b042ff42d9957e0c0a049cabb01250b5e4c48b8513190b5642189f285a72b0c05782d188c604ba167c39704690b2e0998ac2859337344228dce858f36bc0008db0858b32943818ca6858707d45634183957e1c3c0c142c1958604bc0148134857b090c486892515960234043429d93ca279c11b429587020fb417d83e684ef304c60a826f8c5e2b22134cc97048a3262133ccb50e1e32da132cca51626329a130ccd119a606dc563415d998609246624125990632045868c568017002c63e8c6c80170af409282a5187e0a7c618829d18420a64608815d04ca099c134826f04c2002c7c48f871741002e0058bae84c309845de426f84ee2f1a134c26f17a9099e1348be484cb09945fa415d852a300a092c2a5053e09cc14c829b18a631546208c43187a30b46178c23183a302c5fe812504d6099c5ee8bdf17b22f340ae8bca824b2fb45f3812515850af6152829f04e6319c6348c57056a313c61e8c2f1836304c57c8c14856b315c6208b0518850abe1578bc9047a2f2a157c26717990a96619824718690a7e139829d183d09ce14f82a504e609ac1338bef17e22fa45ee8bdf17b22f340ad8bca854b0a6c5ff429f8532303214ec29d05360a54600429d8532303a14dcbf700062fe214ccc050486301a14ac26504e62fca132c26904ca2f8a134c26f04d22f4a137c27704de2f1213bc277052a3e1c7c28b9e852b002c5d6427784c22eea139c26504d62f82132c26904ca2f42134c26f04d22f0a137c26f04e63e147c18b9c84e7002c5d5426f84c22ee2135c26504ce2f3a132c26904ca2f02134c26904d63e0c7c08b9a84d7002c5d4426984c22eda133c265177e099c1348f7f1efa2e5a134c00b1749099e1308bb284cb09941338f811efe2e62133c00b174d09965da8261957e2ec2005cabb174500260048b4f0015096e0048b4d001509560048b4b0015094e0048b49001509460048b410015001e0048b2d001500160028aeb000d09260028ae9000d091e0028ae7000d000e0028ae5000d00060008ae3000509160008ae10005090e0008adf000508f60008add000508ee5608abd15ad08e655f8abb15a908de55e8ac115a508d655d8abf15a108be0058ab9001108ae55a800a84472ab4005422193a2002a10fc855000d08764298006843721440034215909e001a100c84d000d07ce425800683e3207c00141ef9032000a0f6c813001507ae408800a83cf1c8c00341d78e42001a0eac71f000d074638e800683671c6c00341af8e32001a0d3c717000d069638a800683331c4c00341978e22001a0cac6f30005064e377800283231bb4001418f8cb2001a0c6c657000d062632a8006830f194c00341858c9e001a0bec64b000d05ee308800682f3183c00341778c1a001a0bac60b000d05ce304800682cf181400341658c06001a0b1c5d7000505862ea800282bf1744001415d8b9e000a0adc5cd0005056600385c9000904b600385c7000904ae00385c3000904a600385c10009049e00185bf0001048e00185bd0001048600185bb0001045600185b90001044e00185b70001043e00185b50001040e00485b3001503fe00485ad001503ce2d1800881e3167400440df8b36002206ac597001103262ca8008818f15cc00440c58a2a0022061c46d0011030618a8004817f0c4c00240bd8622001205dc30d000902e61858004816f0c2400240b5860e0012059c2d90001028616b8000813f0b54000409985a6000204ac2cf000102460cc80048113065c0024085832a0012041c193000902060c7800480ff0634002407b82ca000203cc163000101de0b0800080eb057c000407381920012038c0c7000901be062800480bf030c00240598182001202bc0bf0009015605e8004809f02ec002404d8172001201dc083000100e60408000806f01fc000403580f60012018c079000900be03b8004805b01d4002402b80e60012014c0710009009e0378004804b00bc000402380560002010c0290001007e0028027000d00760028025000d006e0028023000d00660028021000d005e002801f000d0056002801d000d004e00080170005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x29f453c8521094d13a600084e88b73090c05680868b6f090c0468385010d0f0e12183c28b6b0fa457d83e28b671a645ad869e8b632b243c98b5d0f210f461e88acc8197091c06545af8f1e2b222d6c78d159116ae3c98ac88b53001c40a45a78ea22b121d7c3af1595167e000882284b7096c2cf45a592922b2a1c8c9c107210b6e00082da8b4702c456086448b43252c565459d893e2b322cdc24502d10eb61d68aca87630ec456543b387662b2a2ccc3b7159511be128846e876b0ed4565459784921c922cac243010d164e11e803283f707ec5634317800a0c5a2c1c4a71599127624e8acc8947128c56644a189422b320fbc1f7158d078e0f18ac483bb0774562407d800601f20ecc1d91589077e0ef8ac483c307845624581848a1be2166c007059915e63a48ac48aef1d3c56245758e962b122b9c25b155d0c2e3c58ac8826304c4561412f825e2b0a17ac2430c35002600485a88097012c2f98ac485370c2c17a8c8b024a32345618c6d18e2316c14d8c4101d6310a17ac2f518d9076e0ed8ac48667267433782d6865b0cb419982348ae3039c07182348adf1f84316869a8ab32b1c0d881810585154e563817f040607fa2a7cac305760194097454b88ea08d22a4c0090b0a16a209ac1351585151e5138b83143d144e2898bea85eb0bd463a441d883a3d3a2a2c41d1e9909de13b8c16869b0d34613454395921ee43c745419e522924795436b9c3e0dac710453b9ab21ef46ad453795921edc38087928a6b39bc4b28e708a63268c24b898910d208da296c2c1047114ae00282388a4f365414f8d928a4b359c6ac8b291ab5148e70f88e91c4101de03b8075058514861768aca80db01b4561451d95960e5c28c451b9366261a28ccacb06fe10bc1db451781d2163414441fd83fa2b1a28aca7714ea2b6a181cacd14f229f456582ed093d0bde56682ed05e3155c24f42b98a02068426c42b58bce2282152c7290e5e08da14fc2b9158509ce1198231046909a63988733046d099e566847109be127a132c23d0bb5057638587b70f5504e656182cb15f604e208ec3ef07d62b62005c2650a2a05741338299196609a417b82f1001609cc14f82a51926325415a811d1886320c3428c14823b306c617830318823204611811d15850c0e61e8c2b187631446318c6d18f10bc61788c4b0606049462f42f78606049417b8c6318f6002c64a451584c23372132ccf119de145466f826519c1145614c8caf062a0d2c186c26119b50a66186851505ea31ec14c82f718c9145664882f518ea31b217ac29918c2317c15a829b84d6311a14cc26b05e23132135c2f50a2a145c14c829b0a2609aa28bc277183114561a68c288a272b0c5f3806d17d114466d080071b45143e6ed80051bb914366f4887b1bd5142e5618eab08ce3aa2284cf1f146e3c8220ecacd0839141e7b5825b1ed90c067b980091ee90bde1788c5106020d3414f8c2c85e30bdc283827705e1141e1a68c2a8a072b1c103806107290fde1fb84fd8772299a1a6cc23016230920fccc8119061b9c370823a80a317c455d805083eb2b1c0fa808103f10d26565834d06920eda12ac5ef1346095227ac23b09e7091c11c44e985fe0cb416d44e78f721edc1b944e58f222b2226aca0b13f9134e77e84ad1dfd133e1bb8375047113265338b8d14dd0b3e1c982ce898f2a3c4ec8a66816f0f7c05b83e4898b2b140d584e303b912fe3a68ac4897b21bc43a823680db01b4563447d959a1384239849e81b3035c06c823488f711f423d82348977251c56544b98aae11c42a644ab92ea25e411d44a9856206741cc44a59366270456d449b8dd21bac56d43b992460ee224cc863046d125e4908496831b063424bc863131112563348923131110767a48f4b083a29ec565448f86e608ec41288a6890f2c540fd447f8f8e2b6a200ca4708010f3e4ee89db046d07c61b988a283df343469141378e1a120a011c1371585008601183cf005a008423f8ac6831b07bc0f888a0830f061c0c68694887f268c21f448589662b62241ca9106f612064fb8b7d13f507560ea8ac488ff2b0c158813888db2b140cb81d50f5d094e79982531e6911ae591827e88b721744c743f39cde0fcc73844559dfa3bfc5058a0d047502c60588ac288a3390c72b444d9d6e094475c44399eaa10e21e7c3cf005a00840118ac702672b0c1588132888f075c0cb89f8887f19bc42e898a833306647af443983323d72215c42b159510de5458a8515b50bbe1778acc886b2764216ca910e1627ca0d7cac50e9a06bc3a541d783ae2b1210ec9f5172a27e20c3c187043907560ea81b30e91087610e823a832f065c56241d783ae07443a443cf95f62b0a10ec3cf043a227a1eccac7072a107c2838a3510ce0f62215c3b316660ed21e7c187079d109611d837310b62094452441f958e14041ca441d9e92157c7a5425591422dfc44f41999eb209547ad4197832e06643a44401946a217c1ec43ff8efe1df411b43fb86f6299a1eac91f07a90fe64728a3911450fde3bc8777046d0fd64ec8a9113e50f6e334869687b3276451443d7845209f21eac91d046d07fe0ff8ac687a71fb45644189831206cc11d421591c6239456d418d831a0dcc11d8215113d0f462518b3309490f3e10a823a879b23545bf88d287971f941d243c392461de4334861a8783)) (q (ReplayFast.packedGroup 6 0x100e73784031ce11abe56282390b9e010c32046ad958a1c043aa85768d573b7477846a995861a9e057812e8d4b0c341a546a39a6234e2347c2b1050112ae73784ab1ce11a36414859e8d170cc419582348d130894113823485470a8c1404687851e067414041a5834a079c10e46859b7a0bbc6df467f9b7a20bc6df46778f6a19da33ecb55114d191e3db86468cf70744272467995860ac409746778f762b6a33ace671cf919ce1588667836a09f206dc06901b50f5e15683d6818b031456c4665854a2882331c843148e2372330c28f0951197e3dc823a8cbb0acc56c465b855a2b0a32cc331065609ca32bcd391a9919563dc86390f59192e2f588a30c9605e45ac869c8ca7188417a465184fa2c64141417b8bda228c0bd84be8c9f138415c44f789ee1362326c9ab0bde18b43f68696851b0a3415083988abf2a0c2af8aca8c9705e40ba86988c931f7c31587da8c8f1c2c3d7456b845215aa322ca410c8728b451446358aae18d2320cac503ba2c440f1463d95960bac1f685988b870dcc3e185c28c771794132463788ba034c213462b8e561c9c11b45e78bce09922e5c5710b95063e565862b0b5e063c2d045c78f622dac3d6456b81ba171a109c5670ad6299a106c20d04260e5a243cac7090e0e5231ac55f14d1152e239854a8c632b2c31285cf011e10aa06dc03d01b6067c2c9462f82de0782314c2e505b518961018207072d17760c0859a83b3076458b81da8b9f080c10382388b9b03a42e5c45d084d17262ab854c8b8f0aac147819d0511157e2af8acc807f00fc0dc85928b8b0cd419b82348b8708543df83728b8339f473f83f31cc6391472745bf9e020d5a2deced91de516ee76c8eec869b3b2c74f834c8b2339d4744456d9c96397a293ce251c750b261648e0e8a2737ec70745119bf63852286c5110a19143e6af8d728a17357c6bc4509860e3522283cd351a9113d669a8d4e84c30984691449f99ca33fa06bc0d719f111a66728cf888cf0ddc78185cf1dd50dde1a885cf1ddd0d461bb83510b9a3b321bbc50b1db50d461a1834d0b963a821a1c3430b923a2a1a1c3430b8e39da1a1c3430b8a39821a1c3430b8639321a1c3110b8238f2188c2e90a4e389a174c2c90a1e3842164c2c905d20c441a88dc485930b246fe42e986860ba42df8d8a86870d0c2de8d7486870c3c2dd8d60861f0c1c2898d4a860f0c1c2848d36860f09842838d2484c309841a18d0e84c3035c1878cfa81af0c1c1308ce68067003c006823d00ce0c6401940878486035c0468227010d0dd61bb88ef11ea0dd427a41378242044c09b441d9536191a1bec46906f9026e234809a860b15b418240978ada025a029c59100a509ae13585dc855f09ac63882af093e3222183c26b060e119c639425384a610722eac5d50839176612985d88c4717542ec461f9df63c3a30dcef91e1d186677d8f0c8c2f3be478646159da63b9a309ced31dc9184674a83548c1f39ac741460d9cda3a02305ce6b1d0118267218e588c0f386c71846059c3a38c2301ce1d1c6517fe1a38e06858f35fc16345fd9b020b1a2fdcd571ad517e66aa8d6a8beb355c6b645f39a563502005c00b1a3517860058d188bbb31c4183426b8bba09ac62445dd988a3172180cf6306010d2e7b08300862b3d8c7b3430d9ec23d9a14cc2991a050b8614c8d0080170a640058d0485370b8467442998bba0c341a5831505360a6465845dd85c233b22edc2e119d50c067b2830083333d5c0cc441d9e8e10722eccf45083915167a185448baf3d042a242539e3a094a2eacf1b04a50ede78c83b68ba73c5c1db43579e2a0d5a2e8cf1306ad173e76b850b8b9a3b221aacea706a90d4e7528352889b3a8c226850b1d6111362268ebe8b9b172c2e68e9d0a163ab22e6c44d1d75172e74385c99ce6171e72e85c59c92170e71c85c19c46149e706850f859237e21a3cdcb068d0d166e483448627371c189450d9b860c42164c3510a1a143c6e082c91ba1143e2878dde8a1b14346f642c79b220b1a184cd8f06110bce6c682f28a23362417443518b7e0d442888d870a4e365a288c5111b4916fe6b885bd9aba16ee6a385139a66142669085079a160d0e67b830f84c2338a183cc87055d098624f826106860c3c6548c85060d09861308cd4893f31bc233cc4518b109de5ec827686b32f5c13b430186b20c042838f7086030c047bc435986b2119c2838f6e88cf0c047bb425384a63cc42848f2684a7094c79d43b7876e3cbc2848f24876f094c79c435786ae3cb42848f2286af094c79b435586aa142c75a4355889a3b0a1a9c3530a163aca1a9c44d1d810d361a6850b1d5d0d362268ebc868f0d1c1a682c91bb10d362878de6868f14346fa4345868a0d1c1648dd6868f143c6f243458a1a37ca189c313068a0b246ea43458a1e378a189c50d1be10c4618883130592374a189c50f1bc10c462868dee858f0b1c18885271b3d0c462888dac86130d5c18485271b390c262888daa85e70d5417985271b350bce2888da885d30d4c17485271b310ba62888da685c30b841a3829b195a0c4a170c26119b10abe157834506220c2465542af84c2335a13bc2f3069a09dc17482af05c2144a04fc4671585025604f8acd1596025405083b7073a127a0b4c245036206040b444d590721352290c00110da20fc41144a7959a) (ReplayFast.packedGroup 6 0x212e0758ac29047049c4f2873a8f231bc43a94629865a08d42a586288f0711d4566418f831e2b223b0c82315911cf62af87908c5f18bc56245a590b61692363c7e10d8d15ae2c6856a8e3b1dac564403f865200fa086c12702191b4e03286d2899f23bc26788f50e7918ce25b878289d311cc1c082e509d116862d08aca8c3b1c7456342f58ec2187431982f489d71104275409384de024a24fc5db093d212656180a30269211e43c8877046d21065478a7090772b0c0118b070261201656182b1100920de51a8200906b29e453648338ed629a2418c0750b3920be23d82da905b1bfc185482b9d220d4a413c0ef04692096100823a90471bf43db85aa904311dc23c8234903f117c213410d8242044c3af810c903b0384072823490372b0c09a8af30045184630886128da7033c0cf86d2903339e440bc7371d1a113240ac14b1585204e561806b0265204634d8b510d39203e6418c8102962b0a406c8710fdd202e70f8b391c4116462c8834c90132b6427d8209072912664348498900f3bc476a8edc900b01ac098480380d62b1a3d8cac7036a1ec23ffc73113ba287a3fec85f146e28a20f1cac503c62bc40f0455f8abe2b223fdc7610c7e194a3fbcac3055a04d216aca4705a91f8e33486210ec21f8a05ec0bd04711de66a2853b1a9a358a38ccac50bde1c62338c6710ef11fbe4c88b63130d0c9e1938aca8fd32b243f685368fcf245c48d82368fc7246c31f82f48d87137436145259ad214946a28d4c8faf0e0c2b384b88fab0a14581827c8c530bfc1c086288f9f1fb43e347cd81ca164a383c90d0e0d1f2e2f182648f93027c16047c7934617bc34c47c5921a26744c447c381c21eea3dfc76307f5121677e8eff09a612123b2cac5051e0772381c37b0ec905c60b8870315891eee0558594819b033406782348f0712d411c8a0b0f051ece39a8ee08f63140416147a7934a1a5a3d2cb2f07651e8e3418681046d1e8656582eb0f251e7e0978b0102611e764d28999076516d642285b48f2b0f9459a83e28f272b2c2cc8af707611e46565879105da2b323c8cacb088616623c7c0af07c91e363f0862d0d2d1e2e3ba8a9114e50ff600183fd04711e2653c830a8f07000c11d47819082167a3bfc0610e391df656381fb15e607f23bdc66f0ef3268c4c44777946a28aa3b9c02702711dc64d28999075d1da6431859e879717bc1e54765951e29ca3adcac502e2077a3abc7df0fc60772027c2cb009e04ba0b8c171159913de27b82c1016e08e23aac5231c511d4e5488a6689ef2b0c09e80a50269136e26d84f68ea3118c05783de87130e243a7c2ed15991d360ed808503b91d2e42e87499346262a2dbc0ad0b6d1d1e0d481da87f72a441fd474595960eb459d83ae8e87269404f840b13211cf6124823a8e770bbc37b859e85370b1467a8ac7158a3384358829b19fa34422eac5410ba90dde37a835904ee19fc16283768c231bd4308434d86b21bd41a645bf8a8216fa2e8c5410ba10d4616283590dea09dc33f83511de5113637a844c8bb70b142ed450d8cfe1432189c67f06250d1633f83448bff19fc2ff42e1858a0b8239cc2c505350a66162829885d30b1433f827705d10b2613b82c50cfe0b22284c2c504ee1422187c2c504ee0c3a188c277058a19fc1888e3a81af09dc16280d684c30b1413b8260824b0b1413b8124860f0b1413b83071a9d17ce00585f28c47150431142538a82094a2ecc5410bb10ede2a083b68ba715042e9461586b21852309c3590c250d4e37a835286ab1bd474b83548e6f0d64767473586b23b42392c9ad0ae50bbe41782ef159500be0ed802f03c11c8e1428b0b050d12ee56582370e3e20a425d41bd837a06fc11a4721958a0a3c0d581da8b4b20fc34645a18b4a2de42d0471f9226245411b471d83ee2c740ff46cd95960dfc1cb842a86eb387c1ba8e20864f2674366432186420c9c11a471b959610cc21542af9596391c1f982ae8e331fb42ba471784ee0b1467a82608e2b21cc389c9bb13251c46434870793322622382c36b1c2637dc6ff46f38332175c21c86f28df71ea45b787a68df309a450f46f790b6218411b46f18eca2b22332ca350cc917863ef8ac880170b142f086f719e61a14378800a8def0b8400546858d62337a1accec513be3b1a162cacd194a329c1ac82c515910d660b88ac484ef09dc2f883588cff19fc3428aca8deb3a6c4d78e988de73da418046f185360a62343c0d105621a1a377ca9113b229ba376ca6514c627ca36dc1b5036e2882317c2030c5d198606886608db31acc31e82388daf2a444ec8a728dab209441a859e83e707cc4fd439b8866109a086c237079e1c341cd4101821a04041d746d3807a164a368c26f0c5a0ed2367cb590d311b3631684ba843f27645238a91107227f410f88dc8d9709bc316842a80bb008402e85928d8327645488a470e161b044fd46c9958a17bc51a82a5035d0806451820111411b1e3f987ed0502067456241b3861606cc2d741798082164a0bac17902ea1a520f9c1f313e51b161588ac28cfb19f445446c389b62b62333c2ab0ccd1b060f387ae8d7f3c2c7748ef08d7b341c10c8d0889d713ac35dc55d04b50abe727826b9cc639e2092c26b024a0aba35cc08f0b9d1ade6ff8e128d6b2b140ce86ae8d672b2c04783f108551ac6683820b1a11))) (q (q (ReplayFast.packedGroup 6 0x1243b249cb85760b4a4e4c84d117d0d9e23481ee8097012c02488a0862f0d9c18b49c78a6a3bfa2cbc7b70b2d27162b887ba93871c3c0ff49bf83de34ea16cc84505b126f62e781fe937307bc28349b78e16283424049b58ba226c62a284388a4f144c2678526935b38a44cf8e4e935310dc53942f39aee0bca4d0c8d7073d05560aa8ad88a9f02bc2a7498f85fe0b6a29ac4b5096e08e2233ce511cc614d42338e78819f029440d403f80ca033c01f470993b21cb43bb46fd8dfa1c242c0422d845a17724c1c70b141a27d23cfca7911650dae057879e85930b24174852706d637da4bbc5130a4d20a64148780906729e4419418f831e08ea4b8ca910de91dde42f877692cf1c2c4fd48f1958a17bc51a81ae91df160c251855f12ed2266074867282e705cc34d46f3876e1bca1bbc2530a8a0dda188c903062112ae252899287fb39bc738840307fa12aa408ca9705a91a9e22e86a68edf204434e85f103b51db65648a79121a22ca02dc76d0ede12ea010c02100b5222616485268e2f280c5048ada8deb260c11b46a58cda179434b428585160a84142467f91de08ea2ebc28b05420a022a0c9031376263a151c28b0545119e1f98e4486ef066421c86a486b33ba477888f08687175c21c40eb911203ac4b3834286af259c0758716858b259c075888911320dda13bc88912ce03ac44c8541058a0d6437a867f04ee119c1ab43519112259c075889906a1149e44485268c132224304445191121142164c0eb12ce0b22284c0eb12ce1422187c0eb12ce0c3a06bc0eb01ad0986075896704c10496075812483df259c0f7430792ce03ac18345f392ce17ca005c967001634ac6a1419992e2066221cc9710871267e4448e3e9337259c694499792ce349a4c8c8891c810c46438831093070f3c4bec70d13e5016e02d85928cbf0d740c440418f6e197a019c0410065028e051813092ef05c41854849854e051c4244311933a19bc38940c78cde1f6a062c4a3018a167406384a285d3259c44480eb05d2149c40583108de725c42ec86f292eb0e0c455497390e2262a285c5070a160bca2f3c62b0bcd24461b6891088c311840044835921a20d2405c80b1c1525c67a88a991ea514966a9852492df062433d496d93b229ba107c20d041e04724b5c5570abe18d45ca8a6c8cf71a6c5a9869e83cf079c33d496983462b1a0c4c30b031216ba2eec16d0bb9259e68e86f11a3d25960a88130806300c411c49618f663bd24aec86d10e608da022c4430089143e56682ed04cd1436287850c92b32b341768958810f02b41c2808689d70a44275495b855a207432849598aae160a4abc66d134621a44c5495585220472022c045069d254e2b6859092a320e446c494f87ce2bfc1f449478b1e251a4a6c2ad01d21942144c2ad03560a3c068858b0511252e2e7894982de077a4a3c0e90ccd24ee49d80eb9882310c0758ac2928b1cdc70b4941946e160a3b4c9170ed124f611a80ad07bd24ee0928c6c9273179443489a3114d160639885808e8f2b1401e8746926f012c02488a6926b02c41e149338cda18ea498c1710b5524be33880e9158524b61798d631aed133e70f84cf1c4124ae1c0823487c30f7c59d83e0923b24745334929855e205a493c16d0b3924961d7805f0b310bce44c82f2868722641a1450d91321432184c899061117f644c85fc858f226416342e991320ba2164c89905910c4644c8310923b2dc4538491b87020bec16d491593b2291c51449118a96137c26c490f87ca0f8c04f884511b9242e22b814f027520b6564862d10592426155827c8d73039c03285928aab16641d982e70d7115462a8855510b1232e4d184951196262212dc55504b5241e56180af0fed24061c38911159523fe217837f084d23f61dc82450c5123ee1bf838705ad0e7e486839e91f32b0c035867891ef246453346a39ace149429d86a291eb2b0c035813891e7387c47a8e2091e33c1c76a85ba91db3c1443acefd1dfe283443a45778b4e2d542bb48eb8fe609fa0b8c1711591116e4cc845a91bf2b3413384df011302242c1445b9376116a46bc76d0ede08da465c66d0539230e3868580917f219c38348bb946e219c51048b98d0209a232dc65b0ca122ce3b186d6915f21c41e048ab8bf6299a452c55f0aae29ba44fc0af08ba0f7a371c6dd0dc6115244ccd850fe6360a14cc29919ea33f2444ce371c6a0e1c4888aca90eb3bf43198efe90df19ac31d486382ee08ea28fc55f0a3e29ba42cc209040a2b6242bca2916da287a42acac308ba0b02416cac914f21fb43b6882c8b3709cc410859a90a7338424f8ac51a22344c3588cf308d1037606e828f08d711ac14047bf8002048c13987be8a6b39e473d85351cb615b2412c5fb013e2cf43f745fb870e24345654217830a2092107c20f042e0e5a13fc27f160e0a122fac5fb0bea35646ad8d511652351239ac67104f918564cc890d1325184e43c8a20830b1a640c286968a5b004400982cf05fe11641ef444d95860b3c22e80b70a590d561aa844c86270d5430942f385e60c4a170c2e11a290a6614c8d16889b1cd430a434d8e6a3b8a1a3c44d1cea3a3a1a1c34d0cfe09dc1628342868b0d1433f83471c1121461a28e048e6f0d14701444d889a1cda1a9ce9306a5209e0768826909f03ac561484d81d62b0a3f9c7f31591) (ReplayFast.packedGroup 6 0x222c1b9888703092aae17783ae8a87150c5644aa9958e0ac428147198dfe1c62553cac308be01ac0274a83959610cc04683ae8a87189c2a1486b90d609a443741478552051c166469f93b21a7a015c1fd00560b0a511ca831445218e43181f7962e07da01ac925006a1662552c273103a19ca417c82f046920b633b875d0b8d1a7e523887110ad004e009801106c2159c1ef45b38b661a7c34c826f135e0eba326c09f08ba262a25dcac9159629e4326862d105a19b433484ba87c7211442183e295471d8c5488a6e82872b0c0a18457026916fe2dd85be836706cc1794aa1813e26ec1f24a9f9cf6205a2f0c26f0bc20c2a54ec26f075d237e56682ed11bd009e01680270261021603f80850c391e263c48ac894e3243456582eb14e12a6e56180cd046a019409c4a9590ce1dea546c06d11a51a06341868115170dec11b83b90a410cce48683328aab18942aa4a8984062a2208cc11902360772544c17f03f9249e4938acc80472b0c09e80228f77033436987bb04690e464008390950f1c3c3d54a019dd23b7c77883591e1628022accac70a0201ac2ac4a85888a13b2541cb93144120ee3f9828f0d2d017e02f804d07c91e9656587a507611a8e69c8d530d451d2643387488037006c00a80a5072e0f92038ca83107601c402b83b09507013402a83b080e726ec438884311a50166039805907612a061728acc81970fc4052813d01950c1e51b8a3503c106ce49d85db19fa274469d830703662b224f4cac308be03a447c45a184de02342d0440f958611742e2840f0156206a0bec17d0b8d033e561813d019d0be617c8efc81532b0c05489e893ff27fc5624a7f816204c23e0c7c10b8529166fb8a448d7b0ee453442119a0e342456386bd042129f6058812e8ea71dd43a9440d80fe02143be43ad876224041d883ad134610344c4474d8c821d3401844c79232131a47bca8f11ed29ee46c88810a4129c62fd83ed0f2525261cb879292130f9404f88d280c7081c0318486904f209c34489088d772b141cb8625129113b627686ba9497217c51b84e112290ffe1ff8212811302242ce48cf86f6230a28bc2b10a2d218e14f88ce87270e4c525465d88a2182a150c2a10cb9156615d8558840308044314a598ed60e7a051cac301462962434c1b50b1e1362108c21104710ad643482b4836306e40d84a61810602443be48cf8e1e0b0a1b5cac300d60aec1b548c9919e23244fc47a98f522dcc3d54a118aca2b62230c56508c10dae561846306d506c60d88234869734bc69c834b159116964f085a493df29b45ca8a6889ef2b0c0698ac3057602bc22e84f68f2f09a44f744af990632040a8880f095e1e5a4fcc9fd16d627e23c6c737142119ae335878c94b3054411c47af8ff21eba52bc5eb0d3125b63ba8a9112d929565328546802f005c00a80190d5d294e716860894a3143429d8ac88a132b24284853b0a19293e44e8a28939b2734562415f82be2282525c32b131d292611980e10ca12916705852312ed1de669c8778862b0c541804a418fc2031a011c0a5004528f61bd878a8f2f1e5c6414a39908a210c44f49c5866a27142e24a278cee13921a9ce7906a507a60f481e0944b06ac06e4a1990a2385a50bce7b06a51e3e2b3878e869713d40d9430d861a0d2a4d5c75b0615207e3bc82f28f1b26ac2f2878c86370c6c40f4a13824a11a2508ce17141f38b449749ed8152165228bc2730a2d266e6fb8510933339a473e499788ba1bf6057881a8a23144429189ce88733c1421c45559596110c2aa45fd93ba1d9c37e43458bfa0d12163c2c7068917fe2fe85fe93230b1c2ff431583320c52186c199061918264c886089267264472a492f9322394a170c2e113350a6614c899a9237344c4cb43d793da0f5a02dcb7100b5243e42e892e90471e5448747bf822a1efa384ca470e110a2611482888e77048c41147178246049c39d433b90f60cea19cc87b067108b623c822c88cf21a449942af85ba246a0d4c467055d00de0268037012500ce0d480328947128c56644b193321c4a17cc7171dfd0b6e17c82da895f12c42578238938f271c77e40a3958620540514a0790e2287a424c84915851d7e386875f0f55198e4dd8662940b19a43368236901b058411b45d1937620320f7c1ef09e90dde2e985d106ed28062e9843884d709ac1a949ff83c22bb40ef499f8fe6190214dc29b132d214e429899686bb38ac4cf41b38a76358a0c7cac906ba016c0d9818e8fe32b1c67a86b105d11c9651887f10e4915166418151190110e612985d10332151418a8439060127c6566858316221282019c0e5006517761ef84f7108a09241b988d88337066c2ee479b827e081c03e4797990205560a9815483e701043cd879703e527be1e785469397272c56149ed8452256c0c0859a8f7702343dd44f39dfa3bfc22a84b7096a13ca2cdc0e101ca20740b6859a86d70dac561422d833608b24f5c45d0f1d27a615d812e93cf12d42c149d7869a3bd2479c2a9009d0b7e03682de8947128c5a2849c8cff387c71088f30cfd05ce0b9869687c321141f040c5847205bc0624633941a18ca1b3cce1158a2b1c67a86b106cd1d563aa899e93ab384c4e749d386fe04741f44309849208e205ecd7b061100d601a80bc93a334444cb493d89de2b32167c2cf1279273e714899e939b)) (q (ReplayFast.packedGroup 6 0x268c4c54201868228dc1008ac88a330ee43bd41e98d262b2c0f485570abe25b213dc8670ce107a656180e903d2243c490892304d2212c3a489b3096221c452389d9145628b45188ac90ed629041c787f915b507a656180e90d262b2c13d8279109609744388775148e0e444ec87090e92243c56289b31242297c4918a4b04d2295451584d9145a28c428c82e5103a166c0b681e9158d14662ce817115921f8451340938abe155c04944998aae0e0c24c44bf89be140426c44998ace1532223c98b131a248c423442585da14621c9c2e507251086565837f0c790f2e41f8447084908064d18ac50bde1f7c3e383cb030a18840c689a3158a17bc3ef84210c561c0437f84bf09320802349cac301d20cca132c87904c90bc6177817105e22b32346cacd0aae14d432f83d10ccf05bc11c465f959a0bac4f34643959618ee2ab86d8808708e42e780430ec915562aa81dc8c3f187c50046359596157c3a7874487430dec1d04361958e18940fe42e3958a24dc4548a3703b106b6410823506c20b8c4c74179835a0ca40bc45978e02165a048c9db01e900c604880308c2b18e44b1895e83fb2b1c0fe8af503fd184e4ed887714511786139854c8bbf248449183b9054a184a2cac229159234bc3bc4549958a06744e6450b959610cc366409d9a8a14ec285408b811602742ca447d80c204e20f0c85903c111962328548873b13e427f8ad885730cb415c41e5840605bc0f24381959a2b2c1c082e508fa0e743c9419f95862a6c11a819f06c511f656682e508f9177664180a31901067e563819f057601942a945b78bbe17dc13245a58dee1a322d0c9d9148e287a2bac115021e276452386f88adf2a3c4208b7114cd153e38787b08a4308443d544c9923226ec4d188730cda264a25cc6e305f112c633789c10e951086562862b0ae90e1e565866f133a1f84316865f0add084e05d80c1093903ee310867a819f2114421894e8197084c1dc404b80961d74564404b943a2b2c025838706fe1dea025c72d158e2b144b484e108362b2c21083971436285450e87330e62012c3968ac7158a25a4270841b0842286c50e87330e620ee456583970c6a1b643d080fb0e86033a025c4490db21e843c989a508861abc17788a1009607640b88ac31592032c3de87e10d2616aa226c561142111262af85570d79033e067823888431cb45628969158e0a3c00b441b958a05bc10189fe8833017411a44118e3e20ca1ffc8610c750f7e2c584b886f3117447f42e185c2341c14c873919c2337c5908d08867f23a41bc4339935e1122130c113119d06ce13081b282f705ec5624335824e1c62182c10f10d50b6648c85fb121a006c56542cf845e1f02031c063158d0a5e5448ac681eb2414414409394de2e445344039807203d404940cb811e032a126c2971509084614f8a7c81b70cc406d418192261692050ca770e49005600c8015042101be4468df680a7248c329402980a600a456384190842106c211887b158602bc15d812f00da01ac167806f1586291c4ec89150ffe287c39983b903022ac453d406f959a21ec563802900a62b0c211841908420b3c20d824d00de02840148ac3158e108c20c82bb015e04bc035806d031e106c43d8a471472245403988d9111a0f7c05b82d9067101be5618169057602bc097806b0d3e2b140cd806d031e01bc5238a3913b224543ff807311a6236450f8881089a25fc4c088e111ce1ccc2908249047608dc17a8ac885b30b64182833e849b2b0c15d80af049a1c3c5238a3913b22a444f942cf929a1a7c56242bd947e190a04ac69b0fe61dba029cac70832108c0c78ac700521a2404c832b148e1bc420c84110836108c43d89d910ae1ff45628ac300a602bc15d812f00da01cc44f80131532132428f8094831f153c561416b932a26a20b4c6fd158502b62e789fe80532b1c2108423066a0cdc01486890ccd014e56182bb0fe900a619b83350d122b1c208841b084600a40568acd08ea05a40cd8ac902e205ac562876b05561fd4366805304de0f2a029c6cd0db2157c2f0405180a601420c0c3b907fd02b656180af05762b240c0876b14da09343de878302d205c42d887df158a066c5664029866e0cd41978ac70832104420d842310f6171412180ad0b2a2b0c40d80a90576015c03680290b6e0af45658ac90ed629e42d08a6d031e1a0c4c08703059e11341f28845049225e4559418f958e2b0c15d861509622a844bc8a470bb900a60568595134619bc0c78ac7015a165413783cb0cde268c40d80a9005201b456182430e3a2b243f086a5074a17c437489bb138225fc3c786eb158a068456684e10d762a844f182128dd708dc41f8a4711b11ba633d86eb134605cc56281a11326246456684e10d760f9c42288db079a23844728a4d0dd1063e565890d031e2b22559c37311b529b654c8567106919ae2b4856310b1063e565826f0fc229e43358173031d25be1cb894e8f1f239c47288e111c602bc564876b0dd209bc313862d06e62b2c124839707ca1e3c1d98a990abe29b2374cac90cf625bc3748514935314544d44ab1907e0ffc51c4aaf842a12941c647f5958602bc42a43f795220fda32fc1730cbd07660ec8ac48ae71fd42b946f39e0a3cf43794a258b1e2892406c4710c9d1c6656282a5146a1c620cac19510191d663ac84be955b) (q (ReplayFast.packedGroup 6 0xb4a3fec32f0a0221a23fdc2290e39143e2c5847109b10d061a0872488fb05c456685570a1d0706561813f08f902fe2e781c105d602fc24e47df938e0524242449f893e246c67a840684fb03a4158827c83ef07dc5634759959214ec49647578eae26aa202c4050b9d17b62f687588faf163c20047c1958e01ac15881f48033116400c82fd0ab11ec628a843714dd141e4dc86850a0d1ebe565837f0db1180e56382b10c051e3e20389b885a301ac16846cd8bde268c45145f395960dfc366863d00ae08e2092c125123633d450942c78be60b1a0cfc19f158d017e02f8aca8f1338bc49747839c5e24ca304ce2f0c111df6716893286cf21441b3473790a2386238cc73706cd0b861708d3c80170b840054299853234f2380c2991a7d13d614c800a86af0d5c27a450786ae141a2edc3571a75127e49d849e8b8724ec2ed4125824a127a021c19d0085003600685c28b4b16343804319824e16920d6c319035918de27088ba8c6b24343cf45738e322b1a234c91908d111961bf8636856f29e431a41bf856e1192010c0e5065206fc010425b8882096a173c2fd05cd0cd651989a70ae502464328090860b0454182412182420cd23bcc74b013e05a2389c85d0e251dce54182348a33219c28c457b923e1fea163c5f50af60b1a393ca3510ce288237fc1250bb51a4e6a2853b0d2509863ae81210e4e1bfc13041e589de07923b7c9d90ea51d962a58acc8e9f211c51547438fe6061238bcac90c5a1e22187c30f14a11b0e4d1866f067515de2bb8ac481532b0c22f80a8857f2b1c56184ad096a12cc56c82bf009e26f233ecac7053e1c3c431421385d6084c1d8424384de24c2054cac300d602a207ac24306f6210c11b83d501ea1c5c54145958ff220b2295c80f0a8a14ac0fc435186a22b2a260c41b06c5128636a8040881b291c4f943c5959a291c260839d13fa160c0a6853487771c3c3be83bb057e083a1ddc70f081a00aa1a8c3ed0f410b161a882c51e0d0b8e33e82e282832b1c5668acb070616543c983ef07d605042a6807900f6167425084dd077600ac154c2a9057e1b0a1ddc83f0e85050656683bb0aca0f1440d814106c61b0c0444743896e291c4fc400989fe002231bc4330c6d1c96561806b139516fe2df89b08b371d743ee859a8e3f17bc0c2471d8b161f5a289cac710b206843be402d805a1dca204c84d0cde09f21aec9cf06ba202c28942cf859e1ebc10a44058812101442c44bf863a06d425f471980d6107a381ca59172a20d2206ca61081a1282367c6cf0d391c0622f80e90716109a267cc831902203c37084ce8c0b28fc5168a2a8c072b1c03587b08b871a244f641f783ee0b0a02cc059028d0e9e0ce83a688d324044868469129d042e08587648af71a8c05e417f958e06740bf433d822a043c19e44fd93461252278ca910ec6276408684fc88ff0094566446987da2b2a21ec50508c102ce17f80b3129d108e2118ac484b70a442bd84f104b50d9e30186051016385a04ecc6d024a214c1b3809c8027118c05782ff0025101e49d84688223044409c42cf91ca238c167847f0b850ed6565808f080e10f41da46fd827a0bce052813a82331e4c5658ac50b2a189408c82f28b2b007c00c894915950bce5628925075e173c08b81dc817735bc2ca82f2816b02d405d83e88613203c2a2830903f10d2e67e89d0813b2b24697834b0452027237ccacb023a1e4a02fc38300bd18de014863685cf007c00c82e68def1d8c56446eb88e62b32374c9f7172627d235ec5ef106d05ee4338ac5146a05ea2a0c99d0a811a4e6a88d668bcf219c19d445b9c16148c4ea4217909a240c22d417b934617bc478817b042d166e3fc87da8ab30dfc4b744c5958a081c02384c484f309a413c454f87e62b2a18bca4710e228a202fcacb072e08e402f87a485cf0e5c17383168a3f009456644bd9532159c537417f82fe080c0fe4423808e081c0ee402f8fc200ba1d6c0251599031e3f280c6870f200c2a740c78e5a031a16ecac90ed6139216dc2dd05b50d062ac881c867b09a4077433b93162e3c4c4427b8aa608e213cc4bd0b4103be5238a06804b009439987310772243a076ca990a3d009613c80ef004a03b42a5825c84f309e43988733077209ea13ccac301ca0094070854b04bb21c42d0420195922b2c4868a79070d076e56284ef03b62b120f4cacb072e1e92015cac7072e00ac03084ff041e18720edc62f0c4a0e5c0238640804b07a4211802480a3278441f8716804b07a443d8671004a1d7456440259592268c02889d90049014642581e90b362b2c56180d1040221ec4c589211246076c17782ed05ca207412283d1077205b449c80511589076e349884b03d22b0c06882010b05014645b85e6805f189c33d4025909607a41a0859b15962b0c0688201004a09e412e8709075a0bb41728493067600bc0ed805106790eb62cd884b03d22b0c068820110f61a4c3f0898b13662704044859d075a05c43f08921124609a45238a4114561fe40f98a2d0a2a13921d6cacb000605cc1cb826f0759080652582008d27166c56585570abe25b2315cac300c225922cdc1e910f6212c3834341868207a443d884b1346125424b826888cf05ec11d4341868207a4012887b10962b0c070859b10f61dec2d088fd11a2119a2cdcacb0e0d0d060f4887b1096) (ReplayFast.packedGroup 6 0x2b320d2ca470636067414f806d072a291c27c84ff10ba069445388a305de28dc0418744863727642a341a586e622c40d242bf84de157c4b582bf06150626137829f00da0622042c7e101ee2b2c042862508562b32042c2f9056e02144f78921124609a2042c25d05f20a7c036819d072a24f415b84ff09f2020c56583af05da2b32041c06d03fe2b2c566842b004a157408e8aa313be2b0c09c814d072e021404183d08633291c2a389d885f3086456582f90632155c5664145934619bc14f806d074a1a84561814501a204e218cc7e101ee268c1d782ef10ba139c453418982ce062400285cf00ae147c09c42f98fc22b3407b82a885e3068420f42dd853e01b421583bf07920eb40974243959a11c412142198fa6086215fc193077103de14f806d04de0e9407b81050271086610c825c85532b2c1768557075d090e5658acd09de0bb42ab82f704860eba10cc709159a268c3378867004a01b410c801f055108660128acb0fc2086403683ed0551086610c86cb05d61a5c41d86b30d690aa614f8ac30c9a19e4108804f015e173c30e8a91150d088e2d582dd04de0e2210cc7e102aa1b442af85ae842702c433c420d84262b2a0f8c9190061075e4868a7283770e2c217831a83731b8c22a86e505f106c650787050f1106be176834e82ef277c47b41558b321e4c1d8826f135e1f8434b41418f2600dc1d84133958a138420d4073948e01ca07dc7e101f5049e3498d310d45048e23f8812820308dc13488c281eb2b0c15888f480f30e0c1ef405d8b1a09f2028cac51596138420d863a80431b843138694801f1a9c5614007841a2b1c01081011242014442d883f13c22a440c08acb07162b0c2c58001000e003c19b81b900ba1ae40328a4713fa27cc216870f08ba172c1cd89a5085210c42f88079159a155c561847109c227c434688f3057d01e656283d3146a228c1b981331592189c1fc4007841a2b1c01081011242014442d883f13c2167c5488acd03022b2c2ab838b158611c42c58001044619bc00381b1037606845418ac50bde1f940bb81af136e2502003c0010b162b1c5618101044619bc10680211242014442d883f13c22a4456681811596155c1c58471022a048c17880070002162c5638ac30202088c337820d004224840288acd03022b2c2ab838b00f228dc2708ac50bde1f940eb81f108660ebc08b851680f300042c58ac71586040411180211242014441f89e115222b340c08acb0aae11c42ce8583148e10344fe821906322b3425984ad0002162c56182230cde06045658557071611c44f0845d01ea050403c816d0a9a2b142b283dd078e17bc40d85990b6610c40aa40f59586117456684b315220604565885b13c220fc0008115024e08d407a80ab0552206c01d83af076210a421883f1078a0eea18cc58b158e2b34238810103022b2c0008ac30446155c4f0883f1522291c4fe821900422484028838b063205043b943199596162c56684711586155c2ce858302e2088c337838b063e249c11a82a900760ebc561845d0cde0e2c299807900362b2420786330dc200ba003c9a3148e27f4216845d084e0e4451e8993085210c44d98319158a13844f884d90966280c564800707390fe6370869482ef2b142f785b310b607c451b88910b3a1c7c0b8848f02ee15da003c0070a290c6633787e5146a07c2178c001020200844908051159a0604565855707162a0c11a8acd1596155c2388ac313c2162c0a041f18bde216c4d181f083af045409181d7032e120a0f8c71f03e10aa6561845d046a2714055808b04de206c31986e10cf5088e139867284331f84564420d8042162c5618101064a1db41bc8aca82032b0c07480208063268c3894021958e06d408a8123024e2a2c17783b9004228f433782d7127e157c4d28acb070616643a2826f1586088c436851b07222b1c4f0883f10fe291c566847107d60fbc2af8a9105de27e44f988d90e1e01b401884dd05520eec1ce820d0c3900c6564855f0eea0bbc2c182f11406145433b87dd0b55008608a8123024e0ee44f0883f06322b1c54881150246049c54582ef10da0ee44f0883f0b16000456588350042291c4fc842d13e61c3c1c1803115960e0c56182b1159a11c40da80010fa900c6080888311020dcc2c58031013e1fba018c9a3048e2b0c15881b500620194139827f08121d0a018cac305622b342388acb036a0b0c30e884109862b0c56682ef0b060bc432f80310a6a04cc10c881d0af208c4475410191ba027c56182b1159a11c456581b511b201b430e807107f22b0c158868f01a2040416543f9906e268c04f8acd0bde1b341fc8a371476160c32f8a090c6600c425281330dba1fac42687c6906f20dc5624841959a11c441bc4e1040e1a323eac68f01a21f54080814104662a6a010cacb107e162c5668471158e06d426f8a471522049c08a886d13c2048c54582ef106a160c1c189f90cbe1034387826702e2000456182b1112e221444a88dd11b2027c03680710c3a14d42e78219004215e413988ea906b155c566461f869a3bd430f45e188860ada1c2c5570bc102061c2892a80ff020403f81de8d1f03443474283850e2c7c14148338ad206fa0ddc1bb158d06a672d81a88c13294c40586089053283c3c4880b9016384a401cac3015e0b02169c47f0e4a2b1a033cac300ce))))) (q (q (q (ReplayFast.packedGroup 6 0x20e42e789c307e9041602085eb020901360b2875d0fc2291c42e89a309fa125c02681950fb508660f7875884232b341088acb04521c72108cacd10be01b42ba8037004a1464104cac308ba0692063c1651482060c0b080c7158a2b340b3851883eb17c40ef41f386ba393a0d8ca970c8d058e44e8162834b2b0c15d86a88317210c52389fd034e0b520c4c0830a1904be097898a83071d9c3988a4082cf0cbc2c4880c82cb1d7400441639596226c21782ed153a1a5a054cac30ae202a411a40c1818227c20adc4050b31055617289f0828b19bc0f8414190ce1b0a09fc0a314fd04c64fe81a713e504661768557124904160b389a30d3103f650c81b0810b37fc04240f18fd208ea06fc9bf03dd03563c385a681932b0c20d813f1586034c28581050271030e0fc8508816b05cc0f9409b88ee0e4a04bc90d0f3d025656180a5102a04c2042c7371051020e69789b880130024562870880ff027c22e87ee80eb0c9421785cc806f291c3ff40098eda2b2c00485fb06fe219c3bd4009959600dc0048433135e105420580830fc219bc04d806d053e013c35481390422173c0028a9102ba015c11d400990ce002202bc6e1005d002601b89af0cde015c01b89af010619bc3f0806d053e262c042809b028a027c3bd80090186046409885cf016200140208a9102ba1d7c11d80fd0771002601b89af1596020c312866f092e13f4036829f131602140a287f904560cec3bd8075001201b414f809f01062b2c566807f05d6173c012804e80ff2b3401b80c91596020c3128205135e0252004c0a104d2002406f80d501e2276430280970cde297c05a82ef00fd025e1c784a480132b0c04f83390896276404b8605001226cc3d84057948e015a07ec5e5030901fe03f88cd118e24e407e40b58fc20ec40aa826f0be217bc0ec81710615025604f8acb0cde01b403f88cd118e03f404a85e50cfa05542ad839c80132b2c31282050412113416c83e50012173c2a880b502810516337898b013e0a7c03686a9004a2b3203ac037135e01d4337898b119a015a097c163118a0b5c4608111924603f203ac037135e1254337898913162b2c2208b2f0876020c3128205119a231c03a839d01fa056c0aa855b159901d6036867d0cde26bc4c588cd00e903f654883b906f625f2041c037135e2b2c337829f0fc201b40ce81ff148e1c3c041840b0866105404d829f00da27643548211152207cc3d540838106291c4338037135e19bc02b408581fa0442041c0371596020c3f0866f135e10cc04d8415081601b414f8a470c3a1c3c4ec8085082a102c036829f0d51021654881f30109020e566806d053e19bc3a588c7013e00dc4d78ac300fe21740418a470c3a1c3c27e8095015e0094097409b82ce295a04ac21d00da2a444f9837b0bee24e410d80250082021610887a8810700dc565842f00da0a7c523861d0e1e19bc3a588c713b22a444f9407f915a22dc4c5404d85ae013446086ec80fb11e44934075885e19bc4d78973118e0fd202bc9d91312287c3ff8161077101364c58989118e1bb201bcacd00ea2b2c036808502b617c42f78037009a015c312842b0fc20afc12e4075959a2b2c036808502b617c42f78037009a015c312855f033a268c33787e109c210ac365830b02e21c840c4809480af157c0ce829f03fe291c38789ef0772248449189e30f2e2b34270875b0b0101364d1866f009a015c2e7863d1599015e01b80850bde05942f8815b00da291c02b829f033a291c0ff870f033a1f8456684e10eb601d431083fb06f616041dc407580721e640f983c306f5015e433876f0ffe0ee201bc66f0fc200dc10181a5159900de56580370aae2b3201bc0370fa60c6201cc75b0b5500de036829f10ba19bc4d1804d033a07fc04285ef0be22b2c56684e10c7a190403f81df047201d4561864d00fa05140c1818b0136015c1d98117007200dc160407d810a17bc2f8819d0eb6291c0b2815b0fc226ac2728621079e07ca02bc29f00da06740ff8085010617bc2f884e103be01d403f818303160df40b2815b05be180420e8ac300ae13e4178870f159619bc3f083eb067e01f43cd8151005e19ec07d826f0f0a296c16e85a30f550516120871c809b2b2c1f8804d0765015e3f0866f053e01b40ce839503ea0694566404d853e01b40268057028906965658625040e268c14f806d08561b2c2ab86430c7a19ec2e78815009a0516561813110ba1932041c083028a020c565862501ee2b320a2cacb0c4a05142af896c828b2b2c2cc82ed1599046656180a50292115c09840f795960bb42ab85988107020c0428a4713b221f4527408381ee068427180850be22b2c3f080830e7e1d6c11181190c421e144f7892104d1046604180850e7e17c427181a10fc22b2c3ad8223053e01b430e807f159a0bb4523816502b619bc4d5855f0c7a249408c8239134621f433d8ac30c9a18ac49a837b03e5020e5658acd05da03dc14f806d03420e5427c84ff0c3a1c3c271808502b6051413782b70e8a020a0a2cacb159a0bb427c84ff09c606842f881a50abe16642f7814503b906964f7875712460e841dc41458516255207bc0f704de291c04281650fc22b2c566824305da155c1338171061629740f940f785522b32042c7d30fc2021407b89a305f2086456581450c4e1e140d286250856) (ReplayFast.packedGroup 6 0x1b643c98433091a1c84084804b01e900be3b5800913be2a444ba8ac3004e00bc05c8075087e1dac00489df152225d4561802701322b3423a86eb158a0094017808b046a06d43818aa30abe00ec3e1826f056202ac1c88b4314ee1d4c3f0838f0cde027c5c2897b0f92206c0b986970d3617c4065849b0dc21aec0028a4307ce08ec42284348077096401d81db0f4900be5618027001202645668475004a277c3a989210ed62a443758975009a1f8433789a310ba193401782d3015e1fdc0c780570d1208d42dc826f02e61a941fb8a470ec20542017c027158a19bc00489df01322a8c2af876b15221c0c566885d072229dc026838f005e2b0c1588009004e00943b589df152225d40da82d1070e01ac058841f077a189452380b4805f00bc1c8885d1366291c17c8a15145a166c28a402f871a085416787f90e1600bc1b940b9804e134400440998012009c2388acc812f23545c288d8811701940bc4051823a025a004c66f004e1dac028800915962b0c045870305122b14384400d89fe20ca004c709004e2b3402882d301160aac01281c11586002423280990bf621c40578143036a2b1409984e1049a01341cb8a4705ba19ac08587788013009c2c7800d01320984004400d804e2b3402887e104ea097c2c7808b15861dac01281b5158a04cc270819b152a17ec3bc800d09820abc3dd409993460b5a045c76b040201340458027159a026402880251242248c3fd876b05a62764134838f025d026602882d3148e2484438817c8117009c0288acd0ff61dba004c92312ba0022006c87b159a2b140cd8ac3015e0aac4d1874b0c9a1f240c78397129e026411a800d011609bc0a582eb017223ba097ca4710e22764026877913460bc425880a10c0a015c0c1849b0bfa1b3c2f5815082032b3404486d8801319bc3b5892312420ee432480090e561f2a028c0510e110326231806b0df9012e42e83910ed6012c4ec896d0b3618141c78a77057e14542528995025d025e21d80f680a305ac56182b1009a27640288027158a21c43378acd09c2025c565876b004a268c050830509fa125c0648519020209a440087f9048a05c430283d105722abc504813685732b0c15c82d981560b420b5c0270b160144337876b13b225b43b78a7712462484134859b071e219c3a4860509490146013809702d62b2c56681b502662b14147801708660dfc02882d882d705ac013809715960dfc2c78075158505ae0138acd158a13843fe885f009a291c3378a910fc2276417c8a15145a03ec2cd883f02fa05aa17cc9d913461dac51582f90fa61b0217cc64b145605443e9802e82fb0c144ec87e1124625fc1dc8269071a17f45568a2a82972b1411c85cf02f9032e56280251586032c158864d0296252c11c414b958602940a5813485eb37dc70585230f190bc6026886e85b32b2c21982d90f5d0b8e6ff845a85bf239c1714051958a068400b805085b3157c4b642bf90ba0e3c5518a77155d030e061897684f3269432641898312291205acacb1586118c035829f0cde1f8402782130b9e0bf4175863d07d20ec44d28a9904de02d43d441df9cb6077a056c48d091202b20efc5c103be399a0face5b0c1e182c73383f31c8a02120efc77d10161e0a0bec02d0c81059664186e7190105461b989510475032e561806102a205f205bce0b1432088a013c02703ea11fc39240278d3e2b140ce8acd10e207d43b589d9148e1ffc2ba804d0fc2059415f8915158602bc28c845d06fe0aec01380cb016d03ee46c89fd13e6069c55640b795860b6400d80b7110e222c11c8249155a0dcc42580211035009e5618ac51496081c01388550c56077c42580e301ce05b407d8235000209e215fc097159505964388acd122a28dc16f8ac503ea01343b5841b02ca0afc219837f0d660bc42af842100850bc63b589d906fe28dc20d84bd09ed0b7e4388acb02cb0ccc0b28ac485bb0f8c48442bf9596291c4ec825d10e20cf415f83170e62032c56180af05b22204443868113110b661c688d9013e0f820b2c1f50ad60592166c6e70d9d0b06345841882d71e2c53a8a770ed60e440b584aa8423291c1838a2883eb276452381f510e2215a0facacd0cde0b0443889d9057a02843b585a10fa624542ba8037004a2a4404b8acb114a2b14525819d07220afc4d1878b158619344c98a75056226cc252882d0162215409a849b0422082c0fa843301f61b3c4498a8a83eb2b1421085f3098205bc0fa86ce8583276412e833d0e62146215fc9d904ba0cf439883b8856f3804709875483cb0a3c02481e48553148c4444267861e2912121cacb158a01242aa4241958a18c4320422b825204ac33f42238a46283a0d4c817148a06a210eca4512a5086e5658e4707e6254a029c7a30fce014a108c7dd0ff21ed42d44183877226220becac30562009409c404d809a025a0b2c9d9006e15d42084105849e0b32026c66f009a1dac0b287e10fb6058439883b90edd03260c18518809b19bc02640c7901e1514346402f8eba00ba029c2f5046d01360268acc805f1ee40be802e809b03240b2875d009a2b0c22e87e100da031c0128213000e1f6c02982688193276410881650eba01b40268ac308ba009410985c70562013c09c885f148e1f845148a37146a2b140ce80c9020a291c42f8a29146a2b140ce82b1000a)) (q (ReplayFast.packedGroup 6 0x62c01b89d9037e219c548891d1242248c3b188ab14de157c1a8819d0cca140408040498d6a292c20d4045806a062c01b89d9037e2b2c4338a91123a24844918763115629bc2af8351051e067402484430bc2090404680450cca1d9411e84f082cf2b0c1588aa6825f0a8420f40358c6a04bc01a885f0a4637dc01b8a9113b2382c3b1853b1a8a008c0c5828f033a1ac46b78acb1c8e29bc48e88ab0abe2b3476a8a4b01de29c472d83f30152338400b841b0e7208e436c839702e6091c4d284330f26264474281250c0e1c0422886930c1602f430882f50cea20ac0b380370152338467a81e482cf26fc40f809f1c9e398c40c8edd03321afc0b382ef1dfa115424982de82cf04242de8591031215b2084c1830de502a64ec8a3502cd00d631a818b009200dc54889d90ec62b2c2218a6f1156157c39e8389159a0ea45258109015200d42a48a3502cd0496636812483f73b54012412f806e1d8c011818b051e06744ec8a91037e29bc4558acb159a157c525812f031600dc4ec8a91159a292c3b18a6f0abe06fc56588ab051e067421981fb006e276451a816683f7005c20d86d8825f3a140778e5b07e604bc4ec8a4710f6062c011885709ae1a1c561412f848604bc26b8687158504be01b8ed5037e391c2918e0b1bee008c6b7853b1a8a338439c81731322181c228860b0c223c4414d87010d2602f417a8675105604bc14d8d2f1a7104be40f809f025d07966368a12804b396c1f9802483af31b437f41bf94f21d8c54881d683470a943bb418b93b22b140c5892312420a9451a8867148e28aa0c5c03713b22a4448e410195861f040c540458bf62b2c22181070d3e0c7426f810106d20112080cacb13b21d8c54888a50201062e56180d106c603d20bcc3b702860c520b3c4f1021a291c087872f0e9d045e5498116827b1ca42ef412f9c9e398c40c8edd03321afc2e981430499046e565837f0d65045e48c891c820f0bb456640ef923227642b740258c16009206dc353062607ea01fcdf71cb6027c6ff803f0c12077c0bc820c81a7055c0f240cd82860c52065c9611e12174c30688190c223b740d78ef10871014e54b805280170b1400540c985620322056c25f093d02ae78885d280cb14344cd4057865a193a01bc0370c69014e42189bb0c2900fe291877c806f008c5618661158a28d40298023158603442c5867315960ac41b88233159a14a429f81b507320a4c146803709f213fc26686f905ca2a9454d8065020e164a01bcac301a20ac41b8858b0ce608cc56681b50cc20e64562803f006d015627f81be807f00fc488405380462b0c3308ac50d3d00de08d811715560952012c61104b1008e0048311159a0024012802301961daa011c00900aa2b3401280371586015c23b8479019a01ac0118ac308c6015a01bc03706d6015a01bc00900aa2b2c1c18acd1596002402a855706a2002401b870915962b3401289df00a602b4055868310ce2a5c3ae80d30e621f4445c87e70362195436a823b000608e420d8a37148e28a2069c02513be291c2a340ab959a2b2c00480550aae1e4c3848025158a219c19d8771011a208401e828f0c4a1902029c709158a00944ef81a301dd00de0128acd00120154565855713be1c24562838b015602b4541882101b6219c54b8663108600dc18b818b067a0dcc440876900a502b60568ac481571c2401289df158a068c0774025804a0dac02b40558ed6131a012c0250e122b1402b8acd10ce002448c876f02ce1b0a012cacb159a1d74004891912d62b0c3848ac500ae219c3b789d90dae19bc15e8a7714ea118c012838b01a602ac02a85ce81a71c245628057033a2b0c00489190cde118c3ae86d714ea29dc4ec8867057a01ac54b80d31346084c4c982610f6a0dba012c009130e04f41b7812f0162009447c42618f52171c387829f03f902ae5658acd05d602aa00fc6ad003d0836189820c83cb079418a424d849a0c5212fc6850695096633a820c849b094c117cee90c35088640c85d31dba1afa10ace0b0a46181a00fc01f0475083630b882b02ae258418a8f0903c90806308882b03f7185c4b081571e120c340f2c5d30285072e73c8346837316ec78341af869a18620ccc34d1ded060e3d9861882fb39a473f41799cce183a0bbce671cfd05ce27a85f882d713d42fa41579e7a188a0a5cf3d0bb1050e79e8342827b261c1108988801709dc170873919fa101c48d8d390a4a02f44a28a0f1cce39f441587b31dea35344968dff1c26273c7278e631cf2205c76e8ef11e160edc4d8800b0bea17fc38c84510c16184430d8253060206647b4413390122b1a05fc1cb017d01f60fe807c825f08bc2ca41198f2a0b7204cc4870131042e1068acc8087010c5624109833a0792082c425159503f608c8aca819711c40bb401f8bda2b1200cc01f003102e605c8356818303f405b40b9893e176a05ac157020902b617580ac815703043d040559586034c565813d011e206c02a871a815313bc0d7409f9bee0b8a04cc1fb072a1c3c14f86fa80fb07fc5238a8c80c301840ff405780120134039404b80fa2b3201dc32b066202a2017c4b90dbe06e2013c5eb0599002600480270ed600bc565870308e22b32017c709158a00bc147876b01321c0c013866f0012277c0da8aa31522157c5668975004a2d0c0998017072e) (q (ReplayFast.packedGroup 6 0x181c4a28a530c16184456182b101ce28dc5238f1118da14ec548813f0a7234bc10c809f1252393c011811b0b223bfc2b680c704cd04fe5658d6f0b86127c380816b1322181c4df8525017a25145298acd0ca229240728d2f104207bc24c892d1a8a04fa0a0c5c3093e1c040b589910c0e149405e894514a6351440f813f9bfe030a087c85d158e168427e8ac3121a27240c0810f0952235c11b87f303261c5a091c85d003a053442b813d116a1fba085c10b15922b1c0a28008823705f44158e5b07e60622085cac70b1a042c44c8ac28217217c563858d158609f40db85a080ef396c1f9826a8027213c3924001800224345648a791165000600081230b16004c4d18acb15922b1c28081b5159a155c43384fd158601ac33982b104fe046c2318395109e039407087f30bf6248447e85e50d4a18a4367826f00ee025409281c70216173a092cac5054a05ea091cac900262b1c0a08008802700045648ac30b122b1c44c866f00122464018400180262b1451a812300262b140008ac7024a2b0a091c01d10ce053445e8a2881cf217c48a403b8c420f6a00ec8670039004e01d800115922b1c5668123019608b4561872500262072065c8671d0a3c444ec80cb01ce3382065cacb152227647748ac718da3b541f98e5b1c8e35bc6fb8c570b8633d4056870102d6264409380bd0e32114430586110a7635143588407137e207c6ff80850cea20ac4b0861b148e032c20386b10a1a34bc4dc40cb9336393c4948e631402032c2c88efd0ada13544db81f91a5e1fc2061ced515960fcc30586111dd219d441589610c36391c62b8e13139e393c4948e631402032c2c88efd0ada13544db80c281eb17bc3f6871f0042213c07a412380022b1c0ce805d158500ee01d803681cf291c42b403b80762b1a071c6bd03f100ee564803b01c600040ce805d1585038e56287ed0bde28d44788ac30562117c074886700d60b2c4d18021038100ee00081b700ba2b0a000cac900760004563403b80122b1a000c0e315921dac56581410e5a1cc43998ac507aa2b34073822d158600ec03582bb0cde000439240e795921ccc39883d50ed605045498ac308be1f4c3ec89e90246268c433857b0162009c134829d09421eb2071c9d9148e151a000c72d158a25a42a98ac308be0e2c3f080e301ce15c4410800105b609a43108653027e19ea0bec3f3133103467278e6302fa0d4c1aa856d039603420e0c6bd08cd06ee4d18867114101960328e4e835b08740dc410188a60402030c20700c1024e1f9860d0125067e42e88c9026e1fbc4ab83b8829b219c51a86cc827b28d409e872681b33bf477f84d3138e12cc0a680d88293162c0a4418b85fa11a20c4ce630195049651a89d9024a01720bcca37148e28a20afc9a3092e219c27e866482a706b40a7cac30562038416c414988e212fa092c8670db5046e33988670ce103266418c810a8a0322089c29902d5034e30d86bf01a5043e089810f0cda14c2084c2ef04de250c1d840f38cda03ca043c66d010d0406214842681f3203c47640f38cd20dea053ce5b1c9e077c05340dd81d206ea06dc83d12bd03660a78ad881a303ac30f40939daa2b34774882b12c20d5430d8157061a050c2e986bf1dba024c2a788188193054c3ef40b5856e393a046ced5159a3ba4279808c814f398c06d40938c2220ac4b0861b0402055c77e8eff061a12dc506814307fa0882047cac3055a03a43fa40878cd20fea040c545061d01d6784810880930dfc2c78074808b382c154404382963c140bc403d90322a7c20185270ad900de48c85d0806b02bc24284570fee200c0a489c68047186c500401d94ca232a00bcacd002e00d41b54017806e276400b8763073d005e00b80d11585005e5658017006a007401180870556062c147819d050e089401e8011033d00f6774804319c2008c01a818b051e06741558287044a34bc23580370ec62b2c01e80ef002e0fc402280a7148e276443886b11ade1a2404082e50d660ed43c984450ab603b41f2811901e601b442c8485072a132c0244017802e034456140179dd200dc01e8023006a03bc565818b14960aac147819d0d6235bc23582871a5e08940218ce1002e106c35789c7072e023c02484d70da62b0a047cacb05d6276404087930abe2a8a046cef10211012672385231c16075c14c8125058e181c22886a3017a34e45658e85009233d405b81e50431012678881fa8087008c0c5819d006a0a3c23587631596291c4ec869f0eee135c394872f0892010c3698ac28087008c01a818b051e06741558287044a2b2c04382350702070201ec03d00862b2c219811a807b00dc3b189d9073e00f2021c0370ec627641cf403d8316292c52389d9004600d4155828f033a1c8c06e85870afe28943b18acb0866217c48a8857002e106c021850b0f5e09bc2af855b012622943228a31007a1a2417d80490ab2122c22781e080930bec15784170ab100f6147819d007a1d1c320817110b20c2c2d6825103d610da022c205016900d65668037152227643b1818b051e06fc537891d11562b2c2af892110ce0114024808f07e21acc3ce879305de0b94046803501f20364122816d07ee076451b815f0c6d00d601a804901922b0a046ca35056a13c2024c18b006e27640df8763152222ac537855f06a20a3c0ce8049006a) (ReplayFast.packedGroup 6 0x2b0c00a808080332b0c1568034801f003c0d58005158602bc1568c6d0032217472d89a3159a00045638cf5128e3a1427e805b07e63ba4051864d0e0e125c4c589c1004e0384072854b0336207414a80631c16148c6b78df718ae170c056870102d626443038e4708a2182c35881ab134602844ec8a470346338420389bf0a4a02f417a867510560d5401786170366027c49489d71e12052c18a8143076e3c147788ed51db9009e000801910ba003c0d58ac7000a2b0c4a3805b0146268c47d864d015e0ab432882830cf2241c40187f300da009c54880c313b2291c265811b052e0e5c067813080c732044078545023e09ea017c02f0d9e17ac03140c38c4e1b8434d40a3959a0014561800f00020064563894700b60fcc70585231ade37dc2e18cf5015a1c040b589910c0e3a1435882ad1cb6213c09f8283051634bc3518d39017a2514529860b014608640f280a919c1028e33680f3018615f44278ee915862b1c00681ab055a396c6fb8dff013e077c41583551252275c26585031daa3b747788075090a1f7c05140c38302268202dc0c301e6016a007c01900020014636885d0a46382c72d8d6f1bee170c788869f01ce16844ec8a4719c225a476a849f158e33d438086b1080e05ac4df89910a4a181c05e894514a6030c1f9860b1dd2043c56182ad10ba023c22e80e9001e1c8c03687f3152224744c2897f01f60e344228aad04921562087ce850c2234bc01fcdf71c16315c2e1849f0e02101c4df8525017a2514291816b1322181c10c8dff013e00fc0ef8efd1dfe20ac5058a0d12c207e4069830f03523b72061cacb0ec60e7a051c45702d100660008acd000a00645628ac3015e2b1c00989e900b6057c274810e80330014566800100322b0c05180c300b613a4087c341158d030e0028013158d028e0008acd000a2b0c63680af08c60ab400c8e85134635bc6fb8c570b863c4443380a3000a004c56340a380b6057c45f898919c20a6c7238ac719ea05fc77484070e020674358806b100a05ac4df80271322149405e871908a2062c2ee80a3036602140fd80638d9e17c422a84f30c4e081c4cf869a80b7268c565862d121a29e4388805b13dd00665668005158e0aac0ce872305160a443f9800102fe2764009845913461d8c54886350dde22ac565855f00322b0c4a680af01d201ac20985870276028c2f9869b00c6242c36584fb07de2b62002c001000a02a45624083958a1a7a002c005158e00040ce8083158631b40c48e850c6a023656583f31cb635bc62b85c3158e33d405687010d2602f472382f50cea20ac76a85231bee351429d817313221c64705894514a6182c3088a910d6202a44ec8a4719c2101c4df881f013e24a476e81990d7e3ba4778861b00ea052c77e8315136e13540a181f9076e14240d64083958e1ac400285231ade37dc6a285c30a7605cc4c88cf5015a1c0434980bd0e32382c4a28a531cb63c44548869f0c6a27645238ce11c8e101c17a89bf103e37fc6368083158618d45658e470d3e33847888ee902f9020e74280c2800b2b1c000800515860ac404181b5003e15ca041c001000a2b1454889d9027a247200fcac50fda268c4338a350d7a13c407a872f003d001656380010ec6268c566819d1586118c158806b152205ec565808319c21fb42f783d9038607240e6803b04160e9c391884f01c203943e7871f092e057c1c3854b0c52219c1e88245131608dc04a85cf0c6600142cb810f11a21d041ff408380021d8c548817b15960fcc72d8d6f0b862b1c67a80ad0e021a4c05e8df70d62101c4df881f1c8e021433a819d158606140c48e8510560ac4035850115522b346a2853b02e6264438c8dff0e6e18240fa8ed50626118c4d1808d1dba24a4041851082bf27640af408d9daa3ba44b086bf011a3bc409485eb00ea21d404a804f109e1b3a0c4c58f04f906166b78c570b862b1c67a80ad0e021a4c05e86b1080e26fc40f8df71a8a14ec0b989910e3237fc39b860903ea000476a8763152205ec56583f31cb6391c042867506262b0c7888ee902fa3a14415802512c23bf477f80d31416283476e81f9125214442848c6c82fb00046b78c570b862b1c67a80ad0e021a4c05e86b1080e26fc40f8df71a8a14ec0b989910e3237fc39b860903ea3b541f98e5b010a19d4189819d159a09f42bf8587010634bc4cd8e4f1cc601dc4b0861b01a6055c76e83150396050c2b685d31e123bf426984af05d231b20bdc90d14f227645354083880e1ac46b780830a1905462868d2f0a0d04fe427865a82471b14204411b948e0542087c1850c9608ea085c2b308c10076218829109d90006564810b134621741e0800100122b1a000c001021600745628123000e162c56487ed10ba13f45618ac7056206d42048124803b00040858ac3003a06ac2c58d2f000e3ba46b7885d13460f0427e8c6d1d0a2b242e18ac719ea1ac41588673015a1cd452480e51a7224345318a6508f62b2c29d8acd1daa138424c8a471a8a207c04f810f018e259c011410f9cb624a476e8e0b0a4637dc62b8e4715960fcc00581a319c1008e0fc80c7107227e200ec0011daa3ba40858e8510ba268c1e08e5b1ade315c2e1869f19c2127c380801d19ea079456386b1137e149405e8ac9021e391c17a8acb07e619d441589610a46382c6fb816b1322)))) (q (q (ReplayFast.packedGroup 6 0x8bc0a5830d02860edc77483591de2009c00e8a451dfa3bfc00a830f101e14d2016c85d09fa291c4ec8ac3134617bc51a81a3031a24843df884f00fe063a014c01f1d0a31b4012cac9002602a40468ac4803f000400f86f1098d008656382070efd003e48c87e3001e19b4018401f958603a456583f31cb6391c00985231c1635bc6fb85c3003e338424f870102d6264430384510c162b145638cf505621ac40ce85d7080e0a044df8d2f052214940f780bd0eb225146ff809f159a3b540108025158600840578001044e089476a8acd15960fcc72d80131c8e35bc62b85c3003e338424f870119ea101c5628ac70d6226fc29280bd05ea19d42918e0b1bee05ac4c8860708a2182c69781ef0eb2027c727807706aa398c0ce80e905620a0414885d706fe1174270800d0b8a0404774848512c201d47788edd039615b45228c6d011e063c18786890a96203c1728295018a1362012cf111dd2029c77f8efd096e03a41bf8029020212142b489eb011e0e5a010ced5159a2b2c1f98e5b0026391c6b785c3003e338424f870119ea101c5628ac70d6226fc29280bd05ea19d42918e0b1bee05ac4c8860708a2182c5618d2f03de1d6404f8e4f00ee0d547318ac91a8a14ec4dc850d148a15b40e58c6d1dba066435f822f02960c340a183b703321afc0098d6f18ae170c24f8701080e26fc29280bd05ea19d42918e0b1bee05ac4c8860708a2182c1aa8ee906b23bc4075801d0a8a0594279401f81522b2200ec1af0085004e0098ac913b206fa009c001003a09d4009401d958e004c0008271158601ac00e8463034900765638ac300d6004c0008b2704da098c564801f1592015c0098001164e00740408ac308c63a1472385c3158e33d4056870102d637dc6b78991024e02f438c845100d609b412b827104c63c4456586b1159a27643c88813009e3b5409e8ce11dd2101c4df881f010a0094525819f1dfa271c25a802d0e99007e562801f07b1007602b801d08022b1200ec0130826015c0008b27159a219c4d18ac308be2b1c035826d04ae09c41318ac90de21bbc4ec87d70f22157c210801d130a0844320816f0be21b3c04a802d047100762108203040e173c2f982f28027004c5648ac700120512009c05b0026268c457401380b62b24000801304522b0c4d18ac700d60ac4378845f01d21b1c00e8acb1586004c000865901d20e2c080845f00b62b243f18ac700d60ac40ce82a3159a2a5c55386790162026c032401d958a17bc51a814d1026008454b801d06e501962ab8ac701d212a40ce86590b4a10c403582b1045208c411986f104e60b0411e80690d720f3c0e781c5013207f452385050e1e04cc4fd87ab09661a343de84a30a5e0e8c1d5405b80ae219c4d18ac900b6015c565800100262b0c1148ac901962764563819d0706118c299801b046208cc29e82b1087a219c035865901d2169408082a3086205e409980ff07de274c2da82ff000a0b04346405b958a17bc3f6803b00f627945238856803b065c0ea852108d9004e4d18013158a2b243f685ef007601ec08a84f080272b240778e471ade37dc2e18ac719ea02b4380816b1322007469786a3017a1c642288d391daa1ac40ce8acd00ae2b240508f1115962b0c4d18ee90026118c0578001044a2c8c563819d01d2016c41383930a5a02cc11f836080273a14433801302be262c67084070432021401289c1005d00764d1806500390206433808080cb2b2448c87e3001e19b438a401d9346391c6b78df70b862b1c67a80ad0e0205ac4c88127017a1c642288ed500ae3c445658ac915860074095812d08aa0194563806b056235bc2e18cf5015a1c040b58991024e02f438c84511cb60fcc305853b1a8a1ac40ce80e91dd20a046978d39103e37fc39b80a70a2214344dc840719c207241ec40659d0a34bc69c881f010a3ba4012401d958e396c7238d6f1bee170c67a80ad0e0205ac4c88127017a1c642288ac90a76351435880571e222b2c0328acb15863ba46b78ac70b8633d40568701024e02f45648d2f1a72207c6fb8dff0e6e03a402b8867159a00742318e4702d6264438c84511cb60fcc305853b1a8a3b54358819d1e2231b44098167014626e4286899b014e271c06c85051551019674288671a5e34e440f8dff010a019c63680a3012626e40328e628147315c20380d701c6338203dcac902422b143f68a05024901a63e680e503a612a202bc07b15962b3402b8ac500022c9c1188233065a13a40de8a3515921fb42f7847109b618a42ab838313461bc45638501021621c403481bb0a1e053435e84dd0146042407a817501e1028e56383eb07de083c0974057800208cc1188b2708e2015c56340819232232c08b407b95862b24563806b056206d420f801f15962b345618ac70002180c03d8a9109d220740da806b0562107c28084630de2053c027832d0c52173c4ec87cd05fa229405f836480cf396c1f9867480c72b0c2428849054e036409a405b80022c8c03340358d621e3a013ce5b0435001652389f880030004564814500122b1a000cac9000a0004077400f853a045a002c00f13462b143f685ef00761a7c0028ac3158e251c01a800f000a213c33680f313462b143f685ef00762b0c42e8121148e068c0a68a350772239c1e5807f004d00d624b8124804f0084483401598da) (ReplayFast.packedGroup 6 0x8a01dc00100f62b0c562825d12d22b1c02e8e8507e6396c31a8e470b86338424f870102d61ac467a8407006e35bc05e80250cba3b543088acd056221c448a8a471c1631b429d8a4900fe34bc49680b700ce20ac7748961007601bc29180811cc601942868011003500ee033882b12c208bc62b849f0b861c042038037017a391c1f98e5b0d6e00ec0008c570456133c187803c807726b4731881900861aac4bb803b01f20c3a00fc3f31cb61adc72389ad1cc6206476a8ce1093e170c3808407006e02f456280430d5625dc01d830f003e3c12008cd4507ae004402b40819ade315c24f85c30e02101c01b80bd0c6a01ec1c18c6d07e62b0c40c80430d5600ec7828875101e02941f880050ace208a018c001020a00c40ed405d85621634074837900ba2924118832080ff1ac469780de80fb268c36740318fe600c201fcee9007d015e1148821093100fe4eb861b007e0c540a1880700ad01ee565863480a725840c1805280d30194731403d8002115401e40659c1602d2029c03f00a60332021c3f310321aac72d8e47004e03042b681b900ce285c4b0803b8c36015c021803b062900f60f98e6302ee20ac4b0805300760c340218f05007a1aaa030c5c3015a2b1a02dcf0b0295015e78580aa80ab3c2c1db40539e1202aa027cedf1de10116700873680873c444da403f9e22055a01dcf110ba900de4df8524806b0b24022403182c60002016c985010d00a62c680dc804b0d1410a4021858e085200ec871148e003c4b48a1e802b2b34176855709de012c019835a8027268c2f3400f80c22b1a005c0e5011500166a2853b1111000656380011592013400980051086291c4dd83cc800b00045648009158d0006564800100161bc40028ac50fda1fa4310801c800b2b24000800f0452002c0028b270de22b1c00a87e310861c2c54b8a4703620a7c56680211596155c4c182d513be0f3c4f8823d150209ca010c85f0c5a085c2a080910d8e1d845024015959200040078229158e002c3db8005164e1bc456688430e162a5c52381b102ba0a7c561863f01d21b1c4c182d50dd2277c1e781d103ce08f42d8855f04e60554565400b80162b140108005152e0052010c37302990056005800515921f8c03d8917000a18e4094800b158a28d456487ed0bde268c4dd87e300f6061c06d400b8026002c1b9885f0cc60012005c00b000a240c029400b959a00040078ac904522b2c2ab80050c721ee431386f10a7a2a4c01b86550f560a7c563870f033a2b0c00587f30a8616ac52f81710322217c4dd8015107a1cec03e81c70b39002e074800a803b04b40958ac50bde28d43648a4713b60f2a00dcac719ea00d2005c4a9158d0016000800f164e2b24114800513b206fc5658e5b1e22004c0738a35158a33841f98d6f18ae170c69782990d2602f42918e0b1bee044c4c88607128a294c04e81f51daa37fc04f81df0626391c7278e6300ee2b0c17a8a370a7a14ec6a28ac719ea1ac420389b90a1a29142b681cb1dba066435f822f06ee3ba47788f051dfe031c0688c6c800b2b2400289d9037d00160078013000e2b240028ac50bde1fb44d1803b00f5001656580131ade2b24000800f0452315c2e18d2f05321a4c05e8e4705ea019c72d85231c1637dc08989910c0e251452983f30c162b1c67a80ad0176027c727807706aa1ac4561885d000e2a4429e853f0a6614ec6a2823104662c9c4ec8a471dd2002c56382b100aa06ac2e280e908ba1734151801b08622b34270850f09f204742da800513e60074346400b9d0a13f44948c6d0346275c670861b080e26e42868a45004e3b7c77883591e160edc129830d159a138476a800b0b7e007e0638efe803b1c3c0104015940a07c2007c015001e2b2200ac00115921bc400a8a79121a27ba00acacb07e6391c6b785c31a5e0a6400e8f11158e33d405686a3017a10045628ce11daa1ac40128ac7003a00545668401000209b412b80e7146e18bc4ec8a47003e217c56582710de20dfc2098ac30412023c4cb80af00da0e5c2f980ed0231009672d80130a46382c6fb85c30226264430384510c160bd433a83131d0a31b4774803e803f00740418e5b15960fcc0098e471ade315c2e18ac719ea02b43808127017a0bd433a85231c1637dc564853b1a8a05cc4c8860708a2182c00e8f11002a1ac42008a4713b22a446708acd1daa101c18989bf103e027c7278ac318da398c03b801f19ea33842038ac715960fcc7238e5b1ade15fc2c38ee912c2186c06981571dba0c540e581430ada174c5228f090192054200fce8502810076000801f002a163c5648ac7005200542c78e851cb62b2c1f980131c8e35bc2e18001003e34bc14c8ac719ea02b435180bd05ea19d44158263158609b47748ed512c22b3435885231c1637dc08989910c0e114430583551a7216142be825704e22b24265802d0a0633842038219013e24a476e86bf1de2007400c8025138d00a60168ac4804b08141278146803f0054636858f1d0a009200ac0011592005437889d9073d005600f8037158e00a400f8ac9000200b45628cf518ae00045648013003e00a4563802d19c2101c5658e471ade170c6978299015a1a8c05e82f500ce0fcc72d85231c1637dc08989910c0e11443058e8510560d5469c8c6d0d622b3476a8219013e24a476e81990d7e)) (q (ReplayFast.packedGroup 6 0x2b144ce84ba800b0004008800500062b243b18a91002a2b2c27181ab159a0bb456389d90a0222944558ac30c06118c0358aa90e1e12040388acd05da14d41738667093900164ec801515862b24001800100222b2c0248763152222ac56688a51dd224744908a6f158e0bb442e89a3092a3b5474281ab18da148c2718a4703460014057800d001215f426884cb003e129c0448aa90cda28141cb8111026e16641f184b30876092c28940099592000c0008ac3002200545658049159a13ac3b18a91114a3ba476a8e851c8e2b1c0048d6f18ae170c697829919ea018435180bd0d6221744d18495148e247449081a319c2101c00980b700ce20ac4b08a6f1cb60fcc010865d0c22002c1768c6d09c6003400e8019094e022403a89b70d5614ac0128818800b2b2c7238ac9158e00246b78c570b8634bc14c8cf500c21a8c05e86b119c2101c00980b700ce20ac4b08e5b07e6008432e86111c16000c3b1853b1a8a006c28680651cc6206400786ab004e01d40118004804b0c3c0344023901e008a00ec47508e6007200fcac700222b0c2c7885d1346193447d874b015e0aac2be8585034200044ec8a4709960a5c55483971542033c54c856313fa27cc38781a703ee144c036843b012e1b2c44788e906e61a74370846e801f013c30d805b001e0c5200cc0a1158602bc42e801103562b2c00084e31dfa007c426801902060814145806303ba078c0ed882509220d2200fc9a30e962704017401d8d12256a00acac9000629e437b890d13dd003e0a180551daa06e2001c01100022b1c0078acd0292291c00186f1002a1db400e4003958e2b240048ac3002206d42c58acd148e003c0918899003e2b24000801108fa1fb423883830aae1d8c38b85c91532137c4ec8002803f00440da858b024621c456587c4803b155c5648001002211f408684df08e21fb4548800713b22814001401595961db2001c95911be13544db80150aae0e0c00080030bd207a41cb826f0f4e03da007c011158e2b24004858b00022b1400785610aca2cfc5668471004a2b0c1588a49003e00741b6401f80220004562800b04b60bb42ab847109c606d42c5850f0eda007c1028285051609cc262862f055e016411c402595961db200fc01109f20004028839c801f2b1c000800f00220524566400f95922b1c5628011000200240da858b159a003c194832304e6048c03c8acb133a18b44868a79064e2b0c13f88971075003e0088ac70b1606d40008ac5159a11c45238871003e0e0c2ab82ed00f2096c4ec876d1522001c119823111be2b0c158800b070a20bc157884513e61c3c386800f0056281402f827901ed007e565876c802b010411d86270b5500460088ac88027037c3ac4011802a03bc0128001003e00443378ac30052004a012c011002a0c44565401f80220054563804d00e500560088009158d00465238011002a276c48b88770f02000444a8612802b276400887e3002a2b14086884710ad005600880ef00f60004561801513ba281400f80290025007e00880150fc60f3c4ee884700e6198c0b08001111a288a00ac07b002203bc56187e3003e219c4218ac700d6000400a8029159a067412d82b1152e1bd4336855700020bb419d899d134a03f456386f513e619b4387833b058607fc4d2850502b5007e03988711022065450f401d800213bc0b682f680231a7c6368ac30a7635bc62b8ac519c2127c00889d90ec62a44533801f08c634bc00e892d0172195c40785451a8a0ab40c5817f047100765618001158a007c2318011152227643b1807b159a229417689750c6a3b5429d8d6f158e01ac0ce80710046338467a8407158a2b1c358819d13b22a444ba8ee907e6396c72385c3093e1c0416386a3017a0d9c32e88a514ce21c448a8025158e0674158846302fe062c11c801d1552092c1af8750804b35144dc850d008a088c033831300a620ac742802d0061008e562800109de21d44e386270f72011c10384230fe600e200fcce1093e2b1429d8d6f158e33d435884071a5e037c496807b07e6396c00886351c8e170c670849f0e0205ac56289d9158e1ac467a8407006e35bc05e80250cba3b5405b8067062621c45488763159a22945338ac300023ba400f880f0a8a271c029882b1d0a10bc210897f043e0c2200fcd6f00f62b0c6368ac519c2004431a89d915221d8c56688a51dd20fcc72d8e4718ae170c24f870102d62b1c3588cf5080e00dc05e80250cba3b5405b806706260ac4705800105da0c3c0328e6300ee014c01f8efd1dfe20640e589b7096e3a142b6837501d214743fa80048023000403d8ac5158600440198acd05da13bc2ab804b02a62b1a008c6350ec6000403d8ac518ae31b4561853b10e2245412e8ac7146e25a402e8e85159a007c09681590c4e1ee40fc80110a720bdc0b885ad0b56297c3f9890f095100465628ac70d6233d46708d6f03660fcc72d8e470b86127c380816b080e00dc05e80250cba3b5430882b11c1629246978ee9061e01947318043002200d200fc00100f62b0c562825d12d22764563805d1d0a0fcc72d86351c8e315c2e18ce1093e1c040b586b119ea101c01b8d6f017a009432e8ed50c222b344388915146e291c7058a9118da14ec01d853912b234bc06f892d016e019c41585231dd2258400f806f0102398c032830f136e) (q (ReplayFast.packedGroup 3 0x400b8ac68003000456480ef000500060088acd000200140a48ac6800b2b240018a470fc6000c4218011000e13244b84003801200040058005158a2b24001801113b2041c5618ac70c06053c55184f10abe2b3411e84df0a9620c4314400b95962b2431a40099592000c000801100122b0c02487631522001456287ed13b2291c377887109e2002c1c7891d0cda178c39785b7158e01f451582b1145e00344bd84a50d2e07b406a400d80062b24278866d0e5e178c132806d047a04343b186ef0002004456684df15861fb4223821f0d22010429b85ab047605c43708303027203843b2400b94ee0cd2004c0051596) (ReplayFast.packedGroup 0 0x1592))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40808900800a000008040006000000000000040008000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40808900800a000008040006000000000000040008000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40808900800a000008040006000000000000040008000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 87, 102, 157, 158, 174, 183, 205, 207, 219, 228, 231, 235, 243, 250] 0x40808900800a000008040006000000000000040008000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
    exact (j4.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j9.mp hpred)
