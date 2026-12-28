import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca19431825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722644b889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1c234466891)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x15a2444688b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x11d80a)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de33c6588f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13a26c4681d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea35462855)) (.fork (leaf 0xde19c2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x10614b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a224446889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xcd593242)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3344684d)) (.fork (leaf 0xee1bc34867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17627c4d893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21dc33837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2e45b837) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b43284d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x640a813024043084)) (.fork (leaf 0x14e29451883) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d239c728c9)) (.fork (leaf 0x11218d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11f88e)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21a433849) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4d88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d6394718a3)) (.fork (leaf 0x14624c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x102159) (leaf 0xb5563234)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf61dc39853) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xde19c17827)) (.fork (leaf 0x1d22e454889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xce19431843) (leaf 0xd4da2246)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da344668c5)) (.fork (leaf 0x1ca19422825) (leaf 0x12689c))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1d439855) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023c440871)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5b036)) (.fork (leaf 0x1c22844f891) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13c848))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11e88c)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be33c4784f)) (.fork (leaf 0xd219c32829) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023846e8d1)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb155b2b4)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be35c69897)) (.fork (leaf 0x1e61dc3a873) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622a453889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xd159b244)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a233c6588f)) (.fork (leaf 0xee1bc33863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x10f19b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021e43b869) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ba354668c5)) (.fork (leaf 0x16e29c4b837) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc3382f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239454869)) (.fork (leaf 0x11218f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x120890)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21a432829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023fc60881)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1922a444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xb956b236)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf61cc29833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd85a9248)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ca1d434865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e638c69873)) (.fork (leaf 0x1722844c889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x20238440861)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x4f01e)) (.fork (leaf 0x14227c4e821) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2b44688b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xc05792f0)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744681d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61cc3585b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021c434831) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1101a7) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x340580a012223846010) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xcf597242)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1a433847) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0xda1942682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12620c09803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d239c54869)) (.fork (leaf 0x19e27c4780f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc758730c)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c66891)) (.fork (leaf 0xf21a432849) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1be27c4d897) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d639c718c3)) (.fork (leaf 0x15224444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x11b806)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13e2644b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd65a5348)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 6 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3446684d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62744d893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1d432855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd214424809) (leaf 0x79072)) (.fork (leaf 0x1c22844e891) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ce38c63867)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc3d802fe)) (leaf 0x17e2ec5b83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d21c434867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce394718c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb355f2bc)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xea1cc29833) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x14227c1081f)) (.fork (leaf 0x1722a452889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x10218428821) (leaf 0xd2d9e33a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de3446788f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1111f5)) (.fork (leaf 0x1422744d81d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021e42c839) (leaf 0x13683c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1a233c668cb)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235462895)) (.fork (leaf 0xde1ac3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16224447889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xcb58f240)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61b43584b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c470881)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d2394718a5)) (.fork (leaf 0x19623c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xbc5712e0)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61cc31833) (leaf 0x133836))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xa213c2684b)) (.fork (leaf 0x1822c456891) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x114a27)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12581a)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ca1b434865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a233448851)) (.fork (leaf 0xf61ac3182b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x101147) (leaf 0x87)) (.fork (leaf 0x14227c4e891) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca38c52865)) (.fork (leaf 0x15a2744688b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xbf57723a)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19e32c4784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x108a0f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xba1540e815)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a228448889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xce595242)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1a433827) (leaf 0x12781e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23746689d)) (.fork (leaf 0xee1cc33837) (leaf 0x13583a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722dc53837) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c629c51883) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d239c72869)) (.fork (leaf 0x19e27c4888f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc6d8623e)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21a432829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2844f88f) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e6394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xb6565234)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1328b4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x620bc1682b)) (.fork (leaf 0x15a2944682d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2744a815) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd5da4246)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3446688d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ea1d439855) (leaf 0x110619268))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635469893)) (.fork (leaf 0xe21b435865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x6604c)) (.fork (leaf 0x1c22844f821) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19a2744680d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc357f23c)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a433849) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb255d2b8)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xd1d9c336)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1422744d88d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021e43b839) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1de39c678c7)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfe1bc35867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x12223c46889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xca58d240)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c234467851)) (.fork (leaf 0x1d61b435863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023e478881)) (.fork (leaf 0x17e27c4781f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13623445883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xba56d236)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xea1942a845)) (.fork (leaf 0x1e22c4568a9) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd95ab248)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 7 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21d439855) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe214427811) (leaf 0xea1cc32863)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x5702e)) (.fork (leaf 0x14227c4c821) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2744888d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc157b2f4)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21a433865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2744a88d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x116a2b)) (.fork (leaf 0x102a03) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee3cc738e3)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61dc3a873) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x4207c0e81b)) (.fork (leaf 0x1131a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13625c49883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x10aa13) (leaf 0x122894)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(conC h 10 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11462126a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2dc4b837) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba35469895)) (.fork (leaf 0xfa1b42682d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23a4728a9)) (.fork (leaf 0x10d18f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc8589310)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d21e434865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc78881)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d639c71863)) (.fork (leaf 0x15226444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xb8569236)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61cc31833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x141852))) (.fork (.fork (leaf 0xe619431823) (leaf 0x124898)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 6 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3746684d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf21dc39867) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2e45b897) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43582d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844e821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ee39c53867)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc4d82302)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a433829) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14622c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb4561234)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61d439833) (leaf 0x106605262))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x15a29416825)) (.fork (leaf 0x1722c454889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a25449815) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x123896)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19e32c6388f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ba2744d895) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1ec3986b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1de3ac678cb)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b23544a855)) (.fork (leaf 0xde1ac2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xda1341680d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14224446889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x121812)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61bc35863) (leaf 0x12c828))) (.fork (.fork (leaf 0xce12423843) (leaf 0x20238460881)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea394718c5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xbd5732e4)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e22c456891) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023c4778d1)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdb5af24a)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1b434865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b22644b889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xba16c2a853)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e234466891)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x7)) (.fork (leaf 0x14227c4e899) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ca38c62865)) (.fork (leaf 0x19a2444688b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11d88a)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de33c6584f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfe1ec3986b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1be36c6b8d3)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1de1bc3382f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x420740c815)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16228448889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xcdd94242)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1a433847) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746a89d)) (.fork (leaf 0xfe1dc39867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c69853)) (.fork (leaf 0xe21b43282d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c629451883) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1d239c728a9)) (.fork (leaf 0x19e2444788b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc658523e)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d21a433829) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x110a1f)) (.fork (leaf 0x1be2844f897) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e6394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xb5d64234)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf61dc39833) (leaf 0x132834))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xee19c1b827)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd55a3246)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 6 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da374688cd)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xea1cc32855) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x5d03a)) (.fork (leaf 0x14227c48821) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239c718a7)) (.fork (leaf 0x15a2744680d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc2d7e23c)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d21a433865) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021fc3d877) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb1d5c2b6)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ae34c63897)) (.fork (leaf 0xf61d439833) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1722a453889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xd1d9c244)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de344678c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744d895) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021e43b859) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1be35c678c7)) (.fork (leaf 0x1ee2dc53837) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea35469855)) (.fork (leaf 0xe21bc2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x15222414809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1de3b47586b)) (.fork (leaf 0x11518f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc9d8c240)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c234467891)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023f478881)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x11e23445883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xb9d6c236)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61ec39853) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xda19426845)) (.fork (leaf 0x1822c4568a9) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd8daa248)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d633c6584b)) (.fork (leaf 0xd219422825) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22844c889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21d439865) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd219c32863)) (.fork (leaf 0x1ea2f45a895) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa212423809) (leaf 0x5602c)) (.fork (leaf 0x1822844f899) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da39452865)) (.fork (leaf 0x15a2744888d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xc0d7a2f2)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21a433865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1be35c4f85f)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de3ac738e3)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c69897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1111a7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13625449883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x10815f) (leaf 0x122814)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xee1a433827) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1dc33837) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2dc53837) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1111d3)) (.fork (leaf 0x1da1b43284d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x14620c11803)) (.fork (leaf 0x16a2a4528a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc7d8830e)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233c66851)) (.fork (leaf 0xf21a432829) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e26c4781f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d639c718a3)) (.fork (leaf 0x19224444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xb7d68236)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61dc39833) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe619431843) (leaf 0x124818)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 2 2 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a23344684d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762744d88b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ea1d432855) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2102202402803004)) (.fork (leaf 0x14227448821) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ce38c53867)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc4581300)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a433849) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ce394718a3)) (.fork (leaf 0x12622c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11a804)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1e61d439853) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xda19416825)) (.fork (leaf 0x1d22a452889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x123816)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de3446784f)) (.fork (leaf 0x1ce19c23827) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3646a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2b452825) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a224447889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xcbd9031e)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61b43582b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c460881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da39471865)) (.fork (leaf 0x19626c45883) (leaf 0x125643484))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xbcd722e2)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61cc29833) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba16c2684b)) (.fork (leaf 0x1822c456831) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12589a)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b633c6588b)) (.fork (leaf 0xea1a432825) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1722644a889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ea2e45a895) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61ec35863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x105147) (leaf 0x4e01c)) (.fork (leaf 0x1c22844f89d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19a2744688b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xbfd782ee)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1de33c6388f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2844e88d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da3ac728e3)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021c437851) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x13a2540e815)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a22c448889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xced96242)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce1bc34867) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2dc53897) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11620c05803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d239c64869)) (.fork (leaf 0x19e27c4788b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc758723e)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21c434865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13224444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xb6d66234)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc29833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd5da4346)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 6 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1da3446688d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762744d893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d432855) (leaf 0x110619430))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b435865) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x6b056)) (.fork (leaf 0x1422744c821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2b44680d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc357f2fc)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21a433829) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb2d5e2ba)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ee35c63897)) (.fork (leaf 0x1e61d439863) (leaf 0x105603262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1422741081d)) (.fork (leaf 0x1622a452889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2744a893) (leaf 0x140850))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xd259d338)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be3446788f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x10e1f5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021e434859) (leaf 0x115623444))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3646a855)) (.fork (leaf 0xde1ac3384f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14224447889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xcad8e240)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e234467851)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023e470881)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e63ac71863)) (.fork (leaf 0x13623c45883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xbbd702de)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61cc31853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xde19c27847)) (.fork (leaf 0x1622b454831) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd9dac248)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 7 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ca1a432825) (leaf 0x12681c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e2744d893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d439865) (leaf 0x134838))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ae35469853)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x5a034)) (.fork (leaf 0x1822844f891) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ca31452865)) (.fork (leaf 0x19a2b44888d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11e80c)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de37c6784f)) (.fork (leaf 0xd219c32849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13a2544681d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023846e8d9)) (.fork (leaf 0x10317b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1be35c698c7)) (.fork (leaf 0xee1d439833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xba16c0e81b)) (.fork (leaf 0x15229c52889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1a626c49883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xd0d9a244)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ce1a433847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba3344e85d)) (.fork (leaf 0x106a0b) (leaf 0x114621440))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba35469855)) (.fork (leaf 0xe21bc3384f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12222408809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239464869)) (.fork (leaf 0x11018f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x120810)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d21a432849) (leaf 0x12b826))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc70881)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c718c3)) (.fork (leaf 0x19226444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb8d6a236)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x20230440841)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd7da8248)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 2 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762744d81b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf21dc39837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844e821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x10f18d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11f80e)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21e434867) (leaf 0x12a824))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4d897) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d6394718c3)) (.fork (leaf 0x18622c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb4d62234)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf61dc39863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d22c454889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16a2744c895) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd45a1246)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be33c6588f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1b235c6a8d3)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1bc3382f) (leaf 0x130830))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x121892)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a233464851)) (.fork (leaf 0x1d61bc35863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea39471865)) (.fork (leaf 0x13a2444688b) (leaf 0x126645274))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xbdd742e6)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be3746d85b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622b448831) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x2023c4768d1)) (.fork (leaf 0x111197) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xdbdb024a)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a1c545803f01d50cbe01f8a8a865b05b410f432b900620240a64327817a2a2202ec05d15190c8e2278451029d01e603c808308850c5e25589dd15290c460ae8298861f11440ae841a8613111c5708440860f343c11c8d108523229c148430391fa23dc0a842fb95be0762177c96b12d20532172ccc519b10b8e4a0890e8233046454442d387be0b0a168ca8d03ba2b8413741779dca05dc77342cf848e046a0bfc11b151104565448ac90229027604e817f15110b366fd8e0c859739bc0ba8e70858f3c1c16342c987ca13fa153c2a71e210b1e1538f0e858b252c54b42c38a26141a160c34715ea0d2215fceb308a63ad2157cefb0a363bf2153cf0b02f23c32150c8a105410a8e54b893911c10a8644f814c83bb0774546429d90ca219c552429b947a291c552429988322bd420d4297952e23845a288da8463343c1188d10852b05bc25c81de8527215c59c8854852322940a6428f8fe6270204ec09d15210a362808a988517105420e807f089e053a144ca8d02de12e40ca428782de10f2141ca9904ef2894506426f83ae2a32132c75704ad097642c8b3510b9096e5128a27068509664b789710299095e434886302a1095629284fc84a7245c4888aa484a30e9c1c7824d864e0ca40a5424b9522149404d821e8487047c090814e845f2224446814c8457026c5484229952a2a1c10d83b10296099c16b42258352087618f831b0295086e54383b10433023c07441a9855206a210bc3250646052a10acf2d1e7906660cc8d70842706646b74211833235b2107c1991ad508360cc8d68820b0414644420b820a321a101c105190907e60828c8283ef0414640417182e231ea0fac17118f107ce0b88c7683e305c463a41ef82e231ca0bec17d18b907b60be8c5a83d705f462c41cf82fa315a0e6c17d18a906fe0d58bf4837b06ac5f941bb83562fc20dcc1ab17dd06de0878bd2834306845e141b583422f020d2c1a5176906c60d28bb2830b2e940d88185172d06ce0d88b92835b2a0c141405f9506017a0d4c3a1071d067e08a8a88833335940008d66832b074c5464183811e02220c0c97312ea0532013ca9505ae009c16f417f8bf22a5a0becc5102b6314a0b8cc6f18e204a60b88a8c820b31f40b98c7e81ef309407b8c268017002c61b8c25184e04a40058197035630dc0828be517ea301c0058c39183a3042094cbf915aa2fea082cc27184a2f6c5658bdc801706cc08281ab17ee065c5f481a917b206845e4812902fe06040c1819502fa002c79d8f3916b1002e0058b6682fb05f45ba419583322dfa0c1c195171906060c18b9c82ff05fc5d64129833e2eea082c1ab032e043c0d081a5181630345fc8bfb17ea2f945f38bdb17ba2f545e18bb5020a06140c08b95172e2e445c28129170504165d28b9f174204140d641b3984230420d8c1b11702054c5c141b183022e120d6c667151106ae5f5816117d9065e08781a917ad043e0d581ad032e06140c08ba717522e845ca8b9717222e140878b82835b06945db41ab83422f120d4c1a9034a067c5dc41a983422f1a0d2cbaf00062ec20d0cbbd02aa2efa0cfc17f032e2eaa0bfc18302fe2e6a0c1c19503062e2a0cac199032a2df20ccc199033e3ce479b8b56833f002c5b2419982fa2dca0cbc17f030a2e620bfc18302fe2e220c1c19503062dea0cac195032e3cdc79a8b54832f002c5b1419582fa2dc20c2c17f03022e1a0bfc18302fe2de20c1c183030a3cd47998b52830b002c5b0418382fa2dba0c0c17f16ee06040c18f311e5e2d3a0c1c00b16b906060be8b6a82ff05fc0c08f331e622d420c0c00b16bd05fe5b6817d95062da2005ca7f16b500260048b17001505ee0048b15001505e60048b13001505de0048b11001505d60048b090015001e0048aef001500160028ab5000d05ce0028ab3000d05860028ab1000d000e0028aaf000d00060008aad0005056e0008aab000505560008aa90005054e0008aa7000505465428a811541053e5418a7f153d05365408a851539052e53f8a83153505264ff800a826f27f4005413592a2002a099c603000d04c62e68002825b16ec003412b8aee000a094c5750005043e2b98002821b001c2b880048217001c2b780048203001c2b6800481cb001c2b4800481c7000c2b2800081c3000c2b1800081bf000c2ae800081bb000c2ad800081b714e400440d98a6e002206bc3d7001103461e88008816b0f3c00440b385360012058c299000902be14b8004815b0a5400240ab85260012054c2910009029e1478004814b0a3400240a385160012050c2890009027e12e8000811b096c000408784aa0002042c2510011020e0c280048103060c002407f82fe001203ec17b000901ee0bc800480f305dc002407582ea0012039c14f000101c605a800480df02cc002406d81620012035c0af000901a6056800480cf02ac002406581520012031c0a70009013605280048097028c0024049810e0002023c0850001010e0408000807b01fc000403580fa0002018c079000100be03a8004805b01cc002402980e20012013c06f000900960358004804701a4002402180ce001200fc065000900760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x7d405f81a118d512ee0da8ca4896f06d465141bf9e2e06fa153cf09054d0abe77c82ae896b3bdc15743d59dea0f52259cef307a905de7678176895f3b340bb43739d960dca165cec906e5084e76282128423397c108420f9cba083a162ce5b05960b1473442cb859639da256ce15095737fc252cdf10943376c1e6cdc5075b0dc46d842039b02080a0fccd7f03f107ce6be81f2873b35e40f84371800e0e741d68d7706e2361a1d6c3ad1b290e761ce8da28333351c0cc41d39a8a074a0e7cd43039d083669f81b8800f127410680071a7a0f346a64007800e356a24ecd27092f344c24accfd091b339c244ccd7090b330c1d7ccaf03ef073464d41ef988206ca0e6c37b075e07dc0f78c63187e07321d7cc8b19190dee614837797fa304a0d8cb91036108565c781b0837f08540df83771e4506fe0df8f2a842b08541bd83771e410dee0df8f2882ef05dc771837b1db105de0bb8eec86e70dcc770837b1dad0dce0bb8eea8427084c76f837b1da9084e0bb8ee8842308441628e6c84230b2c73d420f841e0b14735420f859639e2101c203041e0dc46c7420f875a3672101c39d1b5507e60fc820306e23632101c3ad1b3507e61ce8da883e707cc0fc83711b1507e61d68d9883e70e746d341f183e207cc1b88d8883e70eb46cb41f1873a36920ccc19903e20f346aa41f1800e358a0e9c21303a60f346a941d3800e35820e7c211039e0f346a841cf800e357a0dcc20f03720f346a741b9800e35720dac1b5040602fc63381f2836b322c64841b3836607e40f881cf18c906ce6458c8e836306e40e98373036a06c40d983ae88ff251c54b447d800220043eb87b688f7288c5138273083902260aa80b9013602221d9c3b3152506ae51181aa86231144188425f800209a41f0825e88e324e44a38945064e0e521dfca49149e0a1c5484009897600241df85470ab1046e54480290042046a0c3c17308a205940f0815d030d045608a811882c31dac54940b782c202da237c4fd153111b62838a9888d31c4c547446780021eda0bcc17914bd05ee0bd855081db03b454344638eda2a4a230c7691525117e4708a9688b7236c54b445991c62a5a1edc00104bd055e0ad815682eb05d41ed445582aa0222073c0e7150d03c60788a8681d303a454340eb81d62a1a077c0ef150d0b5e16b8a948057054c01541d983b22a3216ac2d5152907560ea8a8c8397072c54541c5838a2a2a03bc00300ed07060e08a8a838f071c54541c983922a2a21cc15b0d4d088e1118a90844308845484227844e2a4216fc2df15290b7616e8a9485b30b6454a4435904a2a52219c17b14c910c646c8a96885f284c54c442d801229aa215ca0b153110a63b78a92884f1c3c547442594222a62210ca0d1531044e0898a8882230444544440d89fe2a621e9c1550ba107ae3b38a92837700242ac41a588aa116c551404180822a2a05fc1eb017e31146238c3d187630445438127184a30ac60a81a517f203145fd40bf837630941e98a87182230540d28bf9017e2fea1ffce27060638a21fec7691525070e0e18a8a85670acc15c814a818f0324063814a82c72a340b181e103b90fee4a087f110b90fce1f4814a852b00bc0118294822f045c54443d9805a053a1ebc9c5167626f21d7c3af174506ee0dd8c2e855f0abc78043d5855e3bfa1e9c1bb18610dce1b98bce83a7074c5ef43d1937a270417788170af90f3e71388ef1c5102a654a82d701520b621e6cd4b01ee35221e3cd1f1a0633ea1e1cdd710d637621c6c38d159e0e5a16dc2db15290ef654380e9159a039a1d9c6270ecd09560b78444849f0934284405d80ba16a454441db90ba097422187df152d06f60ed8a8c836f287c50d8aa48357289c1398414832f23ac4738aa482fb095454c4171950e03c455c80ec821f09cc2898414820b12f40c6849281ef2a4c07b824f151903de3ce8a8881eb054c2be40cb951e1c5c596871280170ecc1de810502e20684636817d037a06dc005810f032e06ac6268c3b189e2fe460880f517f230ec5e580cb150d03d65e98be701ee2fec5fc8c3d18762f6c5ee80f50cbe2a2207bcbf517c62fcc6048c1d01ee30ca0dbc1b71806304460c41bd982206f460e8c350016313a1decc8b19290ece6538c9883db322c64941a183da0ecc0dd8c35034206f460f43b3989606ec6178c25184e312461e8ad9187506ee0d08c19182106960c28bfe834306140db8c04830b06ec1d983bd034206941d78184877b0dcc5e843b383a62f821d7c3af15122e7c2d48ba0875f2e7c02e8ba0800f355c0038d58875b36440028d92873b367c1ce8d9f055a36821ceca950fee3682162c2c5151239841e38e62858b39841628e6286f73b4418b8ed286ef3c740bd8f1e837f3c940048f26837b06dc60481bf03a6065c5f241b7837a0ddc1b981b686ef074c5f1437397962f340498a8686e32a5c6c187df1b09087e10f8a9086df0f7414541d782ca07840ed41d397b602745ee4075951a074c03a81d686db0004152826904bd0dae4e28b3d137d0da63f989d313850d9e4358a9486cb2014405838e86b70d4c3ac829c86a71d743b08256867b0c64189814e8677140c54c4339953229244b38a0a866f257c4b0814c866b1fcc1d38a9486672a5416f8027083a105405883328077090c01d80ea866701fc0a743318efe)) (q (ReplayFast.packedGroup 6 0x180668785b91a210b6e54a82db15e20b622ebc2590bad057e0af8a8a8bff02e405d814a8bfb16f474c45fb8efa278c21945f9897210f22fbc4b9088917d63158629029917c613883448227044456681128bdb0274218434586962b141a2405180a20452049c093150d179e545849f0bcd17ae5128a168bcf00fc0e145e580fe11022f1c7d908cd17865118a168bbf2a340ec8abf0379177612381948bb3255c2ebca49142d1756543877f151600e407545d19516057c0e345cf8efe071220fc15d08a2107a2e6c2670295172e6e18de11bc60f0c6d784948b93188c2af45c7953214b454b889b0849019e074806701d5096e139825a8b8b2a54139849905ad01f60e1807d0389170e091812515451706059814e85932a6428982c88b3f3a8427b84af054e3aac75d82cb09660b1c2cf41ef830a07bc0938c248ad708742b8456782e6054213ac275152906d613c81b508cd06862d08cad151a2a2c64c81e9034232d466444e78ace139a109c56b04250b162b382c4896f168425b420d8afe0832003c5a10afe06c40038dcc83e715fc0f941f98afe07e2266c57f0999168e2d081a0839b06c42d081cc817f168405f41b98b4215fc0d881b883e306c42d0857f03e237ca1e4c1b10b420f221d7c1b10b420ebc69443778b4206c41bb41f78b4206c40fb41ef8b4206c40f741858b4206c40c2437b8b4206c41bd8d04898f002c26344af8ad612ba0bbc56b02ed12d62b584b486e715ac1b942cb8ad60b2a275c5a309d513a62d184e8841f159c10742118ace393c10845bf8b463a1a2dec5a31d1105b60b681568b770f1c6718cec8b731d8c3af81508b6f03bc55b80ec8b6b12e40b581948b672a2405e8116815702ac0a745b1854a0aac0a545af874a0b022d6c1b10b4232b41bb45ab9272243a2cec16f0379164e2b58ead0b2613f425a82cb09770a9c25982c70b3d06d63f787f50299002e2d084bb036a32ac2d4859d001506d60da800a8b5307a464b45a39cfa0fe473f45a198be31840af8a8a8ad715ac54641b183622a1a2b3c567150d167e78d81be8b3b068405f44c3898612e44e0453383c214ca2cdc4c30972271a093cc3d024e30ea02bc0570b3300cc01545978972124a2cac26b05020f6a284c5db084d025e29285088117025c0454593857e3aea2c8cea71d71163e65683ac8b1b14640bd440f9c0a386c71841859822061210ac40f088906c610a804103610096076802501d107a665f81e91981072e545814f0a0a00e40e5458b8a5a1494212458988822bdc222458789862a322c2c2b70562052a05bc099016d160e42c8b3310b516062d288588aff35cc13c8d748acf39441db8e5288b311342b3413388b204cc218457d9a1e1d7c6884143812603a209ecc3d187604f40a1814e8af712c455145799c3e38d2045c08b08a915de71a8e488aeb016429a457384ae05443e7885e8ae30e941c7438d87820e322b7c7dd13e2217a2b6c357029d15ae76d84c31db915a60d2814e8acf112c551456587262bf41c74563889612c42224561893604122afc5f307a5157606080c30295156e036806901dd156606080c30a19155e0fe81fb0989155607a81808aa704d45528137029227022a8c9eb139a271a0e5ca8b038a2b6c0e54147951602a428281c4828b051c0a28aa2831f063c0a5454f87c60f840a543f992ee0fe454c454d85b22bcc16e454b82a2095c3e8885e8a7b146c28984248a772a34120828889af135c29d446381ee118a17dca8d05f609ba29dc51b08410fce1f383f2848309041248aa28a730244160453784ce0f6a29ac0330186062c01542d385a62a62299c15d039114c63bf8a870182086a297c1fd03f6052a294ca95006e140a293c26b07b5148e07b81ea8a3b1e4c3ba84628a2b08fc231451182d2055a286c3f707ea052a283c1c115ca070a282c1e103ca053a281ca9504e612a416b45018a26142227fc62107a5131615d82bd029512b63ea846689572a1c0788ac501d5129604880ec8943380470e449d9c02385a24bcddd1be512566d98dc6873b36cc6e6420d841a0e72246cd151a5112266748cfe890b33a4682437786ee33620e6c1cd196d0f3664e8cb68793073465843ad993a32c21b8c371095a38ba1b8c371095638621b8c371094a380a1b8c1f1094237d20f8c1b9079a377a0dcc007075a3722003c371037207c40038d7a86e30dc46da41b9879206e424e8d4087930ebc24b8d2a875f0ebc24a8d16875f0dec2468d0086f70dec2448cea86f70ddc2428cda86ef07dc1d78cc683ef07340fb8cb2830705540078217030507360f781cd193d0d860c68a8a8077005c00a8a87017a00ea157c47f079101862628060836715341b04185830a30ac0d9837b188507be0c281ef06ee30b20bbc177055d12d60bb84b4895f12bc25a44fd9d623b0227dceaf1d8113e67588ebe89ef3abc75f44eb9d163a7a274ce8b1d39139e726821089c7389471d44e19c4638ea26ece251c71136e7118e3889b337ec70744d39ba637a2268cdd51bd1133e6ea8dea899b080c6df41999a6a0662265cd37033113266868d22898f338467a400b8016334a25dc00b19a1061625d8185180112ee5fe8c16837f3c540df420b9e2606fa0facf151e3107b67898f18817f02fc65d41b5817e32e2005c0bf001632f20d0c1b5194102fe25d81ed0416) (ReplayFast.packedGroup 6 0x142e6eb8dd90caa142a367c20f0bf9195e64c8a8b151a32b40f486568b971a9430685ca8d9b372c35d46cb818a07aa09fc13f02751b2671a84e70c2e17f42cf46c79a62074a362ca95007e1a9a361c3371389181e01786068d83332435046bf93822d1c4de46bd82821a9a35dcde10d491ae60b986408d6f050418b86a68caf0eb4172457f85ca33ba24bc65713810f561728488844701ec11142c787aa0b1a246c48d041a12542bf8496839f34b40e742df859612ea16ec2dd1529036606c8aa285bb0b7c55e82dc86d325544f883688d6b18dc0a685a701e911a63ba84688d631664126435383f61442132c35304c91abe48a87fd121d1ab60a684ff8be613fa355c6b30cd917ae4b38a490bd51aa624a84968bc71ef42f146a7952a0e9c16b411382262a22343ca99144a1082339c32b06b50b2654c831d059108de68782371a2107c620e84190a3607c2256c7c10959152e27b85fd0a9516f611b814e885b2524216454b9d563a5475d8ea70b7a12ea0a8c54b02a1191e42d8b1d10bd142e4388150896712cc16343218a16143c55141b18642335433981b08b3f1a1c2cf45938d0e164a2d6ccd50ce616b224bc321092d001e66a86730c8e001a26cc32109b10b3619082cc839b19cc0e643c98ce60f221d7c67319aa0eba1bbc67319aa0dda0fbc67303ed0616339818485cb3354172437b99aa19cc1bd44c799aa131a005ccd50016338467b42a78d0e0a9a163c687058d1a961908df68d47335466f46a199aa337234fc3211bf1152e3e8854b163a216a1adc9450b4e2152132c35b04ca0a72236ca9908da2bac206469d94b2116a34dc38f15a60e5a0abc15902ad00de01b802a83e3057c21341b999aa0c8433981b9092e1a240f844bb8d0e12d425d469987f2165a34bccd50ce60f2417285a906ed1a56545803f1516056425481c28d27274c4ae89be8d2302cc347c083029d1a36037802d0c0d1a2e54a84a905a91a263068dc28d0f3c0c11f8f04864337b41908dee878f34241e345bb9532259c2174237846e2a42288c1590a2111be67d8d070b750cee54c833b08dd00a6014814e832317f4755418f8322063a342c48d04191a0e1398682808b011454546838a261072340c273082519fe68782351a2119f6543809107620ab233dc39515fe0e4a33cc3c1017a0e5233bc5bf11360e841ca41ef83de19ce5fc80c517f5194e6778d030ca519c61628dce8593144c1f282c915d611b2337c3a5017a0e4a336c7fb0ffe053219dcb0d067519ae0a782710515199654381210cb9198e016865c8cc3375c19e8dd88b43073c68c8d2c8aff375c2b38dd886e30574228841284eb056420a406b868601ac1a541b18c8e09d42d0857f03620dc472341cf8c8e073a106c6470419074e32381d28997191c26541998c8e06620dcc647037107c632381f08cbf144c1ef841c87a7024c1e9436592ce27c44e340c98fe62a5418e83a106c900ae0648055005519765438039095500f601e8047043d11260b784488cb701740ca42779532224c13b46599532226c2154657862e25ec1fc84148b7316e4547457d8afa2a3a32acdd710f23762329cd1b19c61222328c069029d08e611c82268bf305bc2fc464f8b0e27c41434615813218522f2c1670bc911ce2c384731389193626082868c972a642df842a8c93146c289842e8c8f34ec0da8d38817f02fc6568cb48c8b1524321c31d0ae11906346869302a1029605080a5069118fe05980ad06910866543814b0aba086213ec27d07b518f604880e700de0d22143c525050d015e0c880568c772a1c1d8803f077918e6546818d032918de31086250299079e0f381e31545116e54b8431167e116a31aca95074209cc013401f803e00a40ea463399320f345458cc9199607a465583ac87530ea454a46318b7e06a2317ce311c660f3c709849c8c5b1f7c54b45c78fba2a5a2dfc8a3152d16f675c8372899313246838cfa8b6b2454449890e8b2b1884312818089d7031423044e98b4e160a108c21109d507ce10884e8839f073c0f940bf817e333a275c5bd09d514b62de8e9a840709d47168e4683f307e42bf82031b81119e0fc8dbc858b07e46dd4275858a16fa107ce4b041d08fe2968a90836b2a2c11f8a8681c7038c4b9832b036a09d423340b7803602da158c2b106361652299c5250b8d02ee2998a8a80af02ec02b4193832616d2311c3e10b29176e24c831706d5147628e8a9289ff176c27f42c392ce2a644b682c28c3f149412a4183801a060a2ccc0550b31172644e85c88acf21c419e88790acd17a605180b1087d174e2f485d309fd15362a68a94879b12dc1e644a5894a2a1a08bca890132045a30ec80f101a053230dca25084918663e48a948c2f39241074283953225d4141444b8946112c20e43eb87d60fb40a540c5818a2a1a08cca89022e2afc08c44e789ce13a22ccc0bb0316166230aca89022e2b040bf46138b7e3914162435d9c4e0d7471446118036006409e8a86886728b421945778aee083a307c3c3152918366eb8b011bb1182e4b589bc8c131fcc18b89c68b6f11440b38588855b16dc5434141855a1fdc54a413b88b204ec0a083228c0f02bc0a741ef950e30440f741d783ae2a32118c30704622a8a05bc243016d029e21e80a70889181644c889d029906960918125034a090a301c26705c1))) (q (q (ReplayFast.packedGroup 6 0x15042c6402b8122023c54684b90cca11f41f8808f151a035407d80ff032613141a3802a87e312ac01981af0bbe05ac262814b068f0fc41314075823e03ec08180ff01f201d2055c3a5011e1e24156834700de02aa23ccec308f211dc2b8478b823e12922f3cec30352123c2f3463f8c7e02942214789874a023c1a1426384c609f2339c9f10ce5105e13584168d5f221c3574021837a00840ca47678ece27023c3cae503a919e61d286788f0b274c545803f15291e0e03586070695022604780888f030fe41b6477f8a1a1dee13f864c8dd7388427184e709ee12bc0df84b305963aec75585fd0c2e046e3758e3680eb01d4137811b029d1de647a88fb15491d1e3a3814e84c3098413e475b8eb6073a398c14f06461cc22f6c5ed02fd1dde12386148ee7052c3b8c26b082911f65468505029e05942ef407d950e01f423e476f80ba2152148c62b0c520a4223ec24309550a4612c814d052211f23b6ca8703c21414121876b81220ab239fc2b30e7d1d760c6875c8ed3126c13a474d811e0ab2199c06b06651766511889b0bb11d26546818d097a1d322dac7f10b690a361468a988c7706d431d8a8a876b0ed43a44767969626fa3b2ca870762019a2c7c4b7151a32b465a858e8ec324e440287dd10a91d7e0da84608ebb126c05d434d84e60d321d4c92b07511ad619586b4828f2a2c5438a95007e019c0a3475b83de12dc65a86c10ca51d6675d84bb859612ea3abca8d037a029c28241618f2605823aaccfb075d1b46544809b0da11b7636e8a8a8ea70f141dd81e68057052c262802a8ea309c428243939512309c09383c8810736b41c9407b810601ec11045c5952a0e842e2474f9532226c19c474b8fe627c43a5474d83ca014c17d469d952e1f7434e474b8fba251442a42458952091454a4749894e1632122c7f3062e126c1b2412f95120c8c22c804f048a04bc0cf42df9d420b7a219c91708650a36292828c8e8f0c8c13f84468b571fc42d5438d8a920e3236dca8900b61b6c0cf473781ee1cda115c22b043d1d16528842c8e8706343a0c50503bd1cfe02b814a8e7b15741c745f79532289439340ad82de17da050c0ad014210fa30dc61b15310026295824900111cee0b784428d5b25d42fa45919d420afc2c8422f845e1ab239cc07b0102177a39bc12903291cd654882470e55163e2c787338b521b02398c1650bed1cbe0b281de871b0ad41c6472d8be610c2395ca910a4a05bc10f44498a4a11222c7c3cd0b1e1a8230aca89023e1852394c16508a21622393c425169a108208bca89023e045a392c461165210a2238c3a70b6211c2391cd1903a51c860c3814e8df325d437c4705858a1c1238fc9d30fe6270a38ec03f074e03aa38dca0913791c6600a8013002e072a30ccde509b1125e1e18dae886b125c4de439f8c3210d21c9cdc307861aa20fac39f07760e4a0dfc1f5037d1abe31386ae8d9f38147558e1b0d9d071e545815d083202040e347178a3628942364715893e1b5601f86d482a3095c0a842e38c4e0b8a389ce31041d1c462338dce841738cc107408983fa02220f6c1ed041517462e884268c8330f43208c3a8e1f14d412840e392be038a386c19d05a11c2e0c283ac8e0f18b415147059b9e1c0e6f286a28e03384424e46ff863a0e8434d46b1849a05f2352c0bd0d620e3a32ac03f074e03a20a2cc3d028a30ea24ac6bb0d4a195424a86010d091b866d6863c8d6f170c15644e98fe6161c1eb897312ea060454686e109d11a7e7108e348c7b0e741e186ba849707f41254321823e048c09083208a5b08ec22c44fd8d7e1adc404833688bf23b422f424b9522091c12542df8a5a3aac15f8ebb09fa0b7a265c63d150d07e626581f8833306640fc44cd89961332153c199099907d615381f483db0a9c0f644d98d3e1362374c69f1c151a8e34f8e08817f02fc35141d39a66074a350cccb0d411af63748a98895b1fcc35e40e3911212b2070c0e101c502de00c80b68dfb0f740c6849b0b2d135e1fc84d686a70fb41a9417b8a7e05ea239c31708e50ac61f082b08327064c546405f80ba017a0d6c62d03591a4603886908dc700e409081e5009e01da106c6e304191bee18e866e86b70d6c35645ab922a16aa37cc66d138116ce54485c30b650146544812100a1001661e8c3b000a04f237bc31d074a15921edce111c3d09ee13d83da8223160c2b7805d08fe044237ac1b508c11bce1948037855600da378c1fb03fa16c2377c18b0312052a1d7c3af041900de0c580368ddb20144de432986521bb2031c21f00c6089a376c24d07d60d4a329ccfb0ca51bae7088e1a8dd3144c10b846c8dcf24e42b746738fba19ca357c93d0d5d1b961f5846c85cb0b9424246e399c60eba370c7f30d6a205c26146df9516100c20386dd83922adc0e341a183421a82319c6330d411a966f186a48db703dc21446d99532060434346d787f20f7c3434321824a0f7c190828a8dab0e9c17041b9951a32b40f481b88d9f38c436746c989b6387c36446b98ace0b72287cc3d18761ae409e43ab883a2b6c20b417b894e143c1d5823d02f514460c485108da700fc25483a70b620b822dec2ef07ad00160028640846b343c68882350b790d4e0c483528da3091c088440f881e184a01ac03501d1164e30b85fd0b251ade4e286b70d7d104e20c8b0d0825) (ReplayFast.packedGroup 6 0x184c22bc21105bd06960d2845708ba170a189c86b06262a520cdc1d503360652197ca87036a0cbc074416782ce1112247cdcb07371aec1cd8dd8890f338c242848183de195a001c237000511e675584f90eb111de137858f19e611ba09bc855026e2172223c47f128219ea21ec31107e610e600d8324885f15040d7441b847e292419d41c587be116420d4081863a1402001c6011522000c33f814e80db25a40e24029810200a2026c04d00da0882214ca8d097e05bc00f43d980ce0f642a6441982b20f8c20c440b92ba102a20aca87023e19f2205ca2303750ffe1d2832487e70c4402f43f1857a16621f4c1e5009e048401c829500ed0ace159810484bb21a412e415782960fcc0ab43e790d216020b1ca8d0316091c02a816286af09c41ab834087972a6428983df05190ed629283df0b6d0c1618b84990ecd03d64b389f11379011654a885510c203d418280448747259c4f889bc87371aec24a88711bad0dde3808e3286c703dc0f540e39006038a069c3df00bf053c191805e819b03340698342869325042da4347848e016c0ef432789360c42192ca8704861dac0a742b9952a0aa431a42b7951a12e42ce42af82de00820f0ca8b02ba078436e4293831a165a080c10b0202049c3208a8884f713a4549426f817e168c64c407388a201ca055c0ab150d098e1e0847f0b8e0a4a0f1c3770eb5018649c806081bb037433941db8eee2a220ecc8870b55074638e8a868393195454341c785521c520e2c8890bc5070e44585ea82db0fdc0fd816c83772a642178b45084102261928088835f08f41da41ab856e15d20d4c7251525015e15c80568327223427f402f805e389a0c0ca95074214a209fc54905521bfa09dc3df0c3d04a607b821e81f7146c0d58b0b0d01027e18b8766811b023404f843c804b06d401240ef8a0e2a2a05dc6e1152902160b983fe80fb1c9c54c4075888e2b8c2214073950e113c12180ff047a14b2034c4c50c8900ce15a867880572a4444d88a10b7e3b0c5468033056a12f45498a8b031a00ac1fc89bb0302054c0b7862309362a1c1d286791512165429186f50cb615540208219038601cc288402b9d862a345458033097a2a440c98ec300662a445458749151a06344508a93097a226c15a802b152a222c5a285bf151e01a402c807d0542056c077849b0c9203ec21780750a8e121c39281b50e122a1c05d875d08720e94094813b074a3b0c24d81af082a09c4135814f027e0d64042413b839206f409d80f707561b2c13580ab029501d67618a8d0066226c15a8a8b0b7e158454383a500e9064e544824700b605bc31c40fb8a920352077cec3056a2a34511842f0a9203561f2856080fb016402e8ec3031a0ad43ff862501ea2a1c02086f50176288c21785490dee030403e40bb950e0e94761849b0c9201d40e1813b02b20eac05ac26b043101a65498a8f1d8600cc5488a8b0e922a340c6889f097a226c4458b450b7e0bec0f08725016a18dc2918068816b056c76182b5150e14d41d2818d097a192403a85610a9210bc38484390e6e1b2c055814b04d609ec035814e80fb0fcc2b04069951a3b0c0b7863880672a4c5a2802b1136222c2df889f151e2a2c5488a8d02de2a54761803303ca078c034824703a2148c5448595018a18dc0ad8649150e0e940f081e51d8602ac2628535071e052c243826300fa1412034c06915223b0c546818d0512017425c816f0c920f7428c89b912ce2a1c1d28061052618b421e873b0a56116419183510a7101a6034895d144610bc2a483ef012e155c37e406995223b0c546818d051201743f9806913e21f7442a8a87074a0182034ca8d03ca3b0c24d81e107ba19ac54881e300d214ac2908085150d01a61ee84b9088a01c402582c1016a151c37e83630375012e034804b044101c60388065044102d61d1839b08b1021624d83a501220b041a881e7047a035203ec26b00d5018623f8945064e19ea02fc271075500ce7618a8d031a05bc25c81bd0bbe0764124807d0a462a242ca80c50c6e2a1c23c815b0dba173c019803900be01841e586491d862a1c1d2867b02ba2a1c1d280ab02960abc13580b5069501f607b8428805f38a41ae856c8057222c2df889b168a00ac543895d151e288c761807d0a9210ba015ca93111609cc761849900562a2444d82a9074222845a285bf150e2a3c03a807d091e1c9454581b5007e1c5434a84cb0b9e071c303802f0f06053c09f864901461e0203ec2730742126415481a909d606d45468a8b06c202ec01f8715038a1a64324878280eb3b0c24383e907ce1cf2015c02b150d011602282d88057226c76182a90b7e222c4508b45017a19dc5488ec305520e8434d807d01ee0eec33c80bd091e120423b84870a82151c015819300ea2adc545407588fe01d404880ef0fe62a34761886b051205bc14a805d037a076c04287390ad103be13982e080eb03bc08f807501f60074136826f05c2181c1a441939d860aa42e28ab7151501f621483a1036a00ec76182a9017a1a6c2478477090e09cc31d8a8b0bce01f434a808f0da6057405780a30a6e04fa015cec3055202f41d0869b091e2a2c2f3802b0ca901f65438a8b007e01f209fc2c1011e02440a5814f02a617c40c086488277102c0ae8407068a01ac2e04139827604fc09c832281ff1974252832281ab)) (q (ReplayFast.packedGroup 6 0x1a246e5405195120f0402840b99512026c02d824301720b3a2d6c587151a091c0b7804f032916a607b81ea83df07bc3508cad075906560ca8a8c839f338c0e7458f8c5a21720e7c1cf19f60f522bdc4bf0af514862e785d088270d3c282414d8b62104c545825905560532209c08915110446018872a81bf037c0888a8a81bf16c415489f102aa16f42d882ab049a16341548155054a157437880df0a42104c23f837506761a7404e818288270aa414f89f102821d9c40c84130fba2a5a088c111152d104e323885b00ba1b445464111895200fc1d3827305aa163c2d882ab049a163414f89f10de20a942ae808b028204443ee84a90c8e0cf418c815d0646104a088c11106ea2a3c0e18525067504462548a890ae2026c088833d02ba0c8c2094111951227c408882471519163e15489f1028225544de458d84e6144c3c445858d8216a40c2456b9266244c487448987aa16a4244445f952e17bc22f432d83f60cb2023c4f308dd00d60238034830b06143508cad0e150fc626a84f3099211bc1f845619bce1a8a29ccde70dd113666f384d8899f3794374446788ce133a296c4671ba10b1616284ce83a7346c0e941cf9a36073a137c26f19e1002e137800a817f02fc67844f3817e33ca26ac0bf001512162d68484891316b424443cd8b5a33ba0f7c1ef079912de0f784b6830b06141e644918a5a2a32070caff01c1004600885c682fb05f454c4167952201ec0b3411382262a2216bc9d305ad120e3c58a86890328bc2fd445b952e24f429c406d8ff601b206ec0df01b9039607285b8854324f4302890e833307bc2c781ef096e02fc6798d2505420664363846e86af34940f784b7017e163c15081990d8e116c1ab447783de09bc2c782a11a4a11dc1f8445b995a2a345448c27024e1a5a223c1a104de0d5c0f78656885309bc0d082a11a4a0664363848106ad02de03880b687e31b1c0cc43b7830a12da1abccf319de0f1a150c00b19e613220e6ca89184e049c0e642918562157213cc88b152d098e0ad816b03120fdc19585b50ead02862f480a105a909660da81a884930aac0a6408381062a52112cdc31b9617120a6c3a5054a00fc10c413f82722a34548824902de10a4026832282632a34192876d048e1994027870c81db2a1c1db80ec801f2a241e0800e82570a7455289ed10bd00360068a8681c3155c04b40c986a61612006c44706ae152454b80c906ae2a2c2a48a9704b2003423f89450df62a22064c5bf1136227c1508637025627c4544813f0cde098c54a400d888e2a5c3ee85e1086204c41958a970fba1784218835707ca2a2c4f884470a9200340648225151a038415a856081c304c430d8855151204ac1f8814d000203843b4814a84b30d5c22383e5152e00342f086270c5218ac2fa82911512096400082790c92175c4c68769151a0fc40a54447951a056c1ab800d098a0f942a48a8b09360a4a064c95706ae15244f880c91392274c54a83570a922a5c2f080c5151e1764318858c81930314064435793e2259c4de8a8b02821fcc2654333952a09cc18e833285f7067c23f85ec844b259c324400f9512016c368400d811e0034007821709aa2a5c2f080c509e60e8c3118a890c4e15ac37b8225074a12442418a95088e2a344f887dd0e96186c22d82971516017454881fd01160bec28983570a09188e0448a9089e7259c047800d001e085c26a8a970bc203140a0864311361ff454a83b1142e096c54744d5952e2a3c0e1854909aa13cc3c48273152a1fcc1d1461b8cd2199c42a4607951605640c482750ea21b722f5ca8b0a2607840c583eb0ee5179e0ac86dc8bc70784121418f894218ba0abc18f02ad17865248a96844700540ae84130d22088a2eec0eb02ba03ba2e5c9bb04ed141e3278a8c86ab2a34260816f06aa091c02d878683f309bc00581a119e613240f7865719de0f1c36381f909a613646f28dcf08ce194c0e743498c4e0d221d7c685075e15f428343779bfa12841bb45c7950e15743a6412d825a21522e2c5cb0d7515c6011802d02290d56546805b098215c2140c2810c990d3e1aa834f03cd124e1548549092517060a08909072916e608685b88b6b161c25c86be8b572a64445861a8b4b2a442c38a8d048e1cd40b78109032b1e1c0ca459d93ee1e6c3a244798bfa11e2196ca910a4a0cb2115c23f045516664ae836a89cb08fc272842a82fb14bc0be4085810a00ba294c5291c4d16364ab85e089a309fc2278074899f133c26886891b9d157e0f786330cae157a1d6c1ef0759160618e84548aeb14fc2a28aa28ae71fcc2b9411380b60f0408942d3863a0b4a2b8ca8d02de17722b6c5b1074e1cf22b4cd250d8d157e3298d25039d11562c2867887b3023c22a40d38036007400b851301a503ae07580a907b108a654481a50231051e54581470312062c114417586a205d22aacdc307861b322a0c9f1100a270a12ec5a504b9077e02981e503bd14b60b7805d0a5a0a2435f412d825a217a29cc89d0e5914de3588a9885af0c5c3c282d68a5b01742c38194885b29443cd89ef0859102e2058a988a531de47144521865603d2288c9f10dd9141e33f800489ff06dc0dd44f99142157a274c51b0a2606ea265ca95076200fc28143418a2e0d641a043b381ee091c1d98a88892b2a5c70883cf1c3638d4718845d8c2e) (ReplayFast.packedGroup 6 0xf7c1d8874709ea022a170c4a905c102360b785250119099e01f81890b6a11cc13384ac811b0624046836a85a72a5c2058a8b05a614fc2a283f708272a5418e84cb095218a420982a50b621bbc2f343f78b9a274c3f989be85a72a5c2058a8b05a62a4454a83530ada132a169ca91152e173420583eb0a4a0b4a0bec31d074a0aac1fb817c8bbf1dd43be85288bbb11fc49c86fa8adb0c7415286290ad9173654b85cd0a92102a2ecc107072905863ba81608b9b173454b83e508150e3e313838e8b9b2a5c2058a8b1522149437e855701010ec60d583b087d3251442e41578652055a113c18d048e0fa2031c0630d1e089a2a8cdb70497155470241fb875a3262074c05b1522091c0748111952205bc12540e98efe2a441d8816f0a4a13040c481fb0c7501662ef81dd0b0e1dba01eca910a4a181402c83b1007a00d408880e887631434140814a84cf02242e6408d876202240a5808d04cd1406313879b03d513fe708810c85af1fcc2a884fe804f2a442928a95004e12a41ef82d70a01098e54881fb00c6098a19dc33b1531142e65681b9041a343c68880e50d521d8c28545a980a6181407b81ea8afb160c42e862d0a0d14e654c82b10a5e0f2a28fc355151112ae54c831d0a3d1226229899082af0f74545818d02de14bc04b81570caa1b7a15bc18d0482079c15b447980161324671826e88af36b454a8dc307861c12204c2590e310fee13283fa87ff2a240938c2707261222144c05d05110b3e26782cf0a71004e00d801900262a1c05e83fe821b119c1d082cd08f1042e1ef85b50812187a080c3a11c3e115a001ccad1b860ebc354810d1b861aa4080810b0005105654581e919320ebc67d41519a1e3444072876302a110061528332879312a420a83f28743370c38883c8866700fc25482690d4d0b5e3788332842b05043f984ca81cf100410a404d87422a1c01f82590122019c07380c50a46013210dc2d70b31051e5458a87007e09643b281470142086c04685050bc206f224fc2bf1d1a370c76184670e220f2416686c8892336e46e585c481bf0d4c06f448d95162a1c54a83a7007e05342ee40e59a220394687410d803a006c2ec410b821604342854481802600542ec4425884a0f7411f80a687931c0c24b8622849309242058a96873b1ccc0f7439b9b5a02ec1ce853884932a2c124431392361202124c64506262a545488aeb0492031416987f307d616a40c6849084930c4c3228a9103f607f45758a95150e092403483eb05a5001633f857d000a0f22189ca8704920e9418e864500ba127c54881fb06261bc41fb80c309960fac35e431383f61bc43874101995a304454383ad03720f543088101091909866088a870d760e6c6eb8dd907aa0c4c438850f079109261248a950ffa12ac3138a9102de16a413044ab84922a543fe8a89152205bc123826180ba16d40ca424980ba201412486270b6a16a40ca816f15210926324896112be17d41fc8a89100a2a1c1d8803f00ba00dc18e80bd0b6a16a43af8195095605940b582430492098410c464995122a440b782470c7a1922219c77d13a210ca32bc21904cf099c16b465581161412329cc2504190ebe60883ad150e0f541d7464f952a00fc1d8827309962be43454649893e1bb21fbc3f507ee18e224fc4b907de127a322ca910a4a0f7c04046418bea076224fc18d093d18f602e85870329124e25c8499092518ee03187408c73053439e46358aae1bf219dc32906750b9617281ce8c671fcc1d18a988b2733ec2c9463183560ca2317c3530da2052a0e9c57f03a5035615a854901a917be54480bd0131031e54480c7001e052a209c3a1082502ce05983aa8b7b0ad408244df93e216f21f5c7f30d250b762ae86f68193003c06442b99532144c372422393a60cdc4df418f80de0b020c0c2b9031e18d2057c7290e8d009e5838a9106a62a5401383a10de216c4088843a804f2a541d08b070bda10ec315827309520ccc0c082dd004e13b426f83eb015e00c4111814e83a733ec68185ef03a518ae139851300d518a61d8808f0875188e6db85b8845f169c1174251829a0942209c2730a2617b403584128b2715fc2c9461b984e19d4612460f8d76338c003460582de13040ca45fb831a03d22dcc52d0b7117be67183d487db27c4305427587da09d22f6c2730a260d2a21dc2730a260d0a21bc437087606520c7c14113e226f20bfc4e71c42063a04cca890132047c0bf441d87d61072245c3f9091626f223ac3f908ea0c5c1b5428f89520c5c1478a948bd30edc6568cb484f309e450b42c98a920b222c9cd03039d11e670f84dd1c6a139c30b847885c309cc1704457893a38dc7188203041e115a1cfce1f04db381c24a418f9d1a063c25086131c6e3a542c941719a4a2a3454581e9034215fc24381ce81e32a2c24d81e0816327c43b040a38036007438f89c3152a0c5c3c2826d07620b5419e80b10146217c22087dd152d03b6543817101e203b4020839e8bc31bbc546451f8a2611b211cca910a3e08e21c7c0c5071d0cce54a851307420cca0c7c18f06ed110e21f8b0f088509f60a5821d04f9127e24f84928bb3198430745d7952a0aa426544d98c320b3c26c4561873a18f42b08e050ba115de2fe802f0aed174675086ea8b8f36dc273852d0b3e17f430b8e351c3e16e63818561059f)))) (q (q (q (ReplayFast.packedGroup 6 0x1ee0058a970b9a032c0c98a9102de102c2928a8b017a091c03d800b152e17342058a8b1522032c12380bd02de14941d3803f016e033c35787f30d7e169407384f10275033e0748b07019e05044028395020609640e840e995162a5c2e6840b01d2039a03dca9513a61fcc35f89bf0986088c2d683f9032a187c0538625021203f437a822100f6194407640cb99c62a5c00583cf01962a541e18dc318222a2c548835709a636b469284b703d2073436084f3195a0e4c2bf83c70d8e19c430c85931b6e155416784dd19f60ffc2e68a950fe6274c5448a9708162a2c692816f0a4a002c0718ec30b6a1afc1f589bf0b5a3bc41fc8961014e190411a8e3d1c221a1470f808304d9032e2e6800b152e102c5458a910a4a05bc54480bd022232641d38101160e20140a083950776384471e8c1106ae349425b81e9039a1b04279846f0d8e370c123803f016e338c0a38daf058a19c467d8127184e0f3c7618cad07260ffc2c98db709b2123c26d82cf1c3e142c70384951de213d439a810701f206540e88331055a12c411d80930aea08e40654111952e17342058a8b152214940b78a89017a091c1d3803f016e04040a380cf8a8a2c1c29f852502de02f412383a7007e02dc01b81110a1a16d409d82870c3e1d5c1c381a50dde074404380ce828f2a5c2e6840b160e2a2c544800b01c6274c3f9836b12c2190409dc037022214341d38247017a05bc29285b50d7e065405387570b5a053c0c48167029a1762080ca91152e102c292816f151202f412383a7151600fc05b80e9152e17342058a8b01ce2a22074c3a7048e02f40058a9714662a2c2058141100a1a941c8815b031205b419680f90656057c198850881cf00dc088850d074e091c05e816f0a4a16d435f8195014e1d5c2d6814f0312059c0a6824d020e0e6205bc04b0ab602da067c1a30d8903363e489d31466122409d40a381462a42002c5a1000a073a051c643054a05f2005c0cf07f20334051862700162a2c54b840b1522193417c85230c09033e54585cd0016033c32740a39516002c5448a97081606ac074408d8022052a005c0cd011a189c2918a9708162a2c54880cd100a039c1fc808d02de149449c83a5028e039c2e68ce3019a32b454b880501462a540468627151632641d681e919f60f5428e8dfd1a4a12dc65a86c109e611bc36384570786370c6d6800b09920a9c26982cd02e236dc2aa8e051c42138c189886710d2218c30086850106128469284b703d232b465a86c109e6257423786c71de23b0c35f89f30a52384408041478afa09242d3863d0a7e0e2c19b86470b9218b40498309027e0ab2073c5cd0146033c54a40a395220334051895d07f2039c1c584aa81cf2a441fa80a3952e102c1ef83a5152e102c18e862b151603340468a910b9a2a5c205814707120e2c124816b0186039c0514147819a0234313814701ee07aa0a3ca970b9a102c54880cd011a0e940b780cf100a14942da836b062e051a0b5c6270a45028e49c88050afa00fc0b78525019e1d5c2c3859b0146215418b85050c5a0b6c36e85e50679039e01f83a503120dac12c865681cb0654053804f0212059c192408d984e0edc54581e9019a17346568cb50d8213cc54b840b15222a2412381271a4a05bc2928dc3063a37f47618c1107260d5c2bf83c70d8e023454a8dad08ae274c1e182c5059a33ec2c98db70aaa3814710811b09c60dac1fc895d1de2338c64c850b02f612ac1e5856306ee15141bc820f04220b7c0728d0f060e07fc2d9408d952e17342058a8b152203345448013017a201449c83a5006e0fd4044850d048e05bc292808d0b0e099c2cd80a3062e1db436e8059026218b42f2408d81121434123816f0a4a02343ab40e59c2206c2067c9d306d50336548816f152e102c29280e505a62d1c1fc831d074a2a2c1a98513042a157413580cd0686033c261861f01ce101407740e585a6257454b840b063a2a2c07281ab0a722a420b2c2f705e60e5208ec51300260c7433c84c105e60b9c3718323088605940b580ab08a903962e682d312ba3bc471e8dfd151607a47618dc3152233ec6928ce3084e32b423c826f083e2a546d683c3054e134c64c81a1059a11bc67686c708ae0b9454882471bfa107c54b85cd08162a2c69282d307f225746718427195a09bc54a81a108de1b1c22b84791b5a0a9c6e183c309a60b3464c87f3128a05bc2928cfb1de238f418e81e91d8605ec25583cb0ac615142af8db7075a15541ea8e051c42046c271845d06ee020c3428d0f1a22039418382310ec607fc2e183bb04ae10ec08e42e5984a1c2c1728db70aaa3814710811b09c611741bb8083075d10ee02e857c883f0b4c54883f587f22a5c205831d074a2a2c1a9898512fe144c21d84a90c5217b41398093083e1b4c34683f4884f338c5458d2519f637f40f48c27076e02fc23982d315222a5c2058a890222109a239ccad196a1b0423786c708ae304416985cd12ba338c54581e9184e0edc54a8cad196a1b046768dfd098e02fc2648d251b5a0a9c6e183c309a60b3454481271de238f4761839305ca36dc2aa8e051c42046c271845d06ee142c64c4427951600dc1fc8a9708160c741d28353130a25fc289843b095209cc0a6827d0126107c12183f58662109a140c3f505010fde29284c103560c741a983b50a72) (ReplayFast.packedGroup 6 0x32b465a839d09e6132464c83ad151607a42bf83c7099a134c16687dd0c8e219c4a2825d02a21d2c06e842d0a260c7471e8e8d0112152476180f509be3bc40b8862119c636dc0d481eb19f615542ef861b1c0a13740dc817e81130f7c23680970c6a03d2034c00b004627c418e83a5151202f4545817b15220d4c292808900d20f5c1618545010d01fe2a886ea80472a2c01185491522002c2a280a300fe30943f98a97128a05bc292800b06a612dc69285491d8605ec0f483df1d42144c18e83a51bfa32b465a86c109e611bc36380a709ea09640d487750efa033406580c50d960e142ae85230f3604a41358527013a0d2c3168423052e06543bc805d026d033654b894502de14941ef861f0882161c13d862d07ae1c6c2f98a070861032e09f80fe815325143f983e700be0fcc0b983170c1215cc2e986f8814f326465683ad1a4a0f0c6e181f9057e38f47468ef102e2338c1d084150dd636e4125407f8a4a002c1a980d307be1fcc28983a5017a02243b6824702de01fc07283250262161c027843505a209ac37740a382f60e9454480bd010d02863168440810f2a24044835301a60f7c289807f064a04c42d686e30cca0a3c2b880d10476071203fc15d02c6114420b814a80f709ac297402395160f7c289831d1522008c07086fc804712dc0058a9119c602fc5458d2519f60f0c6e18dfd152e019c5448c250bd216142af846f07e215a426983a1059a002c1ef8513063a157c64c8ec319c634940b7835303d20afc75083a51bfa38f47468cad075e36e41128e051c42046c271861703e617f427b8eab1d760b2c0bb81bf058e084c2c88e950c260ddc041803f095218ac0a68639021e1a0c12f860307e60e3c21180230a46066a033c3df0a260c7404b81fd02de149406987f3074a02f40fa86fb0bba0f14123876d00e60eac220826b0c5a1bbc02c406389360e9400982430c0e0044262404b84ea16c201ec7f30a260c74254858d04e609d423886d310d615ba014ca9506a60ccc0a5400b8b9a002c1b48a95151600a40a0803f066a140a016ca9506a60ccc2ae40298b9a002c4f886be80172a5c0058a8b0b9a102c01481ab098200b454a89d315220a04297851f032600f40258b07137e1a4c1fc810b0519012e2e68a970816002c01484c1005a2a545488a8b0a3e064c01e8693152e102c0148a91151606ac140852f0a4a0cea01ec7ff0cda0cdc35980cc805b00a45488a8b0b9a2a5c205803f053e147c025802d0c4e16a400586af03560a04297816f0a4a0e9c26081eb01ee18140318a9708162a2c014803f1522147c025802d0c4e07ac07b800b032605bc1d3861d02b6096401e406380ce0fe43bd80630c3d019e26089bf062e02a416c806305d610fa025ca971516102c14083530ab900b654b800b0b9a2a2c01483a7007e0a7c548840b0a3e00b458383950982064c033804b098201ec174854c80f70f7c1434067952e102c1fc895f12c2193431b82f503d603dc302404b93a6033435589be805b2a5c2058a8b074e18c42b2402998222a5c00583cf151607a42e6840b1d86370c548852502de34940658193128a01ec6128cfb005a002c54880cb152e1734071819308162a2c01f80cf00522cf440486c309fa0c5c12c841101dd00b654a8dad13a61abc3f983c307d626fc2618e3d04463bc41fc8cad0b4e029c2be81fb193210a40d0844710c6074c2c984d30a1e19c46db820d1c2218642aa80830736136c1cf402983322a5c2e6840b0016038c54880cb0326033c6d78a8b1a4a304425b81e9195a32d436084f308de1b1c1628dc30ce21afc1d38cfb00f630940b78525079e338c6768d03000a36dc6e584d904c20b3c26e804b005203141c58559070a07ac71e850701ee098c2ae8087014500a6025800b152e173407180cb032616d42058a91019e2a2c01f83a702de149451980a101ce13bc2cc82590c3e029c18b81d10286019c077802900fe14840a781890059039e6718e3d152e1734205800b079e06640718a910196064c0678daf1516349460884b703d232b465a86c109e611bc36382c51b8619c403d8c2519f633b468180051b6e13646e58261059e13740514087810e086a016c02d029a0b62050c5cd00162a5c07180cb03261afc4f589f30b6a102c54880cf151600fc1d3816f0a4a221c21983870c4e07ac07b8793032a065c07384ed08ea1cac05082d9013a008c0318707087d039e00585cd08662a5c06586bf13d627cc2058a8b1522189c0f58793032e05bc07b88870b6a00fc1d385250a0e029c31682a3013a08840b384610ab6053c00f833081473bc454b840b01c6064c0678daf19f607a47618e111c3e12547038c990005012e54b85cd0816002c0718a910196064c0678a8b02de149402580c503d603dc131855d029a0cca025c5cd00162a5c07180cb03261afc4f589f30b6a102c54880cf151600fc1d3816f0a4a28cc025895d111609e451e859904b206a418b814300ce1dd405085050a42062c0c4825104a60b8a025c249152e002c2e6840b01c62a440658193019e2a2c35f85b5007e0e9c0b785250146189c0f580f704c605341ef8627152e221c4a2816f0a4a15f4073818b01d21d5c025832e81d3189c23040e78a0e18b429b852f0ebe021c033845f0d71033e4a289d30fe626fc11183f912c2169c35a881b0af9)) (q (ReplayFast.packedGroup 6 0xf60068a97153200b44b383a51492192c00584e915222a2412380bd13e21f745458245042a0e8c03385fb0bae01842b780f110d61b8c0a7827106dd00b65488a89048e02f40b78a8b005a014400781db0982044c0d583230a9e111426882090e4100b65448a9102de2a2c01e85ad024202f4027811508fe0eec1e286e3012e003454c8a97005a222c36b85ab047e016605e83a5042a01cc050885e805b2a2401e8121017a0e942ea8dfd1522013c08a83c507762a2c1138ec30902370c0f4800b057e3a8461383b7001a3bbc71e8e8d152e30441568073039a0e7404980471a4a0d5c36384d3059a016454a8dad08ae00b403a86ea812f0c641b340758b26154202cc4a9006e09cc03b81f0807b2a24545803d152200340058a9707ba0c9c10a83a50936063425c816f048e02f454c8013087a0c94191851b0a32145c21280750b7e18b433d80610ea6016201ec0971b5a2a2c0f48c27076e304401e81cd073a00b46db8d250b2500f604b8a950786309c1db84d5182207341ce84f3099236b402384cd151607a4006802d03a60b146e186710c322a5c01e800b079e3b0c15f8eef1c7a3a342aa82cf09ba139c2cf85fd0c2e0f6c71a409795122a2c01f83a700162a440b7800d15322a5c01e888b0dae16ac11f8563048e02f405b8323088a12fc04ac3c90a32145c19f86b6807b2a2c0f4800b057e3a84613800d1dde38f47468dfd007a2a5c5458a8904e600dc03b8d25184e0edc54581e9001600347778cad196a1b0402386c7095206646fe8e3d062200bc708849f0b261c2c64c403d952a0f0c6d68ec31b860edc6928cad085232640d084d30e16011c16681d30b2600f203bc3f90a9e13a418f8788805b32b41c9401180260c8c13984a9006e106410e802d006e004c19184a904e6106410e83a5017a0f2418885190a2e0c94029808f002218fc09181250af5019e08b809908fe1dba029c5b104f9012e13984e90bb601ac145402d87f2153c274878880471fcc4a289f10fba137c31285a707a22182006ca9100a6012c0068a951516037c254802d06a60964246400d80ee2a2c025805315222a5c01181930a92003403340779522008c02983df152e070c255406781ba137a032c3a501fd014e548816f07be14942b1804b00ca1624140877b089a2a2c0bd83530c6206ac1d8855d0a5e022c034850500a600e40338545027201dc18582410c09019e2978a8b06a614941ef824f0806101c12c81c080cb3844548816f0a4a002c15f83df1d422a5c011804b03260f3c6e1894500ce02f406180c51a4a30941db8a8b19320d4c19481850aba13cc23783f10d8e01942a4838503d63b0c01680f70f361e4c3f983c309a602543f9894502de0f7c254826906da1b54316886b0afa18f43234095812a13d413d84eb02520a1c0ca877d013a18b402e8297026e065a032ca8b152e008c025819315220d4c0618329018a03044a2816f07be019438b809706a61574061832902f62b3c4a2816f07be14942b1803f09520534134836d072e00b425686d50c5a21ac068857d0c8e161c31e80810c3d025e54a80970fe6058413d86cb09d6148c30f82870f361df40ca84530c5a01742be813710ca099414e8197053605e2040c44d0481019e6e18e111522149400582bf07be3a8454b80230096064c1e780670a9214fc7618d25151632642d1808100ce002c1d38a8b0952151429f83df00961a0c09c83310351020654a83c3034213cc23783f10d8e134c04a827b04b2187c1d280ca80cf019c5488a8b152a012c04b825900962a4454b8023032605ec29283df074a0204321855704f6032c30f40a7951614941ef80ad0dfa0af415d844f02ad025e1ef84aa80cf019c548408d874a0ac404640959de236b454a8e3d1d1a370c1e186710c32136c27384f709763aec75585fd0c2e38d470f84cf0aaa157c6db40878bb60c1440482ee80cf14941ef86430de20202025c0671516002c04a806715122a2c00583df152a12a401f817b074e02f418e85130df609cc025868303ea0f142258321011e021c22c40958a8a2c1c1ef8a95095200fc0bd83a7151202f428982730a06012c34182d506ea023c114834d012a035c0974087847603ca033ca8b15120e9454880670a9215140bd80bd00ff002c04340679522019c0118a9703860f7c255406795122a4412380bd07be149403380510c2a01a2033ca911516002c03385490a8a028a033ca8b1522002c54b8067151101a626080ae80cb126c26282928047002c011831d152a1634545804b952a09cc28984cb0952012a011c02315162a44032800d80160d4c0d5817b0a260c741d283df09820ac429c82910a5e0b740a5800d0a8a022c0c185a900be0c8c1f98187046608b422484a3040a2a8c21b83b905e20e52032c02300ca2a2c0d583a507be0ac4548852506a614bc04083b105220fdc047802503510196005802315120c743f983c100ca01fc0344089816617c2034c31d071a01a418b876680d32a2c06983df0a260e941878607048601a203fc02315162a2405e811c80cb2a2405e811f0122046403285ae80d300442c0403d88ae01fa011c00b152e008c3ee89f10fe637f460884b700d2191c6568863196a0e742798a8b193207a401e80d3075a15fc6d6850f078e349436384571a4a2a5c3f989f115220f0c6e184b709aa) (ReplayFast.packedGroup 6 0x17d41848093121e18b448d885f053a099423440999136004c050889b0312062c00983230132004c191843d0756068c0d380b481430c8c04c809d80be007423e40998a7a2a4411f8254811b1bbc0d1819d0ee1021e282872f029d0206005808115322a24031ca8b064e126c0c680d30a261524031859681032a2c0058a91153212ac2a280a280eb1b3c03a40718646024403882c080f301bc24e81f3041601e2010c0f7004101ee54c8513079601ec035407589f601d203ecdc309a6125c162407989ee064403ac0671d7607b4165805280e738c4101406f9c3e1382033ceef095d018677784b480a73bbc25940519de212ba026cef10965012e0658a86808301f4212403b8c2a019a016c5a9151900ae1f780e0801b126c14740098a022a4a002c2c91531000e54b800d153200b40018339114200144b380090fe62a2c2fd840880132a540438180800b2a5c0068a990006259c002800b03862a2c32784e91492192c54886330356063424d800907ba10bc1f980910b5e0d441ac806f03ce179c0464005801a000c0168a97128a2a6452485bb1436287c2168a8b042a0e8c2b785d7053a1dd40d440038006001401682b1002f2a2c0d58039002a096438c4015874a062412c8218800b2a4400184c1005a003454c8a97151600142d5888b0d0e1b5c1df85950a460be43024005982212dc26a800d034213cc2648a8b03d232646928a910016000c70884c1057e3a847778e3d1d1a37f40028dad054e00541fc84d1195a0d541d68c250afe05c41e38db70d8e14b42dc82c51c3e0b3427184e7002e3b0c0c680f1005e04f471a8cfb0c2e0834015854a802f0afc74680170aee167a015c0bb081d005e5458355184a326465683ad0c9e07a469282bf1d1a061c2db831119c605c4119852b0946129c6db81450eaa158200ac00d152e002c2748c11096e13540d084f3099234940028dad054e000c54583a51bfa32642608a911dde38f47468015074a06ac260816f16160f8c2a78291043a02ac0b28187087e082410083d8802b134411a8015031a126c15a8009085e03c4082866b027a004c61283cd078e1b1c16282cd031a13040b78eef1532005c015842b09ca0efc2b1858905ee0be4176844d027205d429d40158982134430684b709aa13cc26482a703d23b0c6568355002a0eb4612813d0afe078c1bd83c71b6e1c8c29682c50c32005e1aa8c25195a07a470884c1057e134400a802f027a136c0f185c6802b13040c385b700f2081c17c8604800b0e946fe8003001a2a2c0d581e9182212dc0d084f319323494548800b1c2205bc15f8eef1c7a3a3454b8199053e00fc254801104e60b846718c2500ee0bf417f830119da11bc188814f027a1b1c0178091068207dc24281cf08ce0b3426d84e7195a1d546dc85b91c3e38d430b85fd0b3e3b0c004842f056d000e0068a99005a2a2c0028a970b56222c14186870326005424084b71522002c36b823f12e6005c7618259045e16541958cfb03d2370c15f8eef1c7a3a3469281a1006607e464c84f308de32b454a8daf0d8e0eb41d3867102e200ec6718db7184a0f54001848f1c0e0b3c2e84015952200b4002800d15322a5c44582830d0e1b5c2d5823f12e6005c0c98595045e0cac0258a8b09522a440168005001a2a6454b888b05061a1c36b85ab047e25cc0c986b50082096436c8153035203bc0ac815d02de013413985310029012e54a8033952e291c51e89450a3a06a413d877d077e0a742c74017952e064c19589b90bf218b41ad401580a6053a002c0151516001401c800b1bfa00b40068e3d03ca07a415f8ea11d1a012c0c6849b0b9e06a200ac00d153200b401985951516002c2548ce3182212dc05f8dfd000a12046e1819909a60b3400a8017027a00e40f283a503d20afc7778e3d1d1a34940d08c9908de32b41d686c702e20e840288259007501466128755092238142e88ec3031a173c23040339bfa00142408dc30332134c1668a8b001612a400b801503d22a4415f8ea1001a2a647778e8d152e06ec07d805100162a5c2748273031a10bc1ee81c70066112c14a83150101014667184b7017e32b465a86c108de34943638c991a4a3044671813d074a370c71e8ec3195a0eb40b883a10dd638142488755184a02f40984005896e13540028a95078636b46fe8a8b03d2370c00582bf1d4200347778e3d1d1a34940d08c9909e6132415384d3059a32b41d6857f078e1b1c22b81711b6e15547028e210ba2046c2718ec30c2e07cc0c680f10a9600bc3098e311c22386a025ca950786370c6d68d25096e13540d084f309920a9c26982cd19323bbc7618cad075a15fc1e386c708ae1bac702855502e236da002c00d152200b4545803d1516002c13984a919c60034548802d1932168c05f8c1103de11bc69286c719da2a5c0b78011184a06646fe81e9057e3a847778e3d1d1a3b0c02583f9062200bc6568487000a3844086404b9d86338c64c85a3017e07bc2378d250d8e33b46fe82bf1d4238f474684e906e232b4243802f000a13fa01ec00b04e6085454c8a97031a175c15481c70dfa21ac01e85951372148c1448582807b151c1ee842f04e612a41d284e90066012c1b7813906fe19f2019ca990376176c23d402d801a2a6454b8a89017a00b452489670672192c1d2803d078200cc2e089f11379))) (q (q (ReplayFast.packedGroup 6 0x6443898e1b1c0a17140038cfa802b1304268816f029e14140348187047e081c29e8049037900460d582b109820c741da852506a614bc3a383b10522022a006c00115222a6429283b51516000c26080190c4e00b43a383a503560c7403d4001800600643138a8b000212e40c6849b001a00e40f285cf1522118c157400d9932168c54b80010972000c00c800d1136002c545849b031a175c0f784f307860c9c6e182bf1d4207a46fe8e8d005e2a440b78d251c2207e465684db075a15fc1e386c7001200f46d684570af207cc27b8cfb0b2636dc2aa8e051c361c4c0c88ebb00c206fc02983730b223a54039849d0106004460886110026194a008c14f07e6146c02040098a260c742a4802b0b2d0006545801100722a5c00c80030c4e003444d8a9102de201417183a50a3a009c0c58189035200540008009076608743be826b0a7a28f42a9801d0712132c29389130c5a0a6c4f58646803b096401c8025003e0072000c00d00060064313851d151600440f28039152e226c0108a9102de201417183a50316062400a800904b20ecc10e800104d60d0c04984f9003a0e242658527122609ec31682d703aa25d402e86b5102a0fa2013c0190022096438c401f8be60f4a00ec65d0cc6007c13d868a80232a5c00c80030c4e003444d880505c62a2c28e801d0712132c48d8913002214f414d89cd13d62702008ca8b0016000c006801d0712132c1e18383071637f464c8c1103de168c01080471a4a1b1c0f48cad075a164c1d083f100fa0b340088c2519f63b0c1d282bf1d423a34013835d0c2208dc035820d04e638446dc860f010615e401940279516002c0018019001a2a5c44d801d0712132c5488049004d00ce70284a100f100766fe8c9903de168c54b800b00062a2c00c800d00422a440b780471a4a1b1c0f48cad075a164c1d083f100fa0b340088c2519f62014761893d074a0afc7508e8d0066146c28c853319c600741d78445061236e42c3862d044a04b470280850d3e13740f984f700ce06fc02982cb1d7606443898e111c3500ce6fe8c99182207bc2d18a970016000c5458019001a008444d8a91008e349436381e9195a0eb42c983a107e201f41668011184a33ec76182bf1d423a34019837d063e0c6c1c084cb1c2217841e1806f004e0d7430882370af208340f98db90c1e01d2019ca970032000c006889b15220e94545800b006609640248091031e1292019c04f07e6012c2548032804f2a5c013804b82de017c191818703ae081c222404983160fcc1918adb034e105c00a4033952a009e2c380a88043000c54b800d1136006440282e3127a0e943138a8b0016144c18e802103ca2a440b783530a3a009c1c4855d0996149c135891b122618b41d58343068a114c211809309f200241d981d500ba15f409b83fb00660a740db877902f1009e5488525151600e40bd8513004e062c00a825904d6012c1d5402784b21c62010c00d15220064001800b0a4a05bc18e8805074a2a2c1d9802700e2033200ec323027e1daa006c00300aa00740018a8b00320e945488a990c4e002c0bd831d0042161c1e581fd00922a4429285130bc20234006826b0096197a024c719036a0ff2010ca99063a002c545817b0006144c00c8627152205bc25583cb0c3e15140fe813900ca14540468020803b007400184b900aa012200ec00300aa007402484bf0b0e3094001880500323b0c64c85a303de13cc545800b1532370c54b893d057e3a846fe8e8d02f6104c23783c307ce02145488d2519c615a42af81f9195a10541d084dd1b721554702869f03e613dc02881bf009a0b2c75d81910e26384470d405595320c74060838b01860ae4548404f8122063c1564049874a2a64545817b1522149430f8323012204fc156401d953202f40058513003a161c1d28a8b001a10f200ec3a51516002c05e80a1010e027200cca8b00062a5c544801907f20f7c58583e307c22a642ff889b08562a4411f816f003a13040ed843f04fe14141a3818b018d00760018019152205bc5448a8b100a013c00c83f90006201454b8a9102de2a241238a8b002601242c384bf0b36122c18b81e1029e09c41ef8a991136135c03b80550a6a07741c3837d035e0072024ca8b151200641ef8a9900062a5c44d8939100a004c1fc83a5152205bc123842b047e10841f183e10bfe2c2c21f81950c5a017402a885d0a9e023c04d822b00920ab412d80a504420b040928a95029e036c4348173035a0c0c14281b306bd013e12381e5009e16b424581dc803b0d3c2f84019951202f45458099151200643718663036a0f0454481210db5006654480bd074a02640408003152e226c5448a8b001600745448a8b0016034c1928019013201a42928a90803b021c034823f0a7a028400e4087803210e200ec05b09822a5c034805f047e007432c808712e625d42fa8362814310f456d81a3034e120c1de8323011e105c377409980062a5c0408a891516002c04c80811512004204cc04f0242079405e83a50cba0ab404780991522091c1684099811a1bbc37a84e900021ab2008c003152e02f41d28a8b00160264570801100162a2c0018a971272226c1d28805017a004c19180990b0e12c425f80a1152e02642c3800d087900460088a948143146c28c851709d214f42e1897312ea08fc5238a3d055a) (ReplayFast.packedGroup 5 0x2a244028939121e0ea405e800b07f216ac11f85f7152205bc2b18323088a12fc04a400795222a5c00180011516001c0068a89017a032400781ab13e200a43fe860b001100365448887016220141f6805d017a1b9c0048a95007e12a43ee893906a62a240a680370de610041d3862f0a5e0b641bc8567083604ca004c06d0c81001e5458a8900062a5c00088870dae2a44123816f0a4a001c2608281076a1dec3a380b90dde077a003c003152e24e45488001110e1b5c54480bd0a4a05bc54580070dc616b42b8809707760f1402c4007800600040058a8b15222a5c44386d70646187c25f80a28003001c1ee8007000600041fc8510800f00045458003152e001c00480d50e9d00260038a9700022a2c0d580090c9e00340aa8022801b000c54580070c9e00040048a970e9e2a44289831d03560e941a9814b04d60d0c0498a970b92008a004ca911516002c003800100062a5c54480090936015c00a800d00221d3a006c007151600240c6800b01e22a4405c8a8900ae12f424d824700b600040018a970e86072c0a78169047608f4371873f05660c2c186826b0e9e144c10b8543083a03641a240099516002c0008003152e1d3c289800d063a0022006ca91000600040058a8b000e193c3fe800c802b2a24123805b0bdd0036544824700b60f0405e811513e2005454581890ece26f418b89670019005604f85e28023144c545801b0012181c10b400d95320c7454480bd0782144c02d8a8b0226067c0918125048605742f58299008611ac2328575081900261388088800f000454b87dd0006201449c89f110be2a2c00386270b3a003444d8a49048a259c2fd82e30e9e285c09a8a91143e286c00483650a3a0524552400d9516001c5488001152e0374001859d0c4e1f74402893913e2217c00284ab0c160e1c15084cb0a3a04d448d88130256150451f845b05dd001e0008a970fba000c058805d1516002c54480071136292412280bd0e9e0c44069824305f6091c548400795122a640038a8915322a4454583a5095602f40bd854500fd001e005806280032a5c00c80030c4e00041ef83dd07f22a2c006851d000d003654a84cb04e60aac03b4007900a2a6444d842b148e15ac16b4001800e2a2c00180010016126c00c8627152e003444d83a50b7a2a441c0838b005a013c00a400d9516001c00080d51531001e0058a8b0002006454b800d15220ac42608003002e004426882351c2232642d18c1103de13cc44d8ec3057e3a840f48dfd1d1a349423b8cad06aa0eb4612857f078e1b1c00a835d0c22078c23382cd09b6338c3aa8db90b7215e40f984f700ce06fc02982cb1d76)) (q (ReplayFast.packedGroup 3 0x17e431688050db226e42d3804480130f940048a96800b001c5488a970002002c0e1800480172a2c54480071522089c0b78247097200040018a97110e1b5c05e800b0a92029a005ca9904ee172c2d58a250b160efc4dc80410e6218b401d400986c207642498a94800f2a440b7800100062a5c44386d7000e1abc54a8a8b080200fc25483a70c4e148c12c80ef02b205742ae80eb03920e1c1be85b10e2e00c401a858b043d001e544800700262a2a003c001152e001c0018887151209dc54c8973050617d449c8805017a243c1d48009024217541fe40098006000454b800704ee2a644b98887050617d40ec8a951516) (q (ReplayFast.packedGroup 1 0x2a345438a9300022a5c0028193000624f43138007110e002c0018007000a0004313800880172a6413b834907f22a442fb85ab152a08fc24c82a9074e) (ReplayFast.packedGroup 0 0x151e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800000080000044540010000000000000a0086000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800000080000044540010000000000000a0086000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800000080000044540010000000000000a0086000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 85, 86, 91, 101, 103, 156, 170, 172, 174, 178, 182, 207, 235, 250] 0x4000800000080000044540010000000000000a0086000000410000000000000 hsat ?_ (by rfl)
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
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
    exact (j14.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
