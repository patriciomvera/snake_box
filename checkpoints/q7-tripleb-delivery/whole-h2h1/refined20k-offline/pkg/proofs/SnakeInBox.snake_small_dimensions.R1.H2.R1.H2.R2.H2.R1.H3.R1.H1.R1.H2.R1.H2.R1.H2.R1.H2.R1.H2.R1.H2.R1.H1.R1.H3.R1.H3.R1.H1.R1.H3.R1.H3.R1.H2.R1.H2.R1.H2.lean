import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ce1dc37867) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3ac738af)) (.fork (leaf 0xee1cc33837) (leaf 0x13be70280))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea39471865)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb5563234)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x12223c46889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xeddd4254)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61b43584b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1be36c4f89b)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f23d4798b5)) (.fork (leaf 0x18624c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe0dba372)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e23a472869)) (.fork (leaf 0x1e61cc31833) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x11f88e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4d893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfcdf225c)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xe21a433829) (leaf 0x10de14266))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xd219c32863)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdbdb035e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61d439853) (leaf 0x128649276))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11d80a)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x10615d) (leaf 0xf55e3258)) (leaf 0x1de37c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1b435865) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1de39c678c7)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xe6dc6250)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3ac668ad)) (.fork (leaf 0xea1cc32835) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xcd593242)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1025fd3f8)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722c454889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de39c6786f)) (.fork (leaf 0x1021e43b859) (leaf 0x13f677282))) (.fork (.fork (leaf 0x2943283505a09812c2100a) (leaf 0xd85a9248)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021c436851) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb956b236)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x13625c49883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1d61ec35863) (leaf 0x115623444))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1722dc5a8b3)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13623445883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xe3dc037e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13466127c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x120890)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x19222424809)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xff5f73ec)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 33, 45, 53, 5, 101] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21a432849) (leaf 0x110619430))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762bc5582b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021f43d83d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdedb624c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d239c728a9)) (.fork (leaf 0xf61cc31853) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10413f) (leaf 0x11e88c)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x6b056)) (.fork (leaf 0x1722644a889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xf95eb25a)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d639c718a3)) (.fork (leaf 0xe21bc3382f) (leaf 0x138840))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb155b2b4)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1478de))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe9dcc252)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfa1d42a835) (leaf 0x1408d0))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xd159b244)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1318b2)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x720dc1a833)) (.fork (leaf 0x1722a453889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de3ac678af)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd65a5348)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea39462865)) (.fork (leaf 0x1de1bc3382f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11b806)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1a228448889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12b826)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1d61b43582b) (leaf 0x114621440))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x17a2ec568ab)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19224444809) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xe2dbe37a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc758730c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x18620c21803)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfe5f525e)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d21a433829) (leaf 0x134838))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc558a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x143856))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xdcdb2362)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e61dc39863) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc05792f0)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xf75e725a)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15e2444788b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe7dc838e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21d432835) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xcf597242)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xda19422825) (leaf 0x1035ff3fc)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 23 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1f23646b859)) (.fork (leaf 0xd219c32849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1161ef)) (.fork (leaf 0x1021e42c839) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde14427847) (leaf 0x12581a)) (leaf 0x10e1bd)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ee39c63867)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x126645274))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbc5712e0)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023fc778df)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12c8a8)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc5b8b3)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14c691520))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1288a0)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1d439865) (leaf 0x13f84e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xcb58f240)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c629c51883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x130830)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1d21a432829) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x12622c41803) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdfdb836e)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1e61ec39853) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc3d802fe)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x610a212422843084)) (.fork (leaf 0x1b627c4e89b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfb5ef3dc)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1de1bc35867) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb355f2bc)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x10d18f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12a824)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23bc738af)) (.fork (leaf 0xf21dc39867) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd2d9e33a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xea1941a825)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x106605262)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 9 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ce1dc33827) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd5da4246)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xde19c2782f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb6565234)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x112a23)) (.fork (leaf 0x1a224447889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xee5d53a8)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d61ec3686b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de39c578a7)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13224444809) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe25bd24e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f23a472869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13e84c))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc6d8623e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x12620c09803)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12f82e)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21a433829) (leaf 0x10e615266))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xee1cc33863)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3d479873)) (.fork (leaf 0xfe1ec3583b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xdc5b1360)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61dc39833) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbf57723a)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12d82a)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1378be))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239c728e3)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x10e18d) (leaf 0x1468dc))) (.fork (.fork (leaf 0xea15429815) (leaf 0xe75c738c)) (leaf 0x1111c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23b4728cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xce595242)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x150870))) (.fork (.fork (leaf 0xd219422825) (leaf 0x102dfe3fa)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 15 6 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c23646b859)) (.fork (leaf 0xe21a433865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xea1942a845)) (.fork (leaf 0x1d22e454889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1021e434859) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd95ab248)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021c434851) (leaf 0x125643484))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xba56d236)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2644a893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xf25dd256)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023846f8dd)) (.fork (leaf 0xf61ac2582b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3cc5a8b3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15623c45883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x101153) (leaf 0xe45c1380)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21d439855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xca15424845) (leaf 0xca58d240)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x14227c4e821) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xffdf83ee)) (leaf 0x3a03c0700d119c32048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 22 6 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d21e434865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de33c5788f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x145683504))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdf5b736c)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1e61ec39863) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xc357f23c)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x79072)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xfadee25c)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e639c718c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb255d2b8)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xeadce252)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ea1d432855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x104147) (leaf 0xd1d9c336)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xda19416825)) (.fork (leaf 0x16e2bc548a7) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x105e04262)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 13 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 9 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722a452889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3bc738af)) (.fork (leaf 0x10a177) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x124898)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ca31452865)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb8569236)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x10ea1b)) (.fork (leaf 0x12e25449883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf05d9256)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1d61ec3786b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x17e2ec578ab)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1922a444809) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe35bf37c)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc8589310)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1322240c809)) (.fork (leaf 0x13a26c4681d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfedf63ea)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21a432829) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023f44087d)) (.fork (leaf 0x1762bc5588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3cc59873)) (.fork (leaf 0x10317b) (leaf 0x144681286))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdd5b3364)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61dc39853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc157b2f4)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x6704e)) (.fork (leaf 0x1722644b889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x10815f) (leaf 0xf85e925a)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e63ac738e3)) (.fork (leaf 0xe21bc3584f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ee3cc738e3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1298a2)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da394668ad)) (.fork (leaf 0xfa1d432855) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x122894)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x103e003fe)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 12 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be3746d89b)) (.fork (leaf 0x1d21a433865) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023c4778e9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdb5af24a)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf61d439853) (leaf 0x13b846))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbd5732e4)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023fc70881)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf45e1258)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce394718c3)) (.fork (leaf 0xe21b435865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3946a8c5)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19a2b44688b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xba15429845) (leaf 0xe65c5250)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfa1d439835) (leaf 0x13666527e))) (.fork (.fork (leaf 0x103145) (leaf 0x121812)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7a0d40e815)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x101dfc260)) (leaf 0x1ea3746a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d61bc3686b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2b45288d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f23d4798e5)) (.fork (leaf 0x18622c41803) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe05b9370)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d239c64869)) (.fork (leaf 0xe618c29833) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62744d88b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfbdf03de)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e63ac71863)) (.fork (leaf 0xde1ac2782f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb4561234)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x11218f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xecdd2254)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xfe1dc39867) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb212423809) (leaf 0x123896)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x107607262)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 24 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xee19c23827) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e2bc53827) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd55a3246)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb5d64234)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16224447889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee5d5254)) (leaf 0x1da374668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61b43582b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x17e2dc578a7)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x18628c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12789e)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1e61cc29833) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc658523e)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x11620c05803)) (.fork (leaf 0x1b627c4d88b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfcdf23e2)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21a433849) (leaf 0x10de14426))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xea1cc32863)) (.fork (leaf 0x1762b45588b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3d4798e3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf61dc39853) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x11d88a)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x85)) (.fork (leaf 0x16e27c4b893) (leaf 0x14b866))) (.fork (.fork (leaf 0x10815d) (leaf 0xf5de4258)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d6394718c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x13783e))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14685c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe75c7250)) (leaf 0x38c3986b0ce19031c43046)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ea1d439865) (leaf 0x13766727e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xcdd94242)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xea1541a815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x102dfe260)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 15 6 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x133836))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x20230440841)) (.fork (leaf 0x1d22c454889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021e43b839) (leaf 0x142854))) (.fork (.fork (leaf 0x10714b) (leaf 0xd8daa248)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1de39c71867)) (.fork (leaf 0x1021c436831) (leaf 0x125643274))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb9d6c236)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf1ddc256)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x116a2b)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x17a2ec5a8b3)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13623c45883) (leaf 0x14585a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xe45c124e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xf21d439865) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc9d8c240)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xffdf825e)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21a432829) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3345688d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145683286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdf5b724c)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d239c72869)) (.fork (leaf 0xf61cc31833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc2d7e23c)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x73066)) (.fork (leaf 0x1b22644a889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1bc35867) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xb1d5c2b6)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xea5cd252)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23bc758cf)) (.fork (leaf 0xea1942a835) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x101147) (leaf 0xd1d9c244)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7a0d416825)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x105603262)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d22a453889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x106a0b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd216424809) (leaf 0x124818)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea39452865)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb7d68236)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a22c448889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12b8a6)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be36c6789f)) (.fork (leaf 0xf61bc3582b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3ac568ab)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19226444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0x104151) (leaf 0xe35bf24e)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d638c5586b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc7d8830e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12222408809)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfedf625e)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21a432849) (leaf 0x1348b8))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023e440879)) (.fork (leaf 0x1d62bc558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3cc71873)) (.fork (leaf 0x102a03) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdd5b324a)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e23a4738e5)) (.fork (leaf 0xee1cc29833) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc0d7a2f2)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x5b036)) (.fork (leaf 0x13225c4a889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xf7de825a)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21bc35867) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de3ac738e3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x129822)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xf21d42a835) (leaf 0x13866927e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x122814)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x103e00260)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235c4c859)) (.fork (leaf 0xd219c32829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b45588b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c4778ed)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x12589a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee39c53867)) (.fork (leaf 0x1e61dc3a873) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbcd722e2)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa25449815) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf3de0258)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ba354668c5)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19a2444688b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb215429815) (leaf 0xe5dc4250)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1d439855) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x102145) (leaf 0xcbd9031e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xde13c1780f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f86e))) (.fork (.fork (leaf 0xda19431845) (leaf 0x1308b0)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61bc3686b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14622c41803) (leaf 0x146685286))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe05b924c)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23a473869)) (.fork (leaf 0x1e61ec39833) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc4581300)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62744d893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfbdf025c)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11a804)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x11018f) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12a8a4)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e23bc678af)) (.fork (leaf 0xf21dc39837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xa212423809) (leaf 0x123816)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2bc538a3) (leaf 0x152874))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x106e06262)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd5da4346)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3b472865)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb6d66234)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1a224446889) (leaf 0x149862))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xeedd63aa)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d61b43584b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee39c5b8a7)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15224444809) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe2dbe24e)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc758723e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x14620c11803)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12f8ae)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d21a433849) (leaf 0x10e615428))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xf61cc35863)) (.fork (leaf 0x1762b45582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc71873)) (.fork (leaf 0xf61cc3583b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xdcdb224a)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61ec3b873) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbfd782ee)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x87)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12d8aa)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d639471863)) (.fork (leaf 0xe21b43282d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da3ac728e3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x10f18d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe7dc8250)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e23b4668ad)) (.fork (leaf 0xf21d432855) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xced96242)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1035ff260)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xde19c27847)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1101ef)) (.fork (leaf 0x1021e434839) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd9dac248)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1de39c63867)) (.fork (leaf 0x1021c434831) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbbd702de)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1aa2644a893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x102159) (leaf 0x12c828)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023846f8d1)) (.fork (leaf 0x1d61ec3584b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x17e2ec5b8b3)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15626c45883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x10c153) (leaf 0x128820)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf21d439835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xcad8e240)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15629c51883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1005f93f0)) (leaf 0x1101d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 11 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 7 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d21a432849) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2022043f871) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdfdb824c)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23a473869)) (.fork (leaf 0xf61cc29833) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc357f2fc)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2102202402803004)) (.fork (leaf 0x17627c4e89b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xfb5ef25c)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e639c718a3)) (.fork (leaf 0xde1ac3382f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb2d5e2ba)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xeb5cf252)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ea1d432835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x107147) (leaf 0xd259d338)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x105e04406)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 9 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d22a452889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de39c678af)) (.fork (leaf 0x1021e43b869) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd7da8248)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x108a0f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xb8d6a236)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x110a1f)) (.fork (leaf 0x13625449883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf0dda256)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be35c6789f)) (.fork (leaf 0xf61ac3184b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3ac578ab)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x11e23445883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe3dc024e)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x133e604be))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x120810)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x15222414809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xff5f725e)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d21c434865) (leaf 0x110619268))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e638c59873)) (.fork (leaf 0x104a07) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12689c)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61dc39833) (leaf 0x12be50278))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x6a054)) (.fork (leaf 0x1b22644b889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf8dea25a)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d639c718c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb0d5a2b2)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14785e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xe95cb252)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfa1d432835) (leaf 0x140850))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xd0d9a244)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1422741081d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x151872))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x131832)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe21a433849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x20238440861)) (.fork (leaf 0x1762b4558a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023c4778d1)) (.fork (leaf 0xfa1ec3583b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xdbdb024a)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbdd742e6)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc60881)) (.fork (leaf 0x16e2644b893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xf4de2258)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce394718a3)) (.fork (leaf 0xe21b43582d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1be35c678c7)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3545a875)) (.fork (leaf 0x19a2b44888d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xe65c5388)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xea1cc32855) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x105145) (leaf 0x121892)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xba1540e815)) (.fork (leaf 0x16a2a4528a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1025fd260)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d61b435863) (leaf 0x13583a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ba36c4e89b)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14624c41803) (leaf 0x144858))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe0dba24c)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61cc31853) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11f80e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfc5f13e0)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1da39471865)) (.fork (leaf 0x1de1bc3584f) (leaf 0x139842))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb4d62234)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x11518f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xed5d3254)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de3ac738cf)) (.fork (leaf 0xfe1dc39837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd45a1246)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1328b4)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c4079836c8aaf25cc4d845558f5e26b217cc9af0fca0be43f44553869e0d341ab45519c5a38f224bc4971915153e24b8c888a9b125c643454b892e32122a4c49719050ed61da8ba28a8f0ed45d04545876a2e7a2a1c3b5173915061da8b9a87b70f6c5ca453f87b62e4a29ec3db172114ee1ed8b8e8a730f6c5c643dd87ba2dda29bc3dd16e914c61ee8b728a4b0f745b8451987ba2dba28bc00b16cd14562418b148a27120c589451189062c42287c483161d142e1fd8af288a31144571450788a22b8222fc45f15a9124622f8ad287cf2b1424883e7156d14162488ab28a07269c3b144eb934e15da274c9a70ae9139e4d1856285df2694177413f934a04fa048c9a5012113564d9896f097b1d7444e44b1993a327c24cc7611361125e63f80011901125636286c70d921b2c1b887cb0f9e2702235c1ad135104f64d281390279113e48088ff1352012c4d6444d80f601ca1f5c87910f60daa1eecb6b072a2db21edcb89171604e630189a90272181c4d943b796f227dc5bd43b5972e0e845cc40e196b22d5c4f78b2e81af035c5a1400b80162d4c5a183b5001611cc2418b5301c22c1458a8b270016120c1fd8b5301c22d5459d8b3d165e2c8c589849516050ed658c89ec81c32d0c57d89e715f9002e24b80e109062c5c2398b0908d62be42288ae907b60edc1ee83eb089a0ed40058e3b1c7229e2005c00b150d0ed61da8a94889b113454f43eb87d62ab21eec3dd15790ede1db8acc87b7113c56d40e1890611cc1fd845108be2cac5968b19162a2c145838afb15ea2b8c56a80e107ce0f6c55a8ab715622a941258aa281c32b140708abe892f120c23983fb167e2d045978493164e2c54583849595e62bac4f08aec89272cbc58c89ea892312445508387154512461ed8aa489072c2c1cb8b0c88e70fec2358af687f711cc24183fb07ce0f6c5638ac915822ad455b8ab1154a08f4551448388be2b5a239c45115c911ae235845f089e2b62235c45115cd117e567800315a1114656e838f15bd113e1db83fb15950ede1ee83b715750f761f583dd15550fae22683eb15391136226844f1c7238dc53b444f80162a12226c3b515250fee1db83e715710ede1ee83b715510f761f583dd15350fae1f583fb1c6e38d453a43fb80162a0a1f5c3b515210f9e1db83db154d0ede1ee83b715310f761ee83e71c6a38cc53943e780162a021eec3b5151d0f6e1db8a9707b60f747188e2f14dd0f760058a7c87b70ed454543b7876e0f6c7198e3114e10f6e0058a7e876f2a341dac9a51511002e4d08a7a80130024517800a87670024516800a87630024515800a875b0024514800a8757002450f800a800f0024509800a800b00144e88006874300144e78006872f00144e68006800700144e58006800300044e48002872b00044e38002871f00044e28002870f00044e1800286e3269c4d189bc86db26944d089ba86d7268c4d389b886af26844d289b686a3002c4cf80088643266400543199326002a18ac99100150c2e4c4800a861324840054307923e002a182c91d00150c0e42b800a86031ddc00342ff8eea001a17ec773000d0bee3b8800685f31dbc00342f78eda001a179c76b000d0bc63b4800685db1d9c00342e38e6a000a16fc73300050b2e397800a85931cb400542c78c2a001a162c613000d0b0e30880068583183c00342bf8c1a001a15ec60b000d0aee30480068573175c00142b78b6a001a15ac5b3000d0ace2d88006853f16bc003429b8b5a001a148c5ab000d0a3e2c88002850f163c00142758b16001a138c589000d09be2c3800684d7161400342698b06001a133c581000d09962ab800284bf1554001424f8aa6000a125c551000508f62a780028477001c2a680048473001c2a58004846f001c2a48004846b001c2a380048467001c2a280048463000c2a18000845b000c2a080008457000c29f8000843f000c29e8000843b000c29d8000842b000c29c80008423002429b800a841b14c4004420b8a320022104c5170011077e28a800883b7144c00441d18a2200220e6c50f0011072624b8008835712540044197892600220c6c491001106161da800882fb0ecc0044155876200220a9c30b000905461848004829f0c1c002414d860a00120a5c303000905261808004828f0bfc002414585fa00120a1c2fb000904ee17c8004826f0b2c0004123858e0002087c2c50001042e161800082130b040004107857a0022082c2b70011040e0aa80048203054c00240d982a20012061c14f000903060a680048173052c00240ad82920012055c147000902a60a28004814f050c00240a582160002051c109000102860838000813f0414000409d815a001204dc0ab000902660548004811f029c0024071814a0012037c0a3000901b6050800480d7027c0024069813a0012033c09b00090196037800080c301ac000405f80d2000202ec0670001016e030800480b3017c002405780ba001202ac05b0009014e02c800480a3014c002404980a20012017c02f000100b60168000805700ac000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x26b2401c80313611ff63fe89b0916f24dc4da48b58012266a458c931136922be49c89b4915b24d44da4585926626d2263c4c7136914d62c289b08a63002429a4511883e108c4df445f8a62117c5b08b5901f22d5a22fc8af0a2222b422f8b35163a143c2d8881d0a0e12444128505155e275455848af8a222cbc599845f115b2c6405b41d783ae0a7413b48ab9a7e1cd46a048a3861a0c3c1ab48a1936a25c434587ce913326a40b7812f08d507160e281ae912b26a409481bb036d19a65ec866917b50f161e28356912724044664825904a2b0a271c4e31c01219e2718dfe8a2314445a6481d903a2bba2d8c5b115fd1f964d78749107e1f9242bcddb1bba212c24389b290ab08044fc82049097376c4818ddc909330a43668c2a907334fc4098d408da730a43698c2a906b19bc0e98371000a0db2416cc65055a318a415cc37185230ac508482799de1efc678447f819227a4063447988fe26b448884791365202e09a840e8143028404f846a8e53237446741b5836a26a230dc2ad0e3e26a4242804b08d51596098871f1351145e4a389411381144e407880b1381142e23e815f08b5124e2ae8788890726342b242ad855a1ca44d441f983f207dc1ab44738c3626d2205c9a90c02198a1fdc1210ecd0f761c68813135d0cc619889ac87b718dc31c836a876f102c4d943b58c6618ac1b540d78bf21b1c35d40d591b6219c3e640bf99de0d1c678400b876e209c1da83db08a22e1c1ee85130a16002c1fd847309062d9c5ab8b691632124c06a8b1916ae02fc57540d595e62c1c06b8b1916ae035457d40d7962a2c0c5898b291676035c5a7450b8a162c8c28b80e1166d144e28b80e10a262cec5a8800b16d1209e31d8bb0876f2f0c5e08827076e2eca413c451170614fc2a385378c762eba228c537104e14445a884510a262cf2413cb650a222d2c5a18b6316b227c45ab451188a22ce459b849308bf0f9c58f445187ce142c59243e78a22209c415845108be20941f3482b903a2bc2413c5b11601209655f804d1581208e638800718e52086655800519591d1e6b887471add18366e888e31ba5138e3068dfd09c637ea306c60d1369207e70e83b31c3d145671280091c4d144e2858b290a2a16c42398b048a17144c40f881d0a15207e2d88b02903b2bac0438aec8c772e9431d8ba6896326c440e8c9f193a12c417589b2903b26b464e875f193d205e1dc859a900b180438f86be900304ac0dd81b48fff26a40df803f0b0516c657d85a715f906c66748cfd19fe33bc6788ce3143633620d6c6010e3e16c2054c9a9035a02a40d8442f9b6a10bc6db47ed93660eec20e840a8fa71fac4d747cf926226d23e6c8cf149e2352265c4cb13691f2e4da896f10da24c23e4c86310ca0daa3dbc75d100d1ed64f182028f6304640dd81a2809f090408c8204809b013c02689a88f5f118c1e183ee8f330ef41f887938832106c1b6478587b20f5c1ab4783935a0cc44ec83348f031f243e983708ef326bc3a4883112921dca3bbc9af0fd229743f54775936602ac081840c8c97070c32589a88ee71f944d7477189be0f0426843019362201c18087fc8edf090c1b6476d810a03223b5cdb5116636da3b4c8db119d1d9e0ff89dd04051d8e08d85ce8cc7198c4d447618836046c1fa4571882227f4205404f809e15c44d6460d9bf637f4306894f135d1d1e42489b08e6b206c40b83708e6721e4467472f8eb226ca396c9fb03651b6636c89c08e4b20044d8472190e221bc1b5432f865e26b2389cbdf17e9091e614824718551c3e39f87ea8e031d141b846ff900e28e440046fb8fda26ba37cc75d121e170a310c3bb0c411bde4038a3b100910d621a89be8deb26a40db89fd0b051ba64508a6111491ad615080ee8bcb17942ed46b39bca0eb46f34301853e0c02358c3c1099d1ab615280ee8d530dc43a287ec8d3f279407446958c3a234a348cd111a491a3e4be89b0875735ec1d58d7c8ca7381c3294685854203a233dca1d099919961e084c68cb726b423e832e8c13182470846538c12383a1bfc37f135d19361d889c08c9325ac4b089c08c43137c267461b899e282c2624617914626ca30ac67f0bb517be4be85ee8283123c0a0437f86fa28541bf461392122342308c9a908fa160a307cdb5083a36da306cdfb09ea37f2305c7b3146a1ec2304ce0b07623832303c4751365181634a869306d5180e4b885ef8c021ada15bc2b706e10886348868f06d5024e09c82210b45006600c80928bd7187446b41b7836e26a22efc6c114b21ae22ecc7b90f762702177c2ef093312644d945d792c625b44e045d38eaa1eaa2e7c3f3142a0fd2180c30106e1170e3d589ac8b83189437e42f985f226ba2dac9b30aee13522d9c843105116c634589710d6d16be470861d0b5b242446845ab935a0ccc50b832e86670ccc4d645a98d1626d22d3c5a91361168e34585928b3f13244da4091936216a4048459b87de0fdc061841906d916564d4813508ee11aa2c9c9730d6d16461ca86850bc6176a2c7c135080d16364da86850b1725344994589872a178c31085da8b0f26c43ac87fc8b0b201453188028b0706c44d44581810a09ec066457790ea21dc1b545758f7a1edc1b84569908221144e04561901a15822b1c833105a270217cc2f90fd2158640883708ab717f443b85da8ab3) (ReplayFast.packedGroup 6 0xdaa4fbc74111f527c63608a470d7913d627a84df115927be0298057019d1cb64d4872d0b051db627a8584878b189446e88d687870f0c1e242a7850a1db214ac295054e26fa310c621136927b64da84e503d6132a4f5c1f503e60d5a4f3c9b509c207a426349e585a60b324f1c12f11a527861e983d106ad27560cd8a01033926560dd81bf06d9263e04283788ae315c44d947298c4a1ca24c6c175006120fe1ce883f135d26265188039107620c40648985810a26ba4b5c86910d60daa367c5d90d9e15d24b0c8690eaa23ea4afc9af10621dca4a9c6190e0e1bf24a7c25b03f524e606889df019524de04080cc926b36546d549339b2a369a2a6cd8b1ace1532498cd431aa9245e68c8d3491df3464697485399ea3422428ccc919bd208e6648ce49043208c4104835985e310a416cc2f1891207e3598c188faf300c60c47b39806307a18bc31717e9146628c8bd08ecb2edc5e847578a322f2a2a4cbb7179514f629e896b1a8914f629e89611a6114f629e895f1a3514f628789531a15143e258894f19ed12c6258882d19c112c6258850f0a7a152464a44b18962332a287c7370a1e24e462d47378e3224dc62247198e2a24d461847158d6624cc60d46b38d6624c460246b3862e21445fb463b800226b43ab87b30efa1cda18bc5410c762f82031c01d003e000c2ac804101da0c5c03145418a3215045e6444d871e004c2a9844c8a3314e428c8bb88c2b19ac0e588348c1b18a442f83950bfa179c30a40938b4e0ab404943b38e2a0ecc41e88ef12b626522bfc8530afd15ee4c287648a5f263c48b452b931e15ea247c98f0fad0ebe4c68718812f0ebc04b4313891e0c4a1a5c52f06950bd629782f4856314bc15842db8a560b6a1f3c3e7131114161f38b470a0a207c5af453987ce14e43598b4889c71834271497592ea138a4bfc60d12fd27464ba897e939f36cc6e149cd9b62370a4e5cdb31b8127266d88dc0938f36446d049c59b22367a4e1cd5f0b6126f669e8d50937734ec6a849b99a7a353a4dbcd3b1a9d26ae6888d26934b33ac68049a399da34024cfcced1a0526762a58cd4892f313c24b499b98a2125a4cccc271875265e6128c3a9327309c61e499197fa303a005c00b17d9262e0058bea93132d1c29c43e793120f9c5904989963a2cd228ace150a29151e70985148a7f385470c45379c263862228c45117a9141e2288bd2801711440058bd688bf141c5dd4451931214dc2a3853f08be11445c249898a0e2efa4c3c5071779145670b85148c13382430444e39bf2138a4bfcdf709c5219e6fa886692f337cc433460d9b9e18324bacdcd0c1920966e58824903b372441247479b8e20722d8cd6d0b61153e6b5854e875735a41d587471ae90eae1d58d8092d734b44b0cd1712bf341c4a9ccf3129f3374416c4b1198d152e64d854a8a8b32642a24543992e150a410cc930a7912c62a4882d104232442588ca090432084657482d997232ea24bcc61092d14ee62f853a8a4b3174292482398b2143a2a4c9390a92208c62b882d18cd208e4118c749273310449bcc2d126b305c499cc0112632fcc428cbdd0c772f242a0c519176914e65ae85048a33207c31d85410a722df45ad85188c7718ec5d4481f968a1ace58e8b3089232ac42484551955e124228ac5510a2a207c71145158a2a38aa2a8c5510d66207c71046b38a2a38a2306c6b31bc618346ec46b38d6637b2412c8251bc218346eb48258d6637aa40ec81d1bbe18346ea481d8d6637a22d8c5b10e8e35e22d8c3ab1b09153e2a787471aed153e1d58d828a9b15343a38d728a9b0eac6bf454b8a9615342588ca88a9b208465b454b9972330a2a2c5450a9612c4653454b904232d22a2ccb91981150e2a18545096232922a2c8211965150e65c8cbe8a7b14f42a184b11945150e4108cb08a7b32e465e4497892e14f44168c6e8a7b208c63e453b8a9e14ec4168c6c8a77208c63d45258a9a14944168c6a8a4b208c63c450f8a96143c4168c688a1f208c63b45078a0e151422f8b810a79141e31d8bac8a0b14142a1853b0a4a2dfa282c63b1755124628785b1103a141c248850510490ea61d489ad10a226c2496c4e109ee24d2086c39502de04bc086492184f2047c101491f80021d5c39b4073871e01e4039491d91c223421dfc395077e0454086491b871e02c404680728f6b090408c87b5009d1ac64da84df0d6117961ca85e48ec7106c3b140098012266a37cc6f913590abe15682ae922326d44a588691265156e1ca855a921729044144903829205441f941578742106c09581bb0236055a267c19f13e60682264c9b5099e283c264469f8d3e03b2305c60b135902be1cb80ae899b13344da44c5898a26d2398c4cf1369101e20389b2800f001c39846678cce26a21bcc379135d23ee0008736913f227c4d948a7914e26ca44ec89d1365229645289b28f571eac4d64533876614ca3f5c7eb135d201e40389b08fcf1f9c4d7413f827204fa166c00105991fa63f489ae91f31ecc4d647ad8f5a26b2469c39502190dde1bb89ae86f70dec4d7437d86fa26ba1c0c381135d232e1c7807280630e1c01841b3836626a2204c4091365104620889b2881f103c4d9440d881a26ca461c3a102ad06be0d789a89177000c03145db872a176a196c32d135922e61d98994866b0cd44d6432b8656))) (q (q (ReplayFast.packedGroup 6 0x2f6c0e581d306d92cc60ce80b9033d2cb60fe80c104012cae09c8601076d27b607a80f7137d19964da84df0cc91d7e04c806f03f50f664da89ed07b21d7c3c249ed936a1394266873103d2154a3afc55313d90e761ce882885d71d7c17589ac965303e429c4ac389c22b0a593c4e506f12a5641d83a910512a3e4d4812b037606ca538c96b13ed117e42b8bc713522ecc0e1845f179e2f8a425c84b152929be4258a6e92eb212c4ba49c3951e270a2a6ca71151e15323a3c84b0e8d0eae54783aa930f215c4c34821951a20822a1ca8d0a851c6642b84910e3231222a2ca8d0a892676546899c8a0f215c2834b2590ae117a28cc49110ae1462228c85708a112c642b8a8d092212c240fc8570922207a38ac85709221c52287c49110ae2a342878d088eaf124442b87568e6f215c24887369647124442b871918850c5e42b8491062d150642b84910a8114e642b84910a71038642b849101c11ace42b84910d66307a4c8c00b1321274642589d089c7212c271497f909625fa412c84b10492076425881c938f29c44e349c594e227122a7ca8f0a9d16c65478d610b612c865388d8c963f29c46c742d78e960b5c4d74b1d81e600dc06846e18266234a0bdc36d0f260b541f84171833a014c0d1416d82da05c41ab417982f205ec1ab46df8dc21b7c1b84b1b84fa05a40ce4a5b819e274c06647e78fce296c3f44b1788ee04c42354a03835e280c0db4b159852096c61545c18d161702589c90113652c464d7808509e60dda587c9b50d1625cc4584b0d8b421c92462c9710c021afa2eacb590baa2d5a460cdb51b6e2304462856896170a140644b09810a021c3b949dd819627740674b07826a06d255ec4f315792c1666d8cff1607338c6628ccc960333ec662885095ff18244bc865315fd2b4627081e50ecd294635c8a510d6d2a4e1ed88cc885322cc21489b29317236c46a400b90ae262c00581c31789002e283800a94e3361c1ea8d8890af2de40908b7a9097215c4d6884b136637745388ad0951b2a3454989ae95ff386c28a4a2f945e26ba57ec06900ce033257dc16915f311d422d4af78aea1e042d540bb817609f401a80c895eb19a45d94af388ea101a578c03508c62bbe08f819c807b00f401980308913122423b88d095db0e641cd89be95d70a9c54d4ae9891211dc46a474f8e721d3c47d40f996b203e45ab4ae7883610643c98559006624e2179c2f311492b96143824b06d529de4d48a890c0229dc1da4ae386d61c842ff8588953b20c454e4ae1808e2b5a56fc86112752b764b989830e612b6e17e82f1100d2b6648487aa95af00d40184ad5936a25cc4564ad388ee116a559c8db15652b4648489a88bd723842f54acf8eba22a2566c2d315950bde3c582f70f112b2e17382cc95930bf4178872485e70bcc44e4ac782020db2519ca330f212b1619e836c958714042684ac188ba26fa004c96d00111d463fe8751100e0a7c1b84abf9b7a36fc3078da31b511cee39d88fa957b02145554abb9b5236e255cc1390d7d154661486d7185513b627685328a0b29942b843e79a3a34cc6a340e187ce038428244918aa200e42484ab7999a338a339cbd90ce62f6a0e1cbd903862f6a36ac36d132a00dc36a4a7594ea26b2522c9ad0f7a2912162c9a90bee229416286668dff1bfc4d84a1793660edc50b840e956b365c6d449a18db60dc216cc9af0e96268416c4ab391c62a9a544ca8913512a1e4d4840b0c022a1a558cbd90cde2f6a557cbff180d0b0e4d485f50cce0b0c3604aad935217d435f82c30ccd2aae08f81fc955330a436d8c2a954f047c1fa42bb8d7a0aec35b4009920a0022552c8e1119d0ad637d82b50ee52a8e39f88fa954312244d44a9f85260a8c5324a9d8e9609ba0f7c1ed03de0d5a54dc1e103c60d5a3d6c08b015d15564d687ad14be155254ccbd90cd62f6a54bc03f035d2a564d98da50c1e27246d68dbd14dd2a4e64682d7191d2a461698356951f358c41f8d64951b32343a58c8e94cb105c5324a8b900e0a7c3fe45dd8bba176a544c6011202102c543c2690ccd29fe3628a7e946728cc3c74a858d8e17e22ccc59906d52a0e2ed836a95030a840724a7f8d96270253ecd371a9501d603a88ca94f7352c6ad42e985d20b323a8c9ad13621d4440382fd11f129e64d6857506e21d4447c4a45948a26b253bc5a50d6d29d63ae88ff11f129ce1ee836c94e3376c2448ddc94df274440e860912f214dc329854694cb10544df4a638eaa1d0443188fa94c31b241b8447188e226ca52ec8e10c3a24044684a53980e3072522ca4514be294a527c55f149d294e4d6856b12121552527c8e1149b1e2c52d878c948b26b42b589090f5915be2b786f88b3b16743f74471882a11c42074a418d92168435e4a398bea1b1c35f42c7858e0af435f4a3591b628c63a4826f8f1209bc3c846a9935e0be42b0859d0d5128be2b083710e8a1faa516c4e5098d28ae231850a88db11b422d47e5935e25743f245f98bf21afa514c3070612234250fc8f310fb236446a476d89be1db236ac19f13ea0692367c5750daa1b3a316c62d0c520daa439c16506ad1ba637489b28c47188c30f836a854f00d415343d590fa26d41ea8873136528760898a158262234a509c62f12122332507c9af0b3225744fe45e58c3e17924fec9af0e92257a4fdc85d10be) (ReplayFast.packedGroup 6 0x3cc47480ce94e308b453841e7936a079c23642c5858a26ca25ec4bd1365263e4d784f3131d2b860598ae0962f05bc58b43bd877a2b3250ec1591439202e4d9850110151136006844c95c70c345d64a0384622b8a45ec045171d213621c88bc8fcf1f9c4d7461f940626a2004c84d0011178e33f85e30c3e176a3b2c9870ec903ae04580ea977725bc4574b7d85422df25dcc74911b61e225dbc97311592ed6341858497631e141664baf879626ca37bc6f713612eb61e68aca9757356c2a7458d936a21ec2c64ba986d60ed42fd867917392e9e1f588b0974b27845654ba1974226d24f2c9e506ad2e8e4308949115d2e864a6867d15a92e7e2fd8b9d8bce176a4adc2f306e122e64ad88b88ea71d4c5448370899325f426489b297370fac5ccc94d172f19f45bb4b95878e0f241ab44c9930625cc26483bb13692b8e115821d0cf22b8a5c9c0390f11275e07589d701d92e463e487cc938b270c4e2449d823e12725c7c0b302ba2b5a5c6c76b13652e2e2a083170e26070c5e24b5796ae26c441c89ae971303ac4ec80ee970f019c0358200970b216447f83c49643351c1d5cb211aae0eaa342c04b0d09023e047809d040101be037809904012d66344868706d52d5e69f83931a8103f65ac80fd16ad2e0e4ab88b894f734dc53d854e97031f243a188fa96ff209c4d64a1b99de286c67843458f7e0d144d649319262153230cc6190e3e1bf224ec07f096e127414281fc96fb012c0734b7b8b92171c3904b758c6e21c44664a3d947a1bf25b9c5a10db6290e35e8a430d7504b64d9841b025a285a25ec8ff0979059e0b1816706ad2dae0a7836c96d31e4c59ec1fd00e2080a594cc13109230746194b0589e602141034adb965e2ca20d8c1b11609200640089a8947f28fc2d94ac1806e06fc0d349df905228fa3d6c3eb11f51dbe2ac87ac8dbb09043b7461b880e051c20745658aca186a369cc2918561b4c36e89c0930b0dac2e3482b81ea03dc28885588dbf11845604551987220ac6098c1c886b15445548370885f36d46db842f0869126661486df18550bae1758498856f0aec35e82b70e4924be2bb8b3c925724e4474c0b101660d5a45ec41d086e26cc1b688bd16d522ce6a58dbd1ab636b42a7875b963e366a3a5c70b11d222e22e5c831130a181a213c0850ef1049e4d98477081d041e21388b31365027e25d84b5093e148428d809f022e24bc4958927024e041a211c5c90b8e0daa20ac9af05aa0e02083c16511a604e423183950b9617142e485c70aee0dac4b589b305c61d841fa83ef0eb61b842b28793082a108c3a589a90d7e28e45288003006e05c414d85a706e20684083805114ca03b41d483a515b6182a093c92f124e049c293849f096a12ec25c89df0b8e17242bb89b30eb626a459d49df93be2d045a8c085010e257a4f4c0e513d2039a50ac5a70ff91d6e0b78a148c0f20ec418837c838f071c53240a390861ff204fc9b116ea12e42538127072a17242e3836b096a127c4ef8b73135a12ec47d86070eb21d343ad8139013e028c4d98b6912e61b8423a856516a2168c345814d0b421afc1b6800306e21b1c36b876696eb12e42538127072a17242e3836b096a127c4ef8b73135a12ec1c08b7513622dec30387590272028c4d986e10aca168c3fd883110512dee25c849f024e0e542e485c706d6277c47d4b798d162dde4b9893a96eb0e541b58b73135a027c30388fa96bf11e423a89b312de229a303c9b116be1d643034b7391f61d544d849df8b920e542e3836b05ae1cfc1c0474b9682021404389af0e96257a1c0c9af0702277c1bd4b6f8096196a5b6c0410d3d2d26341894d12751cbe5a489a88e1f1a2c4b8893a824f1cbc4d783950b92171c1b581270aee1cfc47d87591361055602080ec824f149c397851b0a42127c25a84bb08c617242e389af024e25ac4a4868b127625cc4d84127936617142df85cb0e1e021c0aa868316da027c05181270aca04c41fa89a902a6077c3c9841512a615640b88a5b05062dba5b6c11702ca234a387c5c9072a171c1b589af16da1c3a5b8c6d70d7d2dbe0be89be82ab26cc00b8013022e0fd41f781fd02a6077c3c9841b082a0a042ac89bf02aa05f44ee804905b203b434f82dd003202425b6c81313611c3e4d788310e1d2dae001837096d326cc09388d301860eda5b3c75911f51cbe2318085093e12d425d872e8df3210c37c486990d227da5afc75916bd2d964d481b313ae06d25b1c5cb01e6296a5a0c113166b0a140fe472f96c626c45a0836902960b5c1ca85bf0b9617242e38a5b06d60fac2ac88fb02262cd43974b418d062d025b1c113050a07f25b0c11707dd2d7e3ad840696bb24042f54b5b91c2235a5aac28b03f92d4e470878889ab243c26a47b790861eda5a8c7590eb610425a7c83b10620de25a6c36b0aee1d6447d470d8b7e172c07980d08e131c242e580f30e192d2e3a98724969300fc5a3c2a508d52d164d6833113b20cd25a0c165022a0fbc4a58b41127625cc4d84b4191a604e41ca892b10d2216c4d985650dc21adc4d885a50b920daa59fc85b167b25bc49d4b3b8e3e254a386c70d006e032a59cc12103412cde383870d033d2cd6093816511a501a6074806901c92cce31789a885fb1e4413782fd06e1108e2ac842313d911b64b888b083a7117423641cb97b2)) (q (ReplayFast.packedGroup 6 0x3266623852491971c4c6048c1c80ef01dc4654c978dba081a64acdad1b7a324e40e8afe9923077c4df47378e6e20824adc2c512b5323e21b843906d9067e141819e87631c0c3858b3713820ec45e64b9d8bfe2e725adc62516b5278e14c80e883e707cc4f14c8d8a56159a63ec8431051075e05a827b03ad2d862708b60985721b44b78b48985321444294c118e7e2d9a5d6c9b312fa26a43a98bac976b26d44a68bb497e330a43668c2a8e4f1c9c45a41e783ca079a469c11711a52fbe2fd85da961b26c44088b0c8cdf2f1433789a896332c644d9462b8c5617ec618466f8eae19ba580c8db11ad19be3898af50a7919ae66d8ccf19c62c021e7c66b0cde0dc2089c113079d2e2e614825b18552c664be84bc951b0e5c1b8484b823e212a503c03318f925e642087fb14fe1aea3b5c9b31b4636a43b544d992f2194a269c4d309b226fa42bc7550c15212e27b894907dd15365f8854b109514f65f78b19171512466828b1917de281c2a68a8d0922215c29e8d5497fb2fc44254a6f97e229ba429cd0510a51c6658c8bef0e3126ae68289aa8d23341434845199632146240fcb1917de207a38acb1917de1c523abcb190ead1cde58c8bef0e6d2c8e58c8bef16450c5e58c8bef062d150658c854081c32c64070471397de1c4a359cbef16321aca4c8cbef1321002e5f7800b17fa3042304cbf10c11194e5f88652991734146864bfb97de2fea5fccbef17f132266828d0e990f13dc2708584990b0f6c46b4c83823e13841fc4c81809a155263fc75d114d31f601d8030941b26d43988a0d098d29863638a608a1f04544694297823e13841f740fb852e03ec0754125824a234a258cbef1a0a2c6425888531436143a57fcbf112fe2bfa63dc247182531de61a8bff0fad10a663b842898f3237431288ce98ef252404289ae98eb2fbc58c875703861c4a416c82d0a4931ce47188ce86ef0b5c1bb4c27822e309a638c8db10c2233a5b5c15302060db202cc09b00b22daa637c74918b531b608f8c2698d70f5439084069437336450d8cda97e3380c4898e048aa3308c2a8489b8272244c44d8a1696df2dbc4d6425b84b6095c1b646358c6a05844d449e3822a278a5f7cbef0d1a2fc24fcc3f713f20fca02bc05706d931a63ad8dac8d2b238434a48738c5e224a0b5c16b10e5319e41a8820840713841014c65853a05a413e80b50a4e09da631c3c109c22a9a630cb19168603e42a04adb91f60daa086c117021914e658c853915b52c6658c80b698bf2a846734aa788c62a9a62ecbd106ad1a0608f8bde8bab19fc340836a80ab015419645398a7203842ea8b4298b726bc41886fa98b318dc2ed4c5780721e3a62ac36d05aa166a629c0f31875314602c8c3a989f14946198c46989307941dd84e1167a1e4c5594c45822a0fba099c133077d149650385249043281c410453b940e14ea4cdca071335125e50384968963281c258450f940e143a510c4f3023e0fb451083ee9887137c1dd83f6988325cc33e88b08ee726bc4a68772987b24241da88d68a6721b447f88d489b7136c2994c3b806e24e20d8cce90361162e2c589b49873012c5404c3190ca2e72617c11d08360fd2616c8391a552abe61b855110922aba526c55f1499309e27981fc885313dc4a581fc820f041c214836c955b238c43f83d507dd0b0e1618a3b1559309638f8b5906d617ec360467597b219d45ed47c399de1f0c678456d8ada1eaa60fc8311051306e33b8b3a8ed736e46dd876b1b2624ca246cdb51b6e22fc2464c1999de33c405f8ac4982f252459f4c158d26108a4afc92712bd08de11b8239145d303e3828711138130160028370980726cc5798475180302b4208441388ea104a5fbc0c307ed2bce57989b297eb09e459e42458b4e1aea11fc245047e26fa5f9c08b17112766418890a866b26b419a89d906611c76381871d0df92fa646c88f511ad1286677878119e108864d6848500960caa09bc5c9000226c44b98137044224ec43d8422826f12841a689af000225244938be9026d2fb62ff85da826f043c09b811f07de1ebc5f5c8e3119d2fa62e383da97cf171c1ed4b1f936612142c7496792ce1b2c35d4a0798aa0a2c6294451963e11443708bce88a311445f346e197b22f6c5e38a07178912366da884d1b6d121e2468487135a23fc4d943cf83b20f3c3704be18c5e28f25efc085050a07f4504ca0903f52f763c689890f2111e623c847511492f5e418883b0c0e052c1bc458f936614042c74bd590b2240446d88d6945b26d42a98a2c97a705ac5704bd191d211325e6c1c1037a26fa041c36d0dba020c5e5c06f011e2e1c0574a4b91aa292c4664bc99a6e36b46a58bab0eb52f0e5d9876517c62f940e18bc50a912f0639f88fa977f0eac5decd471a9220e469588ee85d70bac4d84bad93661804480889c9423113c2354999810a07f2278c4f10a65264e4cc8993185230ac6108a1118252ea613d8a5983ca09da4e3c9b50b0a296445749c399de1f4467845b19386271a2a1c5b1138d149629285428a0f141c5f34b1f88a22fa24e3cb1f138d152e58f8d9c8a8b1514546854b19ad2e962a28cd295431514668454f9aba153a246c4871366240424689a8922726c44c14487890e26b44898aa097031f245d44b69802a2e921f1c22d17010f7e1ef83e316d11dbe011876e971f) (ReplayFast.packedGroup 6 0xfec5f64d898256106c50b4d558d1625ac6aa4d81848236026c3c9b10b8e17242bb896f0b0e14d460a85610be617726c2c13b02920cd26c1c16f06ad360608e87669aff13e427e89e29afb05cc1508ba89af721845bc4c8591b621646424a6d915a29b42c240eb81e203aa619cc330a7535e636b8c0504b5334e1ed8cd29aef0f544664a4781c214e45a185b7165d185e4538a470c2d350e5508d429aeb1bcc4664d73967a0db26b8c6d3189d31865978c609637048458d4d6f803a006c00f86d49adb33f44d54d6b98ce21244104d699042207c4248c669acf1b4c6334d658e920a5a556caad119925c63a48788858f26cc43682c690ff21fc3c4429b935226cc3008a870d6e0a6c35f47958f2a1e42462c9ad19b2209c61442c7936625c44d486010c062314543829b85360b1a6b1caa9162a18524bdc71f05161bf245acc19072e1282395c84512f61cac45a4aef91aa234431983ea85e70a1457742c7914a0bcc16383709ac3118c08f84f307f114fe38586fc8a2b14fc28a4a5f89ee1aa2401c80314be1c926afc5a713ad35760fc8cd09ab715dc387487592de2d2443b88750845213e015802d0d3d167638f86770b3915be4d6884f0add335615a82fd0df5334605a8cd495072e946734a7999a2128248dc0030ac107d60fa891a94730a2c58e44db851a136a2cec5f50d8e28e22b5c8110b3915564d6857514f215ac2aa4a3b8c5a2a0a2f8c4dd0be11b0651d86c09ab3171c3e44d5793f627dc1b54d3b8bea1afa63fc9491a75044e0b281128f0f1e043c3489f8b92171c21189fb0e871d0c5b346af8cee29843574547936625bc63f45378a6e151a2fbc5f7113d35564a48b769aa30a0c49c4a398d8228ec51c4d4f965232626a5ca25098d335613e815b19a9351607085489a87339c69eccfd17f1305e69488ee8f87139404282008be3135c4f645e190ca1a1c2f085f118b1126665c8c8b0f86214424c8c669447305c60a8759144534b66628d2c977f245c5df47e581a2032c49c80870fc934ee42d870e9a6b210c60f4d318732296a661cbff180e1ecc6614d2f9a72352a0e7cbd9039e2f6a696c8231972322c4138d2799b62142692c395084520865ff871518ce31ec4104d239062316c51bca370fd534861418a648c2b18545ec4c9380fe081a644c97315bd313641580e8879f2f641e78bda97a3152c6d6860f1b7a273c64949798ff221144bc499b802600545e847ad843e08b43d645459336151224bc4970a8926764cd899c8c13125c4ce453f8c1214fa29bc6090a6d26ae64489aa97f732246914bf999123482283c50717f511462288bfa8a77313429d4be597ca2fe267cccf9136931960f88c64846f08ec11b4b69908626b41d4804b065d15b62b689ac87c7087c1f14b6380222da2538c5bf16c51dbe010876e9447087c538485f8772057c2318ad28e2f0a2c38b41f3879207ca33cc85f144518ae33c862a962f2c5c4d449a78d0e217c2ff85e48a070bac28144e9809a13a22b9c04d134e15ca5b5c09d16d5346e01b80f3037e00fc45d4d19886210cc2ac4d178e4233b24f1c9ed13c626fa688c6890b4a343e38f85ee96db03cc5b64d0d83d601e40fe42c593521c7c4d9897d0589342e1428aaa96ab01e45aa4d0989c2131a683cd4b1a5234da170c2e1059934162ac80e8963326cc2ff8b1880ef022403b4b2382ba05641ab482196462082657ccaf1b69330661f8c9892ef25f438f8cc08e4f25dc3934d03986620b2680cd4719f734a469948b38c0a305a38ccd291165149638c852499f3137c2a98a0c99ef13dc4fa4cf58bfe19e435d47b5908629d2041c7b509ca020a679c5bb0b7a0daa5d6c84313bd0b161628bac969725f4530856116952aae2708aaa99db30441b54ceb972a0a5a670c9b509be283467083ee99cb1c4c3d94ce1822a154a66fc8311051194e40e86529983180452849d39982299a258cb2f096106860d189d30341117e22f8bf897872f0c5fc4c8b99f6322a660c8db0c72330266ec2ad0df9335e2ac89d697fb1c7c51e4bb58eb62ff2433c3d507762ed22a6c84918650f9e6a58ce3175633e42a183e70a99194e27187470c12219c29f86530a2927d61fb89f507e13356150827695472a8c1ed4cd38e422332668c3a1183120d641a882083e705640f94ccb854a03921f3cc8b07ce0eaa664c43707ed1a9635286a70fd1067e0de819e973b152c6d6442f885e0a6403444eb809a13aa41acca91069288e33c8b9c917f0fcc51183ec909b22fc4264cb7976626a45e381c3196d331e6718cb889df047c23484ef07dd330e63b8247186533063e488d4997f095c4614c4b989614ea083cdb5020e36da101c11f04052f8e5f18bf894cf234453388cc997b058c0994cbb87760a5a30ac61517b532e667c8c8a996f15243894cb583d207ac1ab4cb3875220a2658c0390f1132be6478db693e71a2c51e48b3939234dc45941ff83fe27cc1004cad83ca30fa655c71318112ab655688d09317262c46a88e307dd32a638987d6994f1d1c652c8670ca5328e6678ce299431f5c6334c9f99f2322c68e433d99de0cf4678466b8cd6322a324c6491275256e543895a993b2f645ed81cb072e0f3a63bcc0918ed22ce4598a6e97c31a340f2871f17c132563ad8df11929311e2928c09188e31de6098b29183a31da64dcd331641)))) (q (q (q (ReplayFast.packedGroup 6 0x1bf41568367101d124e3a488310926235c15b86fd0b8e0ab432f846b0272279c2f283a90f2a2b6a44fc9831361203e1e089b109c2131c05b804b08fa34d425583a913cd12ae072832b00c2048c19b4367996a000421185e5134e04e44d98bb705ce12ac2034065809613841e0828b0e221c14032836702ea012c1e0847d196a26c469a880f02460cac1d489e6901f26c402a8bb71366227a1b3c3c1136205d40b78a2d101e20c43a487050e22279c2b488d7060e1e42032c7491062235c5198971060e00e401883671362227c03289b286cf131c4d8836713ce203c2b44031816600c24a7c07f129d36860ee8c129b3f1a444db4d9d996a28b26cdc2ab0a61360e094836c9aaf1b7419f823e984f057c4ca81b897972f4c1ab4065816e20c4476874908fa07ac4f383a900ca25c41738039196a0cdc018434b80960d2a52fc4c70cca297a1b3c55306ce309a407c951101e31ba5dbc9b516c62aea5d1c2a511312e4e27f83a70a612d4e156871f13d22c5c03088a28e8721743a14aff906220a255dccb51a11015602a89b50b92171c4d883eb161d043602582a5021a27a404688a28b1726d4341858a94db26d4341894d14d9076636e8bcb06d904360ec810c950b01fc0574a37936a1a2c5db4655829a04ec32a498d974626d232dc0c303f519564d98135081919361568b888b2b09543b344fb99ba039226bc60f1b710fa60b986fc86e70a942ca436395fe0d4c41243558b8a20c44f3879119662da442088450fa219341a24353936636943078aba869720c44d8879110520ea45b48795161a1e021a4c6a90ac228da19bc1751b05019619583370f7e28ca02ac0b700ca115c02a42db815a04045b241cd89c20d1c1a2836d039a355c08e83f480ab171423e804b00ca26c469a883110520ea46c58af7021613841e0805505ae131c1b982d905b60d541a9807900c203b42ac83a111c209bc2b08d23050a2cb2032c0650b7d0bd609c865508d50bbe60d8bc680cb26c403284e107821714025847d1a6a36141f4810f06c6128c16c82dd05b60bd41a5835506a602c403082ef0752279a177c32b0cb603b417582ef01ee03cc2ac83a11b1225f4586878106921174617889e87d3019441889b11a6a146c29084e107821714025805505ae11f45c9832b0cb604245a9859f07d2189447084930f2202dc2e38345131a073426b89b307ea345c5bd81210d0e2fb21f4c9b10782015427085c500ca34d45c98b530b3e012c23e832b05d6196c6c2851b0a4e148422188e308ba02dc02583e90d3e13ec4f643e99362260c418804b05ae2c346ce80391b3613e40ed89b307d219dc60d863d055a2a143c087909b3b0b5c3c44d9b93c627b40c289dc9b2b0ab45424b53809611f4195810910620b5c0f481eb11d20d5c0ba803100722d4a6c8c25904aa0db25c9c3a913cf20c44144065906226c42e283c109c2012c02a82d708fa279c08783631a6a361416c82db06aa0d4c0f5806500c213344c18b93075220a25c9c65b065603b4175855907422c343c088e10f21279e1e0883113621384025805505ae11f426389e703d634d45c98831075220a25c9c32b021223a41ab88e102ea2e4c0184a1d83d228726c7c1c317c50d1602583450682278a26bc4d71aae167a6c6c71b0df9361e095840c9afb04ac093498d8a36289c290804b19661e443c485ab068a00e41a089e309ae13e42cf81e903d626341ab4a57825606e235cc6b90d76295a6abc4f9113e26ca039c1eb00e5227e4d3889e9a1b01fc0684d058b92171c6ab4bcb80fe2f2a3cac2eb0f2a0caa57bc1e903d6228a198c2eb0eba0cc21f4c4e107d21d9a1b9c37306c6131a02ac3c1056e189402a478f8aee2d9a31ec0a91a0917764188cb2856f149c05a8d7c848304743b3810307e901562df80b70b8a012c16b847d10621a2c2ee88290752090415682a50dfa0a2c38389b112e634d46c584e100aa1a2c2e385c90aee2d9c21183950c7e2fb202ac9b30f0e228c0f58079165a21542ac89d701a201ac02a42419062177441483a90b8e172405b85c500960b5c23e89e900d203a42d380f701ea26c469a8d551b1609042ac84e1056e171c2e484e112e61a2c2bb8b6708460e542ff88a30d7607ac12b8b98856f26cc6c484fd0c7a30ba02ac36d056e0bac02a478782de07a409888d28c7f228c0908d0c8c7b13e436f45dd8d1620c42e385c9016e171402582d708fa1e3c15682a50dfa26c44b98d351aaa2bdc2e385c9136234d44b9868b009611f42bb85dd0752337a2eec83105ae2dbc19582eb161a2f0421185ff17da177431f863d0f0d2bde4d98af70752337a57bc32b15ee0bac1cb80f113ae169c39282bb11c20bf257bc4e108fa3614418804b05ae0cac1758b0d056e0e846178af711c61e4215bc9b10ab20db44eb80030b4e0adc40687248f1f26c423e85c51a6a36140258d8707421e3a6c3c0b70ab203a41d48cde8f1f26c469a804b08fa1e3c1d48cde8f1f26c44b9883105ae27a45b7832b0b4e0bac58687250f0215842af878e8483171c2e489b109c225cc345804b03ba361c1208129023a1d9c4a68b3b125e06bc080880a9b0f02dc02585591b0e1a7c5c48b1f0752169c17587fc97e703c45f94d87816e15641b6869f1712000c1d485a71b0e161c2114d899b1226ca6c5c13b02920cb25ccc5771732) (ReplayFast.packedGroup 6 0x188c4f886bf0e7e169c3fa81391a46234c4cd88a283bf171457f83a9021a25f433b804b0b92171c05b84930b4e33d468b40d7936225f433b85c7016e0ecc383883114661cfc311842309261bf42ff85a70e36259c06b8cf513822d2c4738a4c80ab01841fe894d095626c401e830d07fa02dc0308aff075217141a28973108a21042e385c91aaa34d4025847d0d0626cc1d987071062015415b878709c2228c19781df0dd6188c39f8a3308aa12746af86bc83bf171402580b7136611f4249817303be02240798461102d12ae51b89b088ab29fc3e3849487fb26cc4da803d00c20c3457f83a90cee1c1c1878055196a0adc27084ab0c4a00f44188749146623b451889b11a6a26d43c388a300c2242c15b8c1b09c20c341878cb50cee012c05b8aff07521c1c02a847d0dfa0ff41568b53074202a422a8a5e8957189425543f991da25c2030c06107aa0ee44d983c1114101864d8803d061a0c3c1fc85c70b9201842bb85c515fe0ea44508cb50d16321c63f804b016e015423e8d351822188c211839517da2e64451812116aa0fc40b981030ab216560a88443828e0cb21fcc061007a1a2c2e485c7136225cc1fc89b3136225cc496830d061e32d43c388a300f2048a1fcc3eb0f9d01862e483f90b8e26c403086871a2d01861fc8443007a17244d88aff0752171c03082311a2d01864da84e10b8a0c341878cb50096171c05b86230846124c1ca88a300c2115c26344ab8b8a012c05b81730dfa03cc0788b53102e11042634443807a17244da89b107f2171c3728d1714921384186830f196a0e544518b5502422dec5f643f9807a01542e485c5136a2bfc1d480b7106226cc4d88d3509c21e1c451844316b21cfc51983fd0836047422383f8888700f42df8055016e171418789b515fe0ea44d989b11a6a0adc1868cb509c212ac144828b08fa012c30c86250dfa077c1568b530152115426343fd861a0c3c4da8cb5009620c423e849d13ae022403081cd0b3e131c196844107fa27e447689710072022422141df9366012c37e8173055a15641a582e509f213f40ef832c895726d4186830f196a13843c388a300f2012c418847d165a16543a488ed12e212ac3c8459588ae111c55d89f900c2106466b44ab8072034424ec0f10ab20734172832c868b26cc025847d026a1a7c5b682a51016140430d80f113d20d141b644438096073419682e506da15644ca88ba886314042cf434b936601a407480f30ab20d1e3c982e508210d160468341866e10c2197c11d08360fc201ec03d0b9226d42e389b107d62c3a12cc3eb16b5077e19d89ec83a736040ec4123823e2cd201ec03d024619da0a1c0e902861562091c03d0d121a1c34584e10b8a048c346847d1062077c41480b70b92108c39f81d30a42146c1d484e100961274519879b065e07341a2811d0b29074e1d4883100960f0423e81d308b6133423089b114662da468b83411afe26ca0efc9b1007a1a3434584e10782167c44f84c70a36148423e812311c220c434385c5009634d42ee832f016e108c000873f09c2012c1a5878914660e8401c81cd068a00c412c85e5022e1d9a0e6c3471589048e0e6816f136217140258d35007a0f0402a847d09c2110c0a1832b05d6048c47483370956018415581df0b920f8c5ac44438752279a0e6c03d009611f44d88d35039a20c41d48828839b050c5b783c102de05d42e289b109c220c4346868b0d0e167c2638423016e148428d844300021cfc2f281cd146517a62ac836d01122e2227dc43107e202e405381b880cb2fdc1f7403d816e26c427d83c100ca171427085e902be012c02a847d1a6a050c01e80db0ab2047421883f0807b13ec2e2804b01d200f438382b7055a189437e45e98096015423e89e9055626c40ef8d35028513ee1d489e6807b02dc4d885e90f2a01843c0815f0b8a0adc270804b00ca0f0402a847d1a6a0cac0a1812309f60ab43e884b7088a18945b082410dfa0d5c145803d0f451f461e0846308b51e8e5c3836c8f2b1e042e284e1009601941e0805508fa27a415580b703be050c69a89b08f030ea44f345e98bd234d44d845e98bd202da2f2c5e506ad17a64d885c50f2a012c23e8143078201542708065101e0fbc4fc80c30ab203a4156862502e61a7c0af87a30a42077c2d3832b05d62dbc41888e113ce210442287810bd225a43e880308f031c9458682bb0ac21e0452747d1981e00e43e8878a901f11143d141df93d2275c14c80f701e6156408e83ef07e2077c36f47a388fa0f040af846308b5050e0a18b6e8f2b0ea44f34431820202b40dc438387160e0a0efc4330412077c2188559150a0db2357c57717d917a644f897312fa167c4d98b631969179665a88e900ed13ee27083c113d203a403485a701e6156408e83f1020202b43c981030c3e26cc3b381dd1a1d124e54084fa86cf17a4357435595fa275a0b9c04b0d0a3374074414382860caa032c62508fa019438381730a4e012c37e815f05ea171c2e487c90bca0d9c2114173878228aa032c06510c62194211406591ba0194293804b08fa05cc24989b100ca1d2438287110a36148423e80b706a9124e37e82f50bca108c1b3c83113ee20a465982eb0f460caa17ac2ad05e905ce22c806580ca252449d897313610196025847d00ca124c2e280650782015423e817502e6)) (q (ReplayFast.packedGroup 6 0x24bc2bb83950746155c4d689b30eba25bc24385b511f217cc219455796ca1a8c09c8045007e178c1ab81a100ea155a351c9b312de2d942c1872d02720ab435186be8aaf1ba41b64433951615d21d1c1bb132a15641c9c08114b50ae62e38683049a25ca09fc71f0a4e16fc06e89ad0b92210c16682d70d06127c2538a271a6a16cc41b882f135e20ec2e380b7057208c431486fd05161c0c1c989b3027e252c126896b0746179c4b689630bae04e42ec88e50c16223c17587ec857302dc4d682d708462d344b089b308c60b543b08559010a296a09fc49f144e118c16a87610ab224dc2ab40dd859a1a0c04d84b9097603744d489b10b8a0ae44d7843302721bfc04d807b010204fa37fc5930696027c4b986ff044a2fcc05b46ff81e226a42df86830e3e294435f85a70d9a02bc1b48a5b016d10ce15c89af144e03744d4809b0972129c25d851b0a4210cc0b5850f0695164e4cd81f50b4e1c7c2c945578ab2026c04f836d11d230ea219c5bf002602c403a807b133607d42d381ad1366285c3c9803701e630ec5c78283068b0e6453242b98b8e17244d88b9a827f027c1a540dd93621a0c1a28a270a42146c25d849f01360b3415c84a70b7e04fc4d9815f0b8a208402589b308fa10cc474834b152a0372219c8e90696155c4cd85a70ffa0bac6018af30822024c6264345935e25344b9893b10f221ec211413f85ae171409f83950b92171c3c78422827f23a4414883b106226bc16a813f01ba0d2a09fc8e9009625bc23e886d027e169c5b38344827f23a44eb80f70d061a9c231896f10da15645a4811b135e0fd44cd842d086604fa06ec07b1336037452d413f827e0d5a15cc47d059a0b5c04d84bb075226c442188470096362c15c896f0dfe26c415c82cd05ae0e544368b6708451bfe474886d169226bc5b383450b4e266c1a5c8a317950d161a282ad054a29442ff8422868b057c31e80e900d206b42ac8129184d0ae616689b1108611f41d488470096362c0af809b094e12ec2938a2713661bfc15c882111d10ae6025847d05ae1a0c1a28b7712e636241a58559055a275c2d3809314a21af4203869b05d61bf447d82b908451bfe2e485c707d501d6044807485d3118c62242cd8b8e172434182cd049a155a166ca2708c60a5a126c94b12d624ea0ffc5c91aa904fe0598035137e27b46a8409b8972127c513813f03fe093404d89b1135e16cc41d808506f1026e34189af002e000400a89ad11462b2c17482cd05c226c44d9896f01361a9c3d789f501860db407985c90b7e02dc2e284230fa630ec43b889d006e05fc0c480410ffe06cc04980628d4f252c59f43938d060dac2bb892f0d4e23b204dc9b1002a005c4518acb136625bc17489af10660e041c9809b100e1bfc39283a913661a0c00085a50b9202dc2118577125e275c4a5892d13511f4e34180010846171c43b8966849b04fc16989ae84931dbc124824d137d0e8e341836b12d6179c51d41ff827e26bc042813f0972127c25d8a2703fe0e8c16989ae87470de403883a3002e00544d688a305c20eda292c9a902be11f42924773850a00dc23f43b78b7e02dc1428b2d163a0db21d1c83b0b6626c21cfc5bf016e2c2a0d5c571076e26a409c8a3a827f26c4475810b0212127c25384bb0a3614845138d35135a04fc475810b02120b5c24f84bb144e0b4c16889e71446118c69a89ad10620ea443a812318c60904043807f16121f4c1b689270fe22044020884d16be0caa09fc9b315e6300c23a8b45082234d44d9810b021204fc11083a913cd04fe0858d35135a11d46c285bf0ab2000405b81ab027220c460a82d7002e26a409f85c70b92355209fc2d307ca246c69187731026021c52d8185073e29941d1828302822c7409f898306d9246e091891b0ece355c58489250e3e2dc248dc4630246318c65d808700fe0b5c3c9891b0fa5260e124876e913b121c23a847d113a17f44d449678c1a24b647681210f5d23b62fe8a3a91d7127c47384b9144e26c400b80151a6a288c4d689b311462b2a473c11f0f5d1dae475810c8ca7368c6cc8da90ed636fc3294431886226d246ec9a908fa012c5d147c58e92236c3c444ed873613b224aca6b119d115622a87c50929234e4c389a9178e2f3c6c748a1980e308c557483380ce01b41bd482d935a210c3ae87aa80e30274038837a904304c42874817936604ac5b281010819153629c8987179e2f8c60486b30a9a0182407c62d17f91f464d481b50c3626523d1c9b509c20eec263429f85220a7c3f345998bce16623cac08d19951e1e03c812281cf169c073478185aa265238acb4301f21d5a389c3b90f262a9a368c6d10d9d174666288c4866726b41968a19066503962d385d101c911b64da868b08d91ba605380b916c91b9634588b08d1305cc3454623936a25bc45845dd850a2bc2292c1bf00861cb2276c46909d912ae47184630a65118649289270dd103fe3c98a65007e0a6407f80e887fb2cbc5a180f910410d8e6d28d991b5236fc1b141df9b4a2f444d9410d90662e0a06bc68d03ca1862030c539130e2f3c5f185490e26330c5ff87150a4a31ec416405587c60daa01ec061007a0f541e0858a807b018402a8a6d136201544be80610cee00f42e2804b0b8e2bfc422884107520ecc383830d061e32d415b810d01ae11540ef86270dd6) (ReplayFast.packedGroup 6 0x26c437880ad0a4e171c2e4885a815b2d5452c89a90de202dc37686f30b22181c23184df078202b42e28a9518ca240430182c70816169c59a804d01e203b2056c6070b220f0426f84630b7e2d5405b8169044e07dc2878115188a173c16a80ad0725089e05b827d0b2216fc30389b110da118c52c89a90de21bcc0b48b1b05ae0b4c5758227070e00d42ad85c71699089e2a9835703f2113413b87710b4e089c4bb4b1b8782118c14b485b8aee188a303c85b0b2226c437886f30b8e172435385d302422fb430384228b2326c4378886d0c45156e2fe855b0b222c6a5adc90916012d562df80b704fa03cc61d4b53936a07e43324b4b92961612580c7c916012cd63b18998966313dc26f8a3694b329644d84b2b967a1c4a52ccb2b016e05a459882a114b12cc64da8b0f10f621e42114b2b8b92171c29389b507d62c3c4d84b13922613d2585c9b503f22b1a285c8a30a152c1e1ab83c30a1d2bfe2ff8bed0d421afa575caeb1409069e0dd811b034d2b4e16987ae952720c44b84895935205741528045112929be4da84df077610c23dbc9b30a020eec0964547936623fc2a3421f9a3a34e44de89c513921edc5374215843e085443688ff152529563468ad28f8325bc5398a551161126665c84990f8233ba57ec0e50d752bc660b8d4895a713044584429913e26a20fec08503fa10a427288ae95971a343418a04958f26d46a584ca958b0eec4cc4ac393be20a405b883b072526661b6879313312af609c81350d6d296613c8a588e030b5c6b2429f935e1bec14f870087db052c0a983ec95770a9402581b8954b118c3b143938ab20e4c1b64a85935211dc5834a05850a2af24c0c11b03760682486c15f15a523b668489b491d713840f289208df31be44d64885843a2212283c50717b211445928bb3140a2f6a284c9b313021422273c03909cd0bc620d82f0893b12744d6485d91d626a240bc21d11d90d261a489ae8f1f077456146af843a1aba26bc81713510c5e18b84d68da308b43c7469587820f541dd8b130d290d461a886d086e70dcc4d4444190ba110226dc39b09b51c9e4868726922b31bc4d7467b890e2452262c9b50cf613120fac34f03e901d6058807489db0a3427646c18d821afa072c2ad01c91b6e36d8d7895030c3c5e94937926e34fa329c65311a529ce5dd89b494db007c00d81ca94bf009401081ca90fb23c443e4a4d9b262ed2524c8ff190928ee3c9880a9447348c4d7417187ea05c40d146498a2e192250cc8731365153e2a78d471a9220e468a88ee8dcb1b944da4a15874222aa504c95112ae2702473c4f305a6239a442c9b30bfa23b444288a493ff0b5c4fa49f9936610444ff840c85e310642ac82f1051a34824d3c02b078228aa278c46509e1266616a89f49307047c2798a0918d9259e1dc836d0f260b546b049379a822d5c539417182e22b1a49ac0430b0524b64d482a10ffd0bc661d89370f250bb617682f10f19249e0c9818f019124961dc8a650b9d247e078893692370b4c1f84815902a26ca475c72d036a010c6c146ff90da1bfa472c8ff16f6233244fc285023e0bcc500819a892b1254468489d85ea21d650081ae904320844da484f936a208651b8a69161d20665d8835683eb01ec0fa481585ca2c7a403ca7f0cee27c23f6c62515491f4e69c89bd138a27244e8851509b220743dbcdbd1b5a1d6c5d5874799f6353237fc8ff14951ba627b84e5116d1a8e46d87cc8ca72f8c3348bc2880f300420346078e822d344d845eb81de03a44d885a7075225cc3fe45d384f613940f289988b6b205440c89c08b2736942a58dad06c5153644f8973098911063a08b668877240443685ea868f26cc1a3836c866b110421d833489af153464c42bf994a194c49a84d70e8d094e1408253040105261ee83fb057e052412d437585a620ca16ec9b306da1e4c6be42d9942a03ba158c8430ba50abe01c80ce84830a945f9414980061cd2082c7b71361037605380b90c3d027e01c878c81370d5c028c2d307dd00ae24f84bb01ba047c0158433135d00ae06e849f0976048c06e814918c6289c2318297029a026c24f84bb048201fc1b6807902d6026c00d809f0b260374513814908c60a5c1ba8c63029a047c04d849f0976149c2908051005a00ac16c85c510620b7465980f30ece0ac41428ac101d2213c08282ae80a300cc08f8463050a069c02880308b2701e41ab455793520db44ca80ab16c90ce66c28381029e051419a423f867208fa199c087165905262da80dd013612e424f84a70976289c042814901ba16fc0428285016e2c7425d849f16821f0c04d84b9094e289c04e8b6b076e26c40a7814517ae16cc65989ad06660d2c025899b011a26a42d3871f0aad05263038cb31362021430385c7016e17245a085b3135a0d2c03b83b70d1635541c0813b029a0524199804b13522cac2c945b5935e17242e389b11aa9155e59585a288670a144cc40dd81ba26c2166c9a9132a0db40958b6485732cc415c413f8b92171c09f42b98ab224e209fc577123e0daa06ec0dd135a0b3416b8683013612e425d88430b9204fc4d4815f0b7e02dc2e38d350b6626bc41d846305aa10cc2e482b9027e26a406e89ad144e12ec24f809b059a16fc05b8d350b6620ec4d7815f08c60b5441087610ab2296c03d835708ae22f2219c9b3169a))) (q (q (ReplayFast.packedGroup 6 0x32d43c34afd8bfe2bfc3508afc97ef26a4260805f13ea275c16d81530ab1158e219828502320db42ac8bf68977158c2b48828893f00ac436849f09760e3c4d8896f016e1e1c3418c2b135e11342d385c9127607d44a08947174726c443e8c7b1052161c417836b07b62bfc5d18cf498f7211442085690e36201a55fc085168106865e689e308ce06823c0c11502b231143c081a08137137c4c0815d172a026a271c13916c90afe08187668567364c6cb8abf103a138c15f851485230a4415986bc98e726042ac48a989be2e7c454850e8abb28cc2ae46df85320aac36f443985b610e420d84870a1d31be3c6878b05ae2d3a58cc9ad0b8e17242bb8c6f13662dec58c4c6f908618ec2114bbd98de05c248bc91717792c1e0b58b06910b08c43498885127525be4b789b098df05341f7403b86da156401d869e8bf302d414e8bf28aeb01941b643518aea0d442fc4c37816a2db243ac9a9090a04d461b82a5009621d254bc9a9054a2a5a62cc847105124ae01180210ab224aa578cd15122e2bc25b0cb610f5531360e189a895ab1a3456a4431936a13841dd81dd0861311e27284cb00560f2c26848519972322c50d8850988702145964531874e120429842c7936624041634c379352012c2428b46963f26cc1738b1e8e6b08b4115842287171cd44d8438587160e145e64c23809618420f7c15f004a008400e8477059904ce0f7813306ad305e47888d911ad30562d3808d0359304643d88790845303e243847714cd300e43a846a9797118c5e54c018db233145504bfd867608fa5fbc03701a5079e43681e697c326a45e28669176d2f564508c4a97a7236c3a08788894f244c25388b096530a941508b288997132c513859e97a300d42a94bcb87821c02343c68718b119be33787d696c72d8c4d44bc387b623325ddc62f1202235a5dac62f17a92b6e3ac8ada942b285449b456d935a1d74487856c96372c6c69f40a393621d740514a1d93660b9420c89f893470ea454a89df14b50f4e1e98a1c933f06ec08c8cbe8db3267c4d18a1b19cd1b3e61b8da118411526025847d06550f9629c854886a31eec3dc83510db21b3a1f0c3e107ca06825d6cbb317762f2c59780f90a722f0c5da8bac97972f845ddc45f175a32dc070853916862cbc2db4b47935204d45a34bb7979e2f8a5dac5c517c22d0c597853c9763312c0f28c3e96532ca46604bad83ca077461f8c4697471c8c53f4b9f8046009400f84df1589109e0438426973325bc49d474d9212234239ec74d0e7a2b6a5cbc90914cd2e1e6108c36970719bc6504b7d935a33644138cc696e326d40f882e096df24b416645e18bc20dc22adcbd917b619b433889c0828319d42ad413d828204f2585cbc713522ecc5854b6991b6235a5b1c129037606d2021c043037e06e2060c0c101b2068a110c9ad05ce08825b0c26b11f11b0e1b88a610b421b0a170c9b50a021312167c2cf05c12d7e220836a96ab34fc1c48d4096a724dc6804b4d87aa10fc639406f970e01bc5be448b891614c23e9c9ad19b630644d24623936a1a4c31146459be21f4a2f6c5ed0c892d2e46d84948cf318dc33c42c3858626d2508c48714212c6e2da8d409617070c0304aeb91fe233254fc62f12022332546c14d1565180e470860294e72eb44d84935935206fc49a49db8db61afa3e0c5770f8125de4da886d14e5049659e8170822304440924783935a0db40e682e50f05077e5d583ab0a86077a415c82b084210944f648ab89be323c45485cf02360db2454c2d5199109fe13f827690b7188c4d94499997212646784809935205d4022837289e30e6c27848038ec62cd43b8c0230725045e08b8017196a138459e455d98ae1e4447189d488e732d41eb847287f315741fc410190de304202bc10100ad185e2d08811101106d64d481b513b606da303c1dd0ecd180e31284948b2321bc46a44ff936a13fc4da852303e213322adc673151a072a287c61713650bfe68c89ec85630ac44d642fb8bf61c7c162ca610d810b0e4308b4a8573200c4d842a39156000c49b42939086337a113c1f70a1d02b62e489b1015a26d44b986f10b8e0fac45840ad98ca17242e38293044e26c452c89a90de21bcc15c82c314b202b414986f30dda1bc44d489b1044e2a0429389b3079605a423188db15f2235c5f4830d120e07e45028b810e8223ec3a682a303f2281429382c512d6252c5cb89b0858b0d3c5a942a3960e04e43608a61054609ba161c36b135a1d543a088fa85732fbc5cf81210ba50a8e41b882f14fd0a4e05689b30796149c5aa80b702d22a9423184df166a008c2df827d09da0ae457c830d061e07e41c9827707320a8c1498a9f124a310c08a835d00ea0d2a15cc9b114b226a437886ed0de626b448482c30571089e63280ad13662d5405b82270b7e2a042e385c90f920f2c2938169154a118c26f8af9166a0fac186802316160e4c2a9835d1889089e4d88a5913521bc437686f3135a089c48482c3057302b44d983cb09be2d542318b35072e29644d489ad121226c44218554844f171c2e487c8815b02b452c89a90de62f52056c0ad136a0f0426f84630de61bb405b86f114b226c42e385c90b7e319439089a90bde16844be860104fa2d540b4890116ba0b1454482c3166a1d8c1b8875300460e4c45482b9107e0bec17f8c56815b) (ReplayFast.packedGroup 6 0x1a2c2d088050b7e17246ad8577042a10ec38f8601135a118c51589010c5e102c4ad8a870cce13a457d82cb0af21bf41d7869b06321c5a122c13715c508562e488a30da2349200bc2d700ae0f0409f89ad001a26c42e385c90aee005c000875910d22f044d784df0341005e09f89ad00ae005c4d4800d08460e5445189a6802f171c2e4857700ae26c400b82310d26205c03b8121111a0f0416b846307dd005e02b800d027e26b400b842300020d2a00bc9b10b8e17242bb82d700ae0f0409f89ad001a0e5400b84230eb221a45e089af09be0682105c1dd1b0105264d6832b008e0522104c54913590686174834a82930d5c09b8818827f015c0a483c113621d7400685c70b92210c211813f0aee000416b88ff03421a343418a050e7e26ba0d0c077125e2224174834b11f21dec2d9414980ae0f044d8800d12de087411582310d2621dc03b892f034226c44218877072a1d742d98149114623fc47c877f0c6e235a0d0c9a9121e205c2fe84d50242222c567841d08c60fd20a4c9b10d260874115892f07821d74015814911fe28ac0becb610ea1052634986370be621dc1e0802b0bb60b04231890d08c1028e04284e502f9015e4368057135a028c50989a88147015c4d686ff00ae26b447f886d1362233429986ef034218d405183bb1362015c4d6853311fe2c62051c86d12de015c4d688ff119a1bbc4d8893b0a6612ac4c084e10eba171400680b701460a940f982090956260443680f301e231cc0a489af151a212a104c073009a00fc02285c306ae0ea4075836d02920b4442589ae8147015c4d6886d0a6625bc47f88cd0dde26c449d83150dd60024255875d0b8a02dc0518057135a14cc436896f11fe233437789b116ea085449d83150dd60024255875d19da212c586828f05ae0d4444f82b90fb2315a051c9af01460ea453a8a8b06a1028e4d8875d115215644eb85a7014506864438b3e82933154455854680e703a41d482d880af09144d880730292099430186350c5e1bbc02b85c510da25bc05b85c70b7e108c15989b10eb21eb416b800110da24ec27b87e300960a1408f808503420a1426084c303d232d44fa8381006a054c21c892b0da906861038209096a12fc25484ed0702263c1058a9507320684155848a84130a146b7811f09de27d44c58b6b0412121c1c08b11097212b454a83991b360682159cced135d09164d880730882108a0bec1e91681052643688cf11b621b4039860300ae00344d888cf11c6108c3ac87ad05ae05f203bc4f7173101ce02b886d001a26c43498637119e238c0a4886d136208c410e88b30c6e233c471839500ae00340398603113e00d41ab810b19d501ce0068057043a21b431b88cf11c626c411888b300e623fc24380770752337a03bc395009601dc1954149935e137c15986a7048a0e54301814902f909161ca88bd04890ace4d7839510da18dc46788e305662d2c502814909820a5a159c86d0c6e233c471839518e226bc50288bd00ee130426189e4848b0d5c5ca8051036304845f6417d913e00d4675414982160d5c3018029113d01de45e8357021233aa039c23104560874669405790da21cc4d440158e8622ca009c04b0f29003600689af12de0e3c2e4857716921c3c27b8c84801b21b403d800d0026154c1c78015136225bc05b85c90e1e137c03989b10292127c42189ad12de07d434584df10da1c3c2e485c503620e3c05b86a70782015c4d883a903ea0f04436870f128e25046158843135a137c03d800d0026154c3ac86d105ae0de41bd839b02fa01dc436870f128e250434586a7108626b41d48015001a07e4159862f135211f40af8bf680ef113426885a7182a074463d872513520eb460b83dd08fa012c0bb89e3055618f202bc3db084617fc35780570d420912039c073196a01dc2d3830b07b61d64368872505ae1f8c1db838d06f50c2e4b789b109be21b438785c906161a2c357812108650c2e21187590da21c9416b87e306f60f741db42b3982e15a4381871b0df9052600680130aa602dc0a485a700e505260fa838f12de161c1ed868b10da01ec00680130aa600544d884230e1e137c29a85ff0d5e1f6c35d86a1105220ec65a814906f9015e345886d0c6e1abc5018aff02420ab438f8463171226a41f783f501e2057c16a805707c106c643689b10d1617140d88c2b173213dc64241b183ea1a2c436838f136225bc05b85c90e1e137c324800d0026154c436807b12de07d434584df0fda2ecc38785c9153e0e3c05b82d706f220ec54a882910fa23c468a89a903862d0c5e385bf165e03e400a849f001a357461f831703ea14e4469898708a230346098c21155e31d463b853b174a207c6b58ccf03622fe400589930a8a1b644d58d291a6e26f44d880130aa625bc34584df05ae01ec1bc883b0b6619ac68e87471aa62eac2a182b3107e16cc6628d26856721044228cdb198a0dec436870f0b9237141c787411b261d6c40383150efa1b4c678885315e223bc1d58d971b5e273c1598931092235045ff87f506162e8a403c1f509be21b438780b70b221ccc24386eb0c6a2fdc22687870b4e251c40348f187b60dac3578c71119e0484471831507de130422687870b4e25045d146498da20f6c1b58bc30d5e233c47e88f1089e0c546428aff15fa1c6c1d48649105e20a2642c015001a)) (q (ReplayFast.packedGroup 6 0x18dc5318422947319dc4a58b768e7b09ac39e43e7999a26943488c5f10d226dc69b83e689d728c43c484eb191a139a1b3c23504760d9a32bc04d0272195c0d94a2599ca214a508c8511a3928065e7866693f729fc360442f885e12323c7c8591696097c3c748a783ea0d2a25ec68313690af64d9875d11fe229c15e84bc93e719fc31b86fc922f1e743d489168d4f1a0c35349e5909230ca4e0c15313e91ae636485a10d7126ae65c8532934f23fc39088d693170c341de498791b61f24467496f9b120d1a478c79d0f5223c2218c4310f29245e678891692c3252c64440e581ca1aea4adca8310d1256669f83911a81101666686ac88031004202846a925f32ac672491799b2331a356c4d50d59243661f8852843f345410f48f791fe2dd2478ccf119b2350a469c15f0c21005e00b89ae917b02d461f408b811603c407748b3972a0fda454c83b105122963178b5a88a70f5431a84531199227647188d0911b0d5c0b585dc8f5b121c23a87ac910f238c23187cc910b13840e94869960614d242dc669195619a461f884d1835214e1238c4e909b2ffc350484b90860e72416c4fd09f226fa411c3a916d9205e175860a856726cc23a82b2900f03c468647e387aa0ee442d47db907234ac69947d9985e3152059c085164d00ee059803a8faf118c4c047c191fe20b23d9c0d1019a00e44b847af8c6e233a3d6c485166623323cac31917fe2282342c0b50d0912fe66684be8c930134324478f86d61d644fb477f850a047c231876582be2b0210ec22b043a27ec227475186d60f6c5f6427f8a3a09fa3a5c6fd147a28e23a1cccf10451cf6133878c8d5f26b435789b0852f118c14b4717922e2bc2204c9b308122894206465b8206196a318c74112c105de0bb863113511aee35e8a4300ee1aea387cc4b1762334461f46ff98322dfa377cd6d035e141a370c9a90ffe06fc1568ab916c91b6623c8be1176514ee5e2853a8283050465446ad9a7a14d40d7ca1b19c501260298049035d0236046804b0ab202c4356445b8a4e0f0422d46b7890e24244d482a5026a00fc35b42f58d7a0bd435c46d188722cd223cc47917c62f9437083e48d6f300c4d442299952340a0dbc229045e06da357c84302f91a866728c4f096a1a4e12385768ccf070c5f14663838632a2329c4f317bd0f361e682e715e5192602586628c0f154c1de4277816a09da2e1c5530b8508fe11f83430db918166258c00847f08fc6ab45fd936a149c5b845f394be22d22e1c50103ba311a2c3c74910621e422aac9ad108615522bbcc131951152638f86b68a8f11dc613453d983a30ca070c0e117c62f943708d448a770d445e78be517c22ecc6a24539891632ac5d9866918990ede4c883b6877f126424f899306320efa28cc3510a3114d667f8bf88a6733fc5fd450799fe26aa278ccfd17f513be5d286d889ab2e9467444cb95421b6225fcaa119d112e661a853a896b30d464c44ab8a0e302a254c5071819002e283800a88a31144605449f88a2303224cc4510015125e29e87b2892314f43eb448b8a7a302223cc5390ec911ce29c898681c303843b243e98e7a0daa0b3c17707d104ce0b38132858f0b1c4d4446d8f8226d2230c47313690bee33f82fa889f08c440b443b90de2d9a09fc901027d015e31780568873118c5f5443783ca2b5220ecc231351102e4ac874a844f0f2411343ed851213c2195c3bb0f1d0c2e18589b4851f056414741ef83de26a218ac4cb1369045e1ea8a54801f003c08b42d9987e14e44c3845116860b4407c8653062a125c33b8c4b06560b6429e8b3b17650f8624387b7068d0f761ea87ec85b32f1c4d48b4301f231d2160cc3f178e141c60982c1148e125c46982d8876f264c1db43bf9896125a1dbcbd5092d0ebe47088ce85b30b64625438f8c5e2e5a1a8c0e1130d0cae6068c090aa10c666098849170d0c560058c0d13250c2e436846c85b330346108aae85a32d0c07c85188597141c5ff800b1816264a160cc130016265c4c9884917fe302a15cc023004a007c489897d068d0ace4d983b914390a3e09883be842b336467189ad198a12620d6cd931372271453d8a4c819b20fc0664181830205fc0684149935a17644e088f711f1051e1d489d6827f113c24389a9035e2804508407793520ab409c889c80af1c7c4f9401785aa0fb41bd401588461d64682400d8b8a015c09f89ad001a26c400b8215002a269c4d440159362003402b813f135a005c2e385c90aee00544d784df00ee0dac3028395102e24bc090888b02472b4c1a5407796ce26c200ac96f00ae04fc4d680171362003410a8077016e06b42e385c90aee0e5c5a484e103ba36044188149002a25bc0068057027e005c4d889ad042a171c2e484e11062048c16a814682930db45b683a91051051e2bb83c1135a2d9c414836b0c0a0ea41ca88170bfa04841f88437028e11e40a4412392de003402b813f002e26c44d68215035a01dc2e385c90aee2d2427081dd10221fac043812280ef17242e38577136206b400b8057027e26b4006896f12020a3c03b834b072a099203bc4630aee0f04000836b0c0a205c2fe8885125e01dc09088a515a61ebc1fa89af05a221344a6801b0dba181a147c463078200ac57c816b026e1e3a132cb67084506b600b8057078204fc4d6802b001a26c44b78d11035a) (ReplayFast.packedGroup 6 0x354c1df8c4b134a1a4466285c11a9e33345be8d1d1a721d1c4de81df15e223146b485c5168502fe05f85c8851f26c4427828f056e30fa147c9b1135a16fc4d98d35109e3694597847303862f1c5e78be3093e0c6468a802d104e33646098d53077e312c4d286910c1e34a42e08d37137a164c4d889ad0b7e34d433b89b3002a171c421828f135e11dc0af8707016e138c4968cdd0ffd138e4d981ef08ee057c4d6828512ce172440386750326138c618459397660f946558d4f067a2df468e8747175616c44e485c5136607bc5e381c30b261dfc49b45939be2345433985d115e20eac2c989311a5223ba34ec82f1051050e1d48843028519d6531836a836706cc2c18139055a2942018c04b02ea0c3c01846519366202446e81f50ca119ce07c8b431ad20adc61f46519366278458f83568c9f34745788d390e8e26f40ef4573846a15ca158c62d0c9e194415846678e5e0b6c1b6466195e2351c614823314290a3e4d688c90f561d541ed40098e4600220fbc1f7051d14f660988490a79195e5918aba843f26b44138cd918be35b46d2860f1b2637c46668b7d035e087c41c8d290359184e4d98c5516260d1a2f0c2d707e10a560af8295179a2a122e0ccc5135a33644138d428aff17242bf41418282319a2bfc5c70af1136e63085be88cb119426d457d907a22e22bdcc13106915e631288e1134d0bde339867505ed13c64318768835f13c40d785328ae7102c166452b951e1272281c71f100a1a7437e44eb8c5e184a274c5c91ab21ca2263c03f0de90f9e66c89ad15060f9a10acb2f08f20f946558d4f18262d0c07c833d103e0852241c7031b1908d601280230dfd08ce1198235094108ee11c823b0941102e00d801d0dfd0dce156837287cf209c69e4015802a0b0e4da868305850dce15085c0867b331466642f7980a072a176ccab1a9e079461f42d18c4a171c4c3425f906e102a00ac0150cf226c42208422849f207c6568c66847b34cc69b8747137a077c6a38d6f126d017624f86cf176100562e2823d1a2a26bc00a868d06e6097c12785c7130e1f2452c8b690cc215cc2bc857f09062464168824f0b8e1f245b48661130e057c05b89b3135a121446d868d009a0ab439180770aca234c33d8c31060e108c000874106961cf43c8878d00ba20ec49384e685a31bf46a9868d136225846f88cc5165e11cc1688b430cce127c42486cf1762070c07c8a59076230fc4d689b310ea353c2028ccd182607bc5e3815f016e121466d84991326267426586911b4a0a2c3838c53176624dc6b489b91a5a347469c87471756150c1768023067a041c61489c90e2e0eac2c989311a5223ba176c0b718a6236c1c982cd0ab220ec1cb893900722f4c3c582f7084609ac2f0425f93660dcc4d6848511b608f44d780150d1a097c327862502c215cc43a85790afa120c2bd80b70b8e2f9c37587c90e821cf42738bd3107627dc17582ed0a06298436081390cae102420c83a2878b34e43a38d6f137a2d4c0ef4373802a2cbc23982d11686199c24f88490d9e2ec4662823d1a2a093c1e285c7160223c424c8993133a132c34881c301f21a344c38a5907622d6c4d9804d02be0dcc61f8d4f199a245c68e8d39137a1d1c3d48c13120a23cc5e387c9181e36946a98bab0a8626c44b087a51be21c1c381870b17662c6c6b488c50e2e0eac2a58dad139e164c4988d2911dd0f1652389b0847b171446d8a93047a20c451883c5135a13a42bc848309ce189401e89870b8d0f1646d874910621e443ce83c510ca218c21143c591b62a4c11e874910620f145b4864f09d50ec6655848b0eae2ecc59d8bc684cf1ed44d640159362099c00a89b310b2236c3d7878f0b8d099e4d882671a6a26c44d68267002a26cc5da8831007a1d2446d8a9318b208f4275426784ce00544d889b310b223fc5238b6884cf099c4d842ef8b4e1aea133c3c104cd09a633b85a10d920bd2133c01513661a9c4d689af08822a041338553072a108a133c9af09ca131a00ac267002a236c41887490b8e17144e9824f0cc2261c31284ea84cf00541338d351361099e46d88310e9226b401e873d12e208f427385670a5613a462c89b0802b00544d840078e061c6c3628006817f18942e38986805b18c438c8a38802b26bc33b802d12c2217c4d6801505c2035443a40159a2a217c05f8233046a128466d8b2f038633441778473187e0efc24f8319189600b446d826904ce0ec45d989ad090a19dc4b08df11b8a354c0268d29002a217c05f88db11061cf200ac6a30f5e233c5e3816107ca00545478cab0546353c66283e690bf00b452385c7130e093a05fc02d0cee25844d789ad017e0b8406a8874817f26b466d8677005a25846f888db1b8a070c68a8d53165e11cc6098d290b8a2d0c16880f919a2199c61f82d9198a127c18c870f18021a4405f886310ca108a05fc6a30f5e31e45e38bb3062e35a4202866b1a6e34744de87471a6600540ef8af11a8e30a405f8a14805b00b44d7471990d6108a2f6cdf10e310ec638386250bd90bbe239847917c62ecc1778bce805b057c46d83cb08ee19dc42f8463051e13b44b08665098a0d3c2a984fd0a160e1c014802d135a291c5318c7d19a2171c41787c9187a2c043d288f3120a0a2c1d880f712711e965b487a5009a1bf403b824f0b8e30c44fb836a948f))))) (q (q (q (ReplayFast.packedGroup 6 0x1cb40d944839b3a26d2232c67709050d9e3838366889f19f44b043e387821f8a1e8c463113902ce05989ae847f2ff411f43cd95b226b2115c22b089d0f161c286b28757146c23243a3879a26ca113c385092d058e0b18226870b11e42454377875203aa1b1c9ad1a7e35045ab8937142a0e340dd8a450f7a0b3437a848719010d5615189370b3a1b1c3704305850a047c03f82d085eb2384383857c835b1c2c46f88b880bb37c44248c130932265c4d9849f063226744d28691035a34f462f805d0f4501ce079803f00e50b460ee84e1192d0b0e61f89b112fa19dc6098d69178e18bc28142c1936612144b742b1854205b45d4425f938210520c3c2cd030e2cd2127c3a3054a058431786f5047a00fc1c9423d8236225420d891b06ad08564d983bb0c4a238448e84890d6e28ea0f7c51917c5077e078835483831a444dc419393660f4458f418f9766038423c8b430b6e2cba0a1c7c1135900b632c8548802b005401686a310c6219421140bf8cee27ea016c02d176a0052016c02d017e26cc09a804b054a050c1e588150a8e01da0a1c9b50d06252c2c2891110d6108a05fc0150c5e171c2e480150e3e19dc12f89b111b61f245c08be913ee235c32c89070d8225e434e8a7e805b00544d889ad0b92171c1588b5a802b00544d880bf002a0a944d8815f0286057c00a82a5136200b435389b503ea063c2928b6315022374451834b0f0a154c167836d00ed063e4d8802d088226b42e38a48828726bc4188d350b8a26b40258b6311ba004a05fc0bf10ea26cc5a5844117cd02fe4d685c7017e18dc31c8674817f261c2e4401388fa20a405b83a90026228c0a140778b8a02dc5f9402d82be00544d889b3026a21d423b81ef0e5e26b442182c30a020f2c30d8ac2802b00544d8804b00ee08544d981c100ee16fc46d802d002a012c4d98485031e1d244188cdf0b8e32c41d480b70b92261c0b080be831f01dc0ef8d15136201dc2df8b2f08e6070c5e38bcf17c6127c18c867712c237c401680f9182630fc1608c4b18021a440c78bb307ca32ac6a785c5168635a46628d151b8a336c4ad8d53032507062428a0f038218d42e48986842b2d2c2208be683bf17242e386f3130d064e68a8cdb0cd6347469c8747137a077c5788c29081619846948d32831f17241684077936201dc2208679084501de00a847d02be012c0e08a59136216fc597847303862f1c5e78be3093e0c6461f8c4b005a336c07c86770b8a2d0c1d88d4f15060b0460089611be2236c4d9801508fa057c025884f1826354c19e86ef042a19dc38385c90c4a1bf405b85c7055a01dc2b287c9083a16240c7819308461f940008741069601ec493883f152a14ac5194215976619cc33581af042a1d244188cdf19620ea405b80be842b345468e8d390e8e26f45d585b1198a34543bf89b303de336c49b8d291b4a26cc540847d02be34cc6a383ab0a9636b44e78363126223bc614857307a6154c4c585e48383236c33b825f136226bc507895d0e92337c4fe8c5b108221143f887f30fea17241f182f50f920f6c2cc8a7f11ae0c1444740bf850a2f742958938805b26c42e3802d08822922016c9b10b7e2cbc23981c3178e2f3c5f1849f063200b46f88d351a2a26bc2e38015009603e4424800b1826265c4278d531366121405f8dc513a613a446d879f176617141f28b431956207c29e8c1d1a06151427786910382331420282150b8e18d44c385c8842b2a3c10a8c3f117a09f4150892d0726160c11e851d0a460e1404284e506ee2f7211ec27d038611cc5e78be317660f946558c1d01f22d0c40f8d03198a33346f88cd1049e34b468e83c4842b070c5978473179e2f8c5d983e51956307407c881f1a0633146668d151ad234b468e82851a5208f20e0c843115106f627e82ab0a6102fe4d88d35135e02b44d981ef1362213c0af8015090a34d44d785c7017e115c22281c1126a06fc01b82ad166e27cc0de41c1950226cc1e989670aa60ef42f240bf9362005469a802d109e26cc1e58a81135e0f4c51685531b3a2bdc1de4015936226b42e380150882292200ac0f9136226b42df8b2f08e6070c5e38bcf17c6127c18c802d1be234d468a85c7104e3364424800b1826265c6a989b3042a36944d98015136226b42df8b2f08e6070c5e38bcf17c6127c18c802d1be234d468a85c7104e33644278c131aa6057c28d8a270a4e11dc0f78c3f0582312c4d28691088a02fc5d983e51956353c1f3833d16fa347469c8747137a2eac2d885c50ce6174457883ab0a9636b44e7836309c61ffc0df8037055a2cdc0e044e39a2a24dc4988d2911dd08566e289d3090e13a45d983e5195614f460e8545134a1a442e28b43103e340c1f38215187e09f40ad82a1100233146668b7d1a3a34a411e428f806a201a10acb2f08e62f3c5f1849f06320f94655853d1a2a304c60e88491686207c68183e719b2002c4cb8545134a1a4410a864f165e35a42e841c193e606f62e48674817f26cc4d88d35135e171c2df8677109e1c1c31285c9016e1bf43e48675055a178c09c8b65038206f40c78193127203c407b882d0fa100564d889ad0b7e00543e089b1109e02fc61f815b016a0a845d440bf83862f1c4d889ad0b7e2cbc2398bcf17c60a3c05f8bb307ca32ac6e280f9093e0c640168df11a6a34544138cd91826) (q (ReplayFast.packedGroup 6 0x20b41f8802d032e063405081b30b5600bc2a9402996860d4407c85bf165e066424f83191826212424c8015016e26bc0038d291366183c6d28dc51aa634546c9802919b633144ce816d003a102c07987d30d22061c4db89c51392140c28a84e3103a36f46348bab14fa34f462f8c4b0b0230fa0b6cb4306a203e44d885bf165e066424f83191826212424c89af002a26d44d983bb000e19dc00c8029198a267466d804b090a34a41a6834f0c1e36946e28d531a2a364c160891309461c3c2658c5f0d2207141ac82d51a7e072c4db89c50bda34f44348a7904d205b461f83b11a9d071600a89b3135e26d426f83bb0f2627d20c3cd3f06b629c2014c625003200543838677016e16bc01480f302e60c7c68d4029936612144d78187136900664da8007135e26b45398b2f0c4a02dc694834d069e26cc6a988e10b5e122468a8b4306a203e40cc849f0632304c4248499178e1c5429c853d0a8a166434880151366183c6d28dc5136a364c4d88cc504e6087c6a782b1187d001e4da89b3077618944d784df0e0e23842df88d109120854003813514de1edc0f882a5141a2054405819313d61a3405b86fd17e61e4c573803b0cbe2a5c10683a7074a071a003c625042a1c1c33b80b7000e00640788a9502e5006600387070c4a085433b80b7003203cc54a81728033189447088d1042a1c1c4da89b3091219dc00c89af09be001c1cc839b016e0eec16084f909fa2a540144199838607ba014c2c11226012c4d981730926278c02c85a701b60b94201802d038a0db2003c0150e0e26d431289b311c2122410a804b0cee00644d784df016e01b40148339077626c40038085135d001e1bf837905ae001c31289b311c2122417582b8800f06641d48173092603cc2ac85a705820e8448987251036001c41b82fc833320a437b883714e2001e31288e111a2137c1b683a10716157c6378a2904e209d40038187120e16d2036c04b135e0204078837f00da193c5c440298e0e19dc05b82150b7e18944d78029055e020448f80f106fe09840cc42af802a1c1c4da8625136623842448215009619dc05b88d1077626bc15783a902e6124c07985a70582244c0168186855f0b8c38389b50c4a26cc4708489042a012c33b8019016e0eec4d784df05d60abc1d4817301e60162157c8e10c4a0bac4da89b309120eec4d784df10520abc5eb82b885c71c1c4da86251366238424482150cee02dc1dd89af09be20a41718bd714e2012c4d982c10f260db4489812b0ffa10342d3832309250b8e04289ae857329c43c98d8706d90abe04289ae84bb29f402ec9c917563252014c7070cee02dc10a85bf136618944d789b509be2b1c0148081123e03c41bf825d033100a64d789b509be26cc1dd89b115ba2b1c31087070c4a23842448215009619dc00c80b711a200a41d48173092603cc2d380db00be024404a831300b20b9c2018311005e00b42354029802a26bc4da84df13660eec4d88add0e0e18944708489042a012c33b801919b634a405b8cc50b7e2cbc5a1835101f237146a98d150b92171c02e89b3135e26d426f8ac7016e238431288cf05c60dac1ca82af005202144d74029821600a2157c0b3136901763fe8a8b0b4e0bdc53c8661092607bc02e8793126e0c8c6c3419980da193437e405993661e4c196840d02560db402c841480530eec26f8cb5005203245c78199100500664d88843135e0e7410a862511c223442e487a70f3e26c42e387070cee02dc46789b3091216fc4da83bb135e137c1578327077a14642188913057213246c4859f0dfa1564156817317120e9c194805f012210446358019026214b41ab852905122b9a218c9af13661e9c4d888430e0e19dc05b862511c212241dd84df086114664d789b3136a137c3cf87070cee02dc47089b10b7e0abc3d388430c4a12241dd8add0863012c4d989af0dee1ff42d3866109261e4c194840d025618da193c9b110861c1c33b80b7009618944d983bb064e05cc24980f30b4e0b0448987fc842b16fc59789b3136a00543078da516860d4407c8dc51aa634544d78d93135a336441385af178e1c5428c849f08621594662899d134a1a442b98a6f1762170433c8b57042919e64dc89c51392140c28a84e3103a36f46348bab1a5229f22b9cd15135a209c66c801516860d444d885bf165e03e42d78bc70e2a146424f89b308621594662899d134a1a444d789b509be354c6e286790a72238431284890c1e36946c98d2904e7331468a89af0a7a17042be89c51392140c28a84e3103a36f46348bab14fa15cc69f8d4116ae34cc1c68d1d16fa33346a78c3f04e62dba33cc49f0aca26cc21889ad104e33644da83bb158e28345d88d290a8a166402e821f1a7e35045ab82ed10360bda339c82509c5061e1dd84df173e061a330c0f3007e01cc327c6b5055a1bf2157c08101e20abc637463786da0e3420a45e39b4617462c48c9486cb0d941b08c448b6f27342c4860f1b4516166cb85848b3333644d688271349146628c8be48b2724cc6dd454b8a96272a2c4c75b139516163ad8dae8b0734e46a6457d9a6e26ea2b9cd371a99126624c89968017002c4cb45658932264a2a3c00b132514c64c889928a5737bc4e845259bde25fa26ccdef09b1140e6f889d089d337c44bf44e39be2136224bcadb06d5122e39087508367) (ReplayFast.packedGroup 6 0x1d3411e40299a9e0cf41f38b7d1a3a1912003c0070b8900662e383ea800f001c00c89b10d061f2c0064019803229640188007005226bc04080f10e0e189405b89a30d1100c6003870706e6001c60d8019136626c44d78029009625cc02c806d0d060f8c58b8611012e014c0188553012222c204bc9b112e61a0c16084ad012222c2036c9b112e61a0c0ba816f0aa602444584059800e1c1c1b980071362006401489af1836005434183e3136600bc598804b08fa2c5c474806d0752210c074806901e601643c982e50c7a156406e84490b9d01b64d780191362001c34183e3136600a4017804b18362c5c4748707012e1894454806c812f00640148c1b1366012c58b88a9105220bc04b8019136626c400389af166200a42df868307c600bc19b807b06f20b5c19b807b0d061c1c0b3872302ee11944d8801512e611f41f188e101221124458893b11ae03ac28b8613060e027c5c740978c2200544d98007136226bc4b98683012222c45cf8994812b171c006846c812317242e383ea8053001c4d689b10b6620bc014801914b100a6312800908ca171c2e4868307d609645bb88f30a2d0066003862511c20ebc399887b0845001e2e280a100320a9403b8029000e025c04a40078052025400389b50122028423e89af003207d402582a51132228c20e80a909be00a42bf8339037e0db204bc9b5135e0d3400380a100320a94025847d1132229a04acb7b16b902460af80068093368c02e40198032028433b86250091006600c8007005202844da89af069e0d3426f89b5002a26c41e08a0316f6099416b81a0803319dc3838019055a0a8431286fc803300a4050804b000e11f44da80190a4e306c048809508b2001a04ac41d00b626c44be8457016e0cc40394091800e26d400c8527183600a44d8897d0142012c23e8015078226bc26f8091000e116400c409181520db416a8415071a054c0a2814f07ee041419a4019805219dc050804b000e11f44da89af09be1c1c33286b1031a00740798019135e05bc0bb80b702e62e241d3805f01220cdc451809705a60ef4286838103a2142200cc6770e0e238400c818700be02442358401012a029409e418d8142012c00a89af000e00a423e89b50782137c0c6815f000d06360c685c70af217220c6c9af11c2061c054836d05aa105419c8153088e0fda0c3cb7b177505b61a8849f0aa219dc1d840a180520282071c1c3176d02864d6857e80cb138c28a40298c4a00a2019cd2d1a3a0172017c30d159900a64d989b5000e0f044d7802f0bfa00a43288c1a8053001c4da89af005e07d4019834d066e26c42df89ad10860e744d984770782202c20d81350a02186c15280b700520b7401f81bf037100ce4da802f1366001c4d783c10bfa29bc34684df0b7e1c1c50680b708ee163c280813508e2202c30d86fd05d6146c29089b1135a210c20b841b026a11dc22c80330cce00a41cc8294806719741e6402f805e00cc33b804981e226bc0408707016e268c0b94033936226b442189af005e008c010801b158500be00389b3135e26d4024804b005e0d341a783370cee11dc38380b70b7e01941ae836105aa03ac2ac836d003205cc06789ef01c600cc0dc81310aa501960038015135e26d426f8049005e0d341a783c1034101264d889ad108626bc017839d000e16fc05b806506c20b54024855914b501964da8007056e005433b8707016e001c4da89af005e0d341a78337136611dc1e084df18361bf4156806508ae11142cd83ef007e281c050855280cb00544d9860f1b4a354c6c989af136a00bc6948d1519b226b441385bf165e0b644d2869116860d444d8800701f2019424f8319187e312c60d8bc70e2a14e46a783e70afa27144e486770e0e1bf43918465108620a441b834d069e0cdc23b83c1198a33345be8d1d1a66160c5d58c691b7a13a429b84e3104a0d4c6cb8b211a822c6c47987bb11f20bac3fb84d706a903be6a782b7187d036e694805d8afa34cc4e2858300b901960cc85bf165d00be33b8707016e00bc03280f100da05cc1d488a880cb00bc33b8707016e001c4d789b50b7e03bc03282d501b626cc00a83c11549036e2ac8a9502e501961cc8015016e26cc4da83c109be019423180db158903be00389af136a03bc16a80eb0efe0db2077c0b31369019602589b308ee0f046c4806509f2112436f84fa81d700544d983c1154900be4d889ad108622a401740db98a606541f7402f800e26bc2df802f05aa01242ac8085016e296a024c015136626d41e08aa5135d00be05989b4800f171430180068033189405b864f01dd001e00c82a5136a26cc2808135135e0eec31288e10b7e1224405861b0836001c05b80eb152a00a2003c9b51366006428081350776189447084890c36202c20d8559135e001c1a68793007e00bc0f988e8805f1a7c54a89b1135e26d400c85bf005e26cc1dd862511c212244058793007e106c28081350c36156434f83a7074a0bc2017c9b307761894470848910161e4c28081350c36106c2ac82a5135a210c2d7839d016e01244ee402980360e4a00cc0190e0e19dc05b89af0c4a00a404080f1134605ca014c62511c2234400c804b1366121400a87070cee02dc00389b5077626bc26f89b100520e6c1cc883b06ba2a5463e8173092603d407985a701b60b043c9859b1226))) (q (q (ReplayFast.packedGroup 6 0x544d8800909be017c2e3805d050a1b52036c9b1002a001c00489af136a137c017805f0b8e01742ac80b7009601b404089a300c501b64d88015000e00244d789b509be017c2e3805d050a1b52031cb7b016e25f407480ed055a169c4198a5105ae17fc13240499a3a012202ec98111c6125431786390e42017202fc00717662c945a180e1093e0c646098849093203e44d78015005e26c42df8b2f070a14f42a28d531b8a26d426f86770012070c68a8d9302c2056c0ae8159092a119461f82c30aa6238c46f88d91a9e333c02984ef0d5a1a4405b88e516f619ac4668d1d11fa2c6c4dc8d2f138a2eac02f855900c6006c040805103020fbc16b82d306d2099459185ff0bd2022415680af0d9a1b02031c36d006e227a02fcd93003a00843b18caf0bc501764c088e311aa1ebc243849705b627fa029c9af05aa097a017c02f001226c44d6875d108623fc5b0897d16f60af4180850e805326b401488e4805f00244d8802f0b920252017c02f00a626d2017c009136226b44728029935a171c47f88430c720f6c390863b0b2100262e289b3136200241ea83bb161d00262df80b7001226bc68d828518a100262df80b7135e00a44d8801513660024242805d08c61a0c552861300320ea4078804b005e01a44eb839b07320a641558093011230444928a65024e129c08a850a80bb16fc05b89af005226c4017839b073222a454a85c90b8e210442283eb161e26c401480150d0626bc3b68009009626cc2428b9f00ba1a0c4d8816102b6233c46c846500b1017602e80f1048201a44eb82990556169c049897316ee299435d840f128e29fc1d6882c80bb1b4431782cc80b3145c5bb402f801200a44d7802f136626bc00a84df173e200c1c9846708d200844d98009090a00544d780290d060b0448984f51332055c3ba82eb03b6012c28084fd00b227b42f583a5053220b2017c02f00a300843b8402f8d060b0448988b110f221ec2114009805226c400489730dca21e443d8422803300840118ac2801326cc02989b1135a210c014802f1a361efc004848711f21d542e485c700a100262df802f007e03cc0df8037136200a44d68843016e00544d784df073a26cc61d80cf00f616cc2e48019142600c45a387ff16ca0ab409c8009105e20dc50f80be80a30fac5e140319646060c0bf8050805f26c44d68a3f136626c400a8029005e121c4d68843016e26bc26f839d1006238c1e88ae90c720062017c9ad108626bc4d98b9f158626b44d98b9f09be0e84010812b02ae046c20d87751236103c1758913095e1ff435785a71212266c5918556805326cc00389af002a26d426f8029090a19dc02e815f08c60eac54080310036346c01b81bf0f020cfc1a1819f0aa620b401786b1062a23a41a5852100be29940318410806326cc4d78015136a00a433b805d154a118c0af8485173e00c405a82a103ee116c2f488a2806302dc6d280151366183c4da8007005219dc02e8d531b2626bc69489b1154a24dc68a84630b7e2cbc16c8bb3164a2d0c070849f01f20e142a88c3f189600c46008691136e27144e48cdb09be2cd40e18241198a03bc19e840519c629f404b8bab1a3a31a46998dbd164213a46cb851506a619ca018c9b3136a19dc02e89b1108600c202ec0290096001c4d78015136612144da8b9f09be16fc02e80b502b609f415081f71ade028401080f10bd21ad449c803506ae154c1ba405d800e2ecc5928b4301c2127c07c89af002a00a44d885bf165e0e142a88d531b8a26cc24289b5038634546c98c3f05b2312c03681bf198a132c348805d0052346c1a1833f135e16fc02589b5063e0c6c04f80b680bb34a402e8135032607d432b406d800e2ecc5928b4301c2127c07c8015005226c42df8b2f070a154461f8c4b05b2354c6e289b3136a070c68a8d93014a00a402589b5136602dc694806d054a140404582c0814b30043488d2900ba14040c981f3058223a412040a1932a295c1b6409f81e626cc61d80e905060a34155882d0a09017666d8b2501c2127c59783850aa2312c4d9860f1b4a353c19e895b19c6017468e8097870a353c609866b197235a4119823b178e29842ce871f094222d4048c6c11482106c44d406d800e2ecc5928b4301c2127c07c89af002a00a44d885bf165e0e142a88c3f18960b646a98dc5009626cc24289b509be183c6d28d151b26353c277833d0d221ab42be89c51392140c28a84e3103a36f46348bab14fa34fc6a08b57126e0e241c882c1166a055c3ba891309fa119c23486cd065226fc4f686bb0532039a02cc04b136612145cf84df05822cd41b6891309f2119c0ab89ed0d9a0bbc4eb4029805226cc4da8053800e057c23189ad1362210c0188037037e133a018c015135e2a945cf8ac280533714014800702b6005413e8d6f135e26cc69489b503ee0a844d889ad108633645d98b251686038424f856501f2183c6d28d151b26209c1b18d530b7e2cbc1c28cc50aa226744d28691136e27144e485030a2a138c40e8dbd18d22eac53e85c1176214f45378553073a021405d40299aa634540038bb3164a2d0c070849f0386136c65585510aca30fc62585450b321a446e280151366183c6d289af1b2626c401489b503ea07cc4d685bf108626cc5cf84df073a02dc127803101e600dc4ee4031973e137c401839311c6) (ReplayFast.packedGroup 6 0xbc019804b007725f42e386770202337c1ed83a91082211405b8b7b084612544668c170bfe237c2438a7f01ca02fa019c9b1000e26b447b80318202108a017c0071366219c01782a5026a1404018848503261edc40a8347011a2c8c02140319362001c14989ac805f2d0c1a8802f1766038424f8565000e00544d889b310ce183c6d281c301f2371441c8d93063219dc2e38cc5133a00c44d68cdb0096354c66f85bf0752172405b8b2f17360e1429e84cb18be00cc20580f31ada03a43428b29187e333467180970a6626e44e289c90a061454271881d1b7a31a45d58d2914f900ce662803119b62d0c1a8802f1766038424f831901f226c42df8b2f070a14f462f8565133a132c00385c70b922e6c05b8cdf0752354c4d68677002a26cc433860f1b4a070c6e288391b260b04694891309fa00cc1508b29187e33343778ce3136e025c4e2853304b900ce3c989ad090a012c4f480e90b4e03d407b86bb0d9a055c1b682e51b160cb44fa833b09a500c60038d35136100be00389b310ce00bc242803103261edc40a8135132a023432b4031802a1c1c017804b000e26c44d988670cee12143128029016e20c447082f519be0ea4420884513d203a42d380f301ea03dc1608793122613f435d8a7f08aa0eb43c884d305ae27d2017c9ad1362210c66f800680530ab415086fc801311942894007936200bc00383e3078212f2003c5c5005e26c4004805307920f1c47480310052090400489b100a60054003802f00620eec01489af00360f1c1e488e90b7e01440068cc507320e6c5978d5303862ecc5a180e107aa21cc5e38d451956012c0788bf1072e2c9424f856501f2368c6e28d151b26304c18c853d183a151440f8d03099633342028691006600bc00489af1362014c01883c7079223a40788081134500ce03486851a520aac161842f006500c60038bb3164a2d0c070849f0aca005401789b10012014c1e383c911d203e41dd8da307aa070c68a89af1b2600c40fa8b951646011456b8a9f178e22546a286ff1956154402485bf1aa634a46628b2f133a0f144f284cb0d2200ec00f8caf126e26dc4e289c91b8a0034281851509c620746de8c69175629f42028d3d121a317c6ba88ff19b500ee44a82a5132a00ec192885c809300a40044031802a001c0178d1517662c945a180e1093e0c6407c89b10012014c1dd85bf165e0e1429e85650a8a0f544398bc703860f144248c13103e340c27786911aa6368c6e28d93001a00c400f8025195e24dc69489b7138a2724281851509c620746de8c69175629f46628404806300244d880531826001c5d98b251686038424f831901f2005401783bb0b7e2cbc1c2853d1a2a15942a283d510e62f1c0e183c51092207c68184ef0d2200346a9897d0cee368c6e28d9300621bac520848d0de60b0c19e8d2d0d5a347406d40318b8e17240188007001200bc4d880530052012c4be83c7079223a41ea8439119a260402e848704d100c668a800717662c945a180e1093e0c6407c89b1002a00240178053077616fc59783850a7a15942a283d510e62f1c0e183c51092304c40f8d0309de1a4443e8d5312fa368c6e28d9302c2056c02f845315d6119424a82c311fa336c46f833d1a5a256c58d8d1d137234bc4e28bab18d22734281851509c620746de8db7091a224435c4029805226c2017c5c50092001c00a802f001226c401884631502018c152807680c701b4031805280db00bc003803102be00543eb8049011a2a0423e8463054a012c00489af1362309c36a836d025e0a0c1468d1b0696142c19f834305a6014c26f85530a4222cc648838080a726d434187ca8063001c4d780151b8a2ecc5928b4301c2127c2b280491a520a9407c8009038634546c989b10cee13cc3e581f303ea00c400f802500460b545cf8053195e24dc4fa8da3069a154c2158d530b7e2c8c4748035165e33141c28551133a00345bd8873178e0f144f284cb0d2226dc4e289c90a061454271881d1b7a31a45d58a7d080a2eb4486827d09fe09fc17f8938806301244d78009136219dc3e581f5002a13cc152802f0b7e02dc03b8b7b10e601b40b08b23006210e41698c530ae901b64ca82a5009621740db8b6313d20db418e8d1a8093171400480490616003202fc30b00190126003802f002a26d402484631502017c031c9af09be008c02987810aa5017e4da8015000e00bc02489af02be11f423189b10b7e00244be804b04d21f5c26f85590b92171c05b8b7b00ba006c028805f0102268a02fc0ed00c602241a6835d0341017600489b112fa19dc003836d132a000c01b8b3909161d643a780731b2a0dc2024c015135e26d426f800717662c945a180e1093e0c6407c8c131092126400481c31a2a364c4d88dc51aa616fc59783850a7a30742a2805f0b8e2dec02e8873178e207c68184ef0d22012400f8023173e32bc49b8da31a5226dc4e289c90a061454271881d1b7a31a45d58a7d198a1012024cd15000e2ecc5928b4301c2127c18c80f9135e005401789b10b7e2cbc1c2853d1826212424c8545183a070c0048b7b10e62f1c40f8d0309de1a444da84df00be171c02e80b71aa637140258d930ab201b4694807b00360e5c040805113460e6c1cc835d198a03a434289f5199a10141558299058629942178d2d009101ee4d789b5000e)) (q (ReplayFast.packedGroup 6 0x65e0cb89c5139206cc28a84e3038e31a45d58a7d1a7a34544188cb105c50bbe5d98215175a340c40f8bdb14be073c08f8b050d9a1b0409c864702c6299c4688013173e2acc291851d068a0e4a10ac59d0cee1c7c4d989b507760bac66284bf042a18bc31584f1084508566c989b3136a0eec30784df0c5e36946a981b1156e336c69a890907a234543b08d3d05460852175c827012226b2009cc53136a2e7c04284df023e081c6c883bb09da131400984fd006a0b8e403893901ba27b2048c233047622d42508a6101210b1632382c485c3014c5e289a90eae04ba16ecc13198a067c64f85f31ad10b0e421883110510af64da83cb0bf90ae65a1853b178a26a438a812f825e2bd446542b1936a13940f28ac6855f26bc48a88310e920bf2152c95d10621d242b5414f8fd6053c3f3429180a60a4429d429b96aa256415189bf08ce1d8a14ac21904262bca148cb2f0b722d0a146cd2f0fb6160a141c2e7069509de13c816904ed050611a823b04d2050213fcc9f04d2319a13acc9d0e6d01a60348d9284e712a42a3427181c612a20f7c1ef0951002627283d3001109ae49788530aee12d2134c23508162e2a133c1e517e9090653e80eb10720902132c18101d634cc2a74031975600c212fc8450e4d00c62a1803084bb26b4421856c835f29f46998bab164206ba12cc9c91756096201dc9c5175600ea12ccc690366071c106c4e30a2907ce1dd82e0836326ac0d08065138a34544e4883903e500c61068030833f1d0c50840319b2600c20c9c193185a067a01dcc690b1200ea018c5850b6e06cc0188514807706c40e3803a8063138c0e380310c1e368c55a424f8226170a0d7cc69156a36e44e68031035d01964d58c9f045203ac03242419a2a327a0dbc511081106be0db81af0a2908f66dc81da845334a40cf421f9866358c04442159b3e29f4032c9c517560192106cb9d139a06cc28a84e300d2071a0f9ca7d03662eac0f9851483ef2ffc02f406598d216240e881c700c907ce63481c709c5038e23980e300a507be29d8351140107b66df852483bf36fc27440319b7e00c20edcdbf104907466de84e8838f36f401841c59b3236a20dccccf09a906de6e28ca68367371428141b19b8a14aa0d7cdc512e906866b6857c833f141c2be41998d2215f20cbcd6d136d065628389b68327141c4dc418d870a15420c3ccab0aa1060e4288532830332e468f417189ee22242f0405f82e2017a077c67701dd006600d8018827b05c409e40a1803a0282009c013136905fe5bd826482ef2d64245409388c6024a0bac6630cdd05ce0f68cbc82e3054c29c4049809226a20b7c93d12c624ea0b6c9070e5503f65ff80fd162a2e0a0b3c8650bf61a1a0aec5bb0b7a2e420acc9b5127a258c4574157993a35a20a9c19900a5053e16b8cf68287228c0a141458c561f241f4414388c60ee457d413f90c21a8a09ec1c3109904d64da88b114d222b2097c385183904a64d989a912020a6a092c94b1af5046e2d086c91485041643287ae81df25f4300871f0d8501260ad804881db04041da809e81d733ec2c140e78dae2682072c03d176502ee58a80ba81bb119c1f783f5029a10b41b640a18042009405040cf8f26033c1b640db86d62d642fd86c0819f362c4fa40bb95520bda057c7c70869019e3af80ed00d6019c0fd40a987762862052c11f1655022e4ad808b1a79027e3908892812f0f0414b8c63029a118c08f84e103ca05a413c8124812b34f4434823508162e2c627409391c61f32046c62f11b223d4468405d97fe014c6038bc513522ecc1f2805c81172ffc11a840b04762e2c64e8228811330cc34984b881030dbc510407b92d624ea039c82d188d017e02e805f144a2bd4113406d910621fa034c60f1719018e16a817080bf214c02ecc13183a313c6b186a080a711cc36c4051988226d2024c1bf0542131a021cb4301f2089a01dc4d90a2900ce14883708063371440e402f9b7a209200ac8a31455004e26f80098aa62b1a003c5c5005e001c4d8800900a6005400989b10526001a009c9ad02be00f43eb81f300960a944188012802b00bc00a89b10012014c1e080070cee00c40af8463130200cc4d6847d0096040466f842317ce0ea44208845016e2dec2ff8bed182e048401d855902e61c2c37180be8077362c4818443117d00ce4d88293000d00c64d8897d007a280c4d682670286108c421875d18fa09ac21d886f0e76185c3ee87df06ce0dc2004c031002a00bc2318007136226cc4338ba11062337c2df83a9108a02dc52c84e1052e1dfc142811f113e1c4c0ef8bcb0aba32c41b78309118e237c0048a22806300bc00389b1007a26b44218c1e805f171401780310066090405b40338062012c4d88007007602dc0038015136226cc43381c30b8e19dc6a98031009600bc07880f91686371441c8d931a520a4c66d8cc519be16fc1d485c9165e1a140748b9b033230fc16c816d0762010c5948c4b176613bc5418ccd0dde338c4db8097138a06bc53d803280871c1c31280288067364c4d98da50c1e1742018c007135a0a4c4d8402f800e00bc4da858b0b1a21e4211402f93620054003802f006600c402582a5020234d466f83a90b92171c05b8b7b17ce108c5b685d519a610e4243813f036204a41b68d8b0b2a22fa018c9ad11ee00c2019c9b1000e) (ReplayFast.packedGroup 6 0x6b4080842316f619fc5f4822b0dfa1c7428986a4818b2a640924091878201344d789b30a02024423a82b30b8a279c05b83a916da0c140964091809a26bc69a89ac809b001c4d4862f0099018e3188422809b07d40268a810f0a001c4d485bf0b8a02dc2e385c9029200340d584df08c605bc290806307522db4048868d0baa0004453816b160e0ba408882d507260db41ae8bf304460c52048c00b040e02dc00389a90b8a2db426f86fd12a60a2c048800115a6108c09088710455024623184df03ea2a043c283ab114e05ac4f582e9022a044416a85cf034606741c9836d039203140484063809a2a040fa87850292001c4d485c70b9206ac26f80630cfe175400088a705d20b5c0bf40638016013410381490dfa0a2c00580071352081c4a981f50b8e17240d584df00c60e54091812110e208aa031c46309be07d454087850846006400088a702d60ba408a806282df33e4670839503a105260268a81049e26ca048c39906d20922026c00b000e26a40b789ad10861d74305825d040e16fc2e381ab0782118c0a48007135205bc12e89ad0b8e06ac23184df0782003405b85bf10861d7430587bf0df201342b78b9f154a024434f817d0d1a29bc5618173134600dc45d836103120fba0bec00b000e26a40b785bf135a210c12e85c703562e7c1e08aa5040e02dc37e828b02e505260a4867f10521dec0bf4149816e26b44d488430eba182c3dc825f0dfa1c74145870b0292314c4b289ad121e00640be88ab0bed05be23184df040e26cc280800b0b7e26b42e3816f0b9202dc1e58843000e26a41ce8b5b100629c438486fd0d1a1314537845708b20d940f9416f801617244d983cb135a210c00389a90d0614fc37e871d073a006438484df08c61e4c59a863112d609340b78984835718345af416f8bce05bc0d5896d0bb2205a120cca3048109664ad8a1b1a7909066628182847b2c0c0ca42278a4211ec5c9420d94fa2c6c4e18241198a2ada103c00713521c7a0fcc5c70b92108c3e4874111f507ce503855283e32e7405f41d185ae05fa0d8c1d1047a06c205fc9b31b4a183c05f41579826327c50882350476055a0d8c4e30a2906be05b85bf14b5067e662819e82f326bc2e38b9b0b91058e4e281ae807734f401d412f96ba2dea05fcab503a208f4106406d989e03e411340139aa626944ad819914fa004a017ccdf1046058a009c9c504b1002e0058683002617242e389af129a0fac5bb89b08017001c4d4802f0c5e26d400989af016a002c03680bf13660eec28085c519be17e437683a9186e1e4c0968a17090e1204237813911a2192434f80f701ea134c55940bf800e26a40178a9f16f501b600989af135a34d44d8400b805e001c4d489b5002626bc6898cc51aa62f1460988490cee1c7c2df800b165e014c1388795133a05e44d98da50776183c0d88bb307ca26c441c82c30b8a16741758cdb168601b44d280f91b2604bc6198c5f1a7a02fa0d8c9a90c5e23844688907036226c20bcc007005e26a454f8b7a805f26d463289b50782001c5e288491826002c4d4871f0cee004c4d788311a2633146a985bf1052242c5978b4300a609c438a80f90f2a04bc4ce8c33099605e44d98da50c1e26c469488390586167442282eb1b3e336c62f8d3d14fa2eac2a189c903622ecc0eb8d03156e327c6998b21173a074428a84e3005e36e455a8d9312ba0a9446d82ae83af26bc5e289a9103e2ac45e58348836316742e385c90e3e26bc41883b311c206c43a2873f0846036c17d8455149d06c6137834882f3004c4d788311052001c4d4871f0cee26c42ce85ef12fa1fd451187450e7e29dc07741638c3a238434a8a5d03622342099c79313fd04964d78ab10ab62554354406d935e20c450786a311b601b41258b90817f07044e289c90366145427181c718d22eac6948a7c80a3118c08f8bbd154d004e05f89b10026014443c887b084502fe009800d0026171405a8007135226cc13e84df077616fc05f8c65053a07d409f8b9f02f227d41698133006a24e4048855911c61edc0eb40bf8b92171c4d98013136216fc0568125173e001c4d4816d011a25cc38f827d016a314c1dd84df0d060fac3e6888716f2237c0488763128224e45618569006a210436280bf1486036c09c85a70002058c0fc8c5c83af13ac4d641b1890e04b201dc229193e00ea0bcc41b18a605cc1bb8792825b04b41a3403b81d600ea0b9cc531585024607980f11669004e00389a90122004c4398b7a802726d4293801303e219941a7834d02f2075a048c9b5002607c405a8007135226cc15e85010b7e18bc26f8a6f077607cc1a6834f04c205cc0998c53006a24ac0cb8b35012226620cbc9b3077618bc280838f14ce0f844d64091825a238c3a689ac8027001c4d48013015a21cc5bd40138b8a26cc0568d29136a0eec26f827d198a001c5e288491826002c4d885bf165e09c40298795133a26a4317871f0cee02d45a180f918a60ae461984cb05de33140038bc51092304c00589b10b7e2cbc13880530f2a267407c82b91866132c13e80b518a61c544d980ad1a5226d41dd860f09be26a43178da50e3e19dc2ce8d530cd223842d787ed0b92171c4d68cdb130e317c6c98b9f012206c455b82ed010a047c10386cd1b221b0406d813905be058c00985230a3a065c14d82510545)))) (q (q (q (ReplayFast.packedGroup 6 0x794502408f801626cc0e189a904f226bc0e78bdb17b207540a480b3029226bc042800b1366070c4d48279039e2f6c5ec81d501aa0794272813f018a01cc1cc808e81ab20840a440b3936a0ac40f284e50a4e14740598399105a03542cf40b3935e1394042808f81660df40a5808f039504d63468111026905264d78085001626cc0e189a904f22ac452f8a6d18da047c4c184f30d1a07940fd89b5020e1b6c4588117148621ec43c817b0b4a0dac0388145870e03ba0a0c14b016504b64da868d0f9e0442036cbff00d904962d989b0824700e4549411d8d162b7a019c74911b626c451a87910ac22b2401987ea823726cc1dd800b0f261034172825b06da0474568406d993e05040cf405d97fe0174123806c820717d436b86be81b320340738d3b0ac1030e4d78a790dfe204415a87eb09ee0cca05dc92f017503064d787eb0eee1c041ef814e81570acc0e940298e6a0faa013c02713521c7c34581110c5e02ac0058013005102ae055887910f6108a055c285010a044434584f3165a196c05388b1001a0302053c0ab014e07ea014c5c90e6a1bf41f586ab116d009e00380270052121c24289b310da0a1446688d51496238c0b087b0818313042578a168173108c0008cb5116100a60038027010a1a2c0888285023200a405c871f0c5e172439a83eb0dd2233432d8bdf0cb2267c35f40b982221a2c0038027010a0a1408c802903762d940b085c70b920fac37488cf0866196c08b8ab28053001c05584f303f5009e23e804b0d160444042812309ca00ac15b80b7018216fc00689b302560f2c0de80d905160a241408619004e12bc05c8028804f26cc1e5812b09ca11f41d181270186040c212842110560b6c3b38aed13ba009c65a40d98cb6045450b40c189ca021423e82850232057c08a8bdf03f6046c06040b9817203643b3402996ca187c31380288247044434585c70b920fac458411b804a008400e82850232057c0fd8257100a155a08ac49b095e2cb2076c0b901d904464b989b0820f25cc4d840fb95520f3a077c00b140a0b4c54d40c993be22a406440c1818202ac081843f087a103a076c0d903f5034e07b839901a5031628f83ec81772ffc61980bb011102a624c856510922ffc2284091807a2f12040c46305e501b65d9806c80ef239c446405989c23212026c6351ade26a2017c0c3057d0066631814d052d004e4d8800b000e26a4009871f0cee167400c860112fa3444360811b13521c7c33b862f15121d4c37e85c901de1a5c39081770e7223ea00cc00b000e26a40098c1b17662c9438f86771092304c5e28c3f005e001c4d4862f003100be046862f0b8a16fc39a818f02da25ec37e85c908ca2d0c59784a9077e1c2c07c818d0572312c62784ef009a26cc31789870cee02442df80b7011a314c5cf802f07d62ddc44389410ec615a4561402f9a52085200ccda51366354c009800b000e26a42ce8c1b17662c9438f86771092304c5e28c3f0b7e1bf4597870300a609c41df83191896171439a816d0b922d0c07c82e1189e13bc03b800b000e26a42df8677016e25ec4d983cb18a600645cf8aa508c60e4c01780811a2900be6d289b30032183c6c98d530026002c00389a90b3a306c1e58aa505462ecc5928c3f0b7e2cbc02983bf178a09c418c8c4b1092171407c8c1316860b8462784ef0e3e19dc01780b712f6331425f82eb1a7a07044e289c918a62e7c1c9816d0dfa1c2c38181731096210466d8d29156e083416e8bab1a6631a459080bf18222fa402c4077935e344c0bc8831107234d40eb804d19b6183c6338be912b634a40cf87c9038229f46998d93138a2eac59089c903e1006600580130cee001c4d48c1b12f6171438f80b70b7e314c5d98b25187e2cbc02983bf178a09c418c8c4b109203e46098b4305c2313c27785c902da1cd437e870b0e0626cc1e58da51aa616745ad87c9089e18ac0a28cdb16d22fa40fc8a831636006403b8d691946090411482eb015206046948d3304ca2c842d88b9d0a9606c40e2893111de345466f84bb0ff21fec3658a4281533314614407797b62ac4162401991820064083404d8e161c7c4d7851314461cfc06d86990d361f9a017c00b000e26a400989ad0e3e19dc317890908ca1bf438585c90b8e26b4421859d0cee1554395811b0b421b244b48c250bb2215a009c9b1001602a40268831035a001c5e289a90b8a2d0c0f7853b01f230fc41c81151b2603ec6898111024616fc1498cdf165e02dc2e385c919b62114420871505b203b406289b31b4a1edc0c385010c1e312c009800b000e26a4088862f00ee19dc4bd821b041e047c2708c92802700bc37f8bb3062e34a400941238152002c0268831035a001c4d4808d19be171c2e48841024904460548d35135903ee00389a9009a03ec4398b7a81f7048c4d6811509be001c4d4804d012202a42e289b30f6e16fc66f80b707522db45cf8111072601dc07d839b07320dbc1548a6513e90496317868307d61c742eb8b48824734d40544115809a001c4d4862f0d4613c443284228153001c4d4804d015221cc5bd40a98b7e26cc4d78115173e02dc0544115800e26a4026862f0d4613c443284228223137c4d987b7032e2b12054c285023e021462982d081230f54054404d9362001c4d4862f009a26bc41882070016001c4d4809104be) (ReplayFast.packedGroup 6 0x4c13d81e51556109c0438a05023e0eec270801f083231244fa87cd05ae257a001c02b000603cc0208107186e039c07485a7055a04442ef8a430bea24a417c404993520124150804b090a056c05080ce8057004c133883103ca0db462480c107420cbc54e8560804f001461f401580ae009c003802b001a26cc1e583d300b20052039c14106f9018e54088e9069632d4226405780f6021402b883b035e015c41d8027000e26c42e385c907d62de43f08073131e13941be814b001a26cc1e580630ab20a24095841b022a049a03dc9ad1362210c60f89ae80e7009c27285bf016e015c41d800d136611dc1e584c3095a01cc03d85590c3604c4153855280f7015c41d81ae80e726cc003812b005e049a031c00d1366015c01384e5169e03dc07a8477079600ac031821109fa0aac0398d9b03d6037c03d89b308ee04ac203812702120d0203dcbd70ab1018e4d8800d1366015c2e38027000e139407980f1169e20ec23b83cb1056018c03d81ff06fa052c2ac812b024e0a1408a407b88ba1f62031c9b3105603dc07a84e513da20b420784110256156409d838280af26b463e89b0804f02ac34580271352002c31781e50e3e0b1c0528a05135d009e02b80ab0d1626a438f80630dfa0a2c4d88027002617242e3800f00b2223403b8001135e036c164802880af003401389a900c61a2c02b89af0e3e28f44d984e10dfa0a2c05b88e100f603cc078871280f702141e08939019a00e43c482d7052d015e4d480630d161c7c4d885c90dfa1c14014c111005224ec5f480bc801f13841e0800f00ad018e31789a880af05940284027815626a408b871f0d1604440158013050a04741e5800d084e009c34585c9022204b408b80ab024a018c4d84027935a11d409a83ab014613940138057061e0c344518af70aa613444d884fd0b7e1794474899b02062c742d3836d0b46290c172813904a606da02bc9ad0d161c7c2e48135004e004c27280a308ea109c14281110c5e015c46d8735016e01ec3a58a810aa60ce42ac836d019a24e42f28cb105ae091209ac093135d04b64d78779050e01ea092c01309ca1a2c4d4871f084e0a1408886290bf6047c35f843303f602dc261874b04b62f5c092411d9366003208bc0ad135e029463f89b2820703dc69840ab815626cc0064051850a0142055c013022602ac5408103026e01641ab410380560caa055c9b1135a004c0ee8d35140a26ba052c9b1022e1384005883113b202d413d82b71352079469a86ed1052003437889ad075202ac08880a51556080c0568003010e2dcc0818a2e81572db405541178b92171c6aa407b929201ea083c0f302a903be5d389b4818b222c4408bee8167190c3c44099922611844d8897d175e153200dc01b0042008c0ec40939292044408e408f968603e40a9400593620014418808e800b024c00289b5011e070c4d48ab115321584059811f0132002c13c8bdb17b219b433880c512ee10dc3f486fb010e0b5c42a829f0e8a1cfc1b88c9d01ce165c1da80ef115e258c66f88cf11be15a2077c9b308322f6c5ec83d507e6238c57785ad090e191c32589ad143a177a062c1c3135200144da808f17b62f643368671017b251449f856919bd024e00289b5038626a4059811f001609e45588a6d010a281432984f30d1a04b40f3843703f626cc49186db148616941f58387017a03bc04940b3800a26d404c81c3027e26a2002c099011e070c4d4866904f22f6c5ec86711562297c05989ad106203145dc874911b600e43c8815d000a023c4188099018a1d240e189a90d4621944318bb917b62f64336867115322ac448389b10ac2337c4208ae5020d0016533863309ce337c05e8567100e0c0c24781cb039a00143ea410794121fba062c1070132070c4d4800b03ca2ac4502811f1532023c418811705ae031208bc90109c218bc556410793660eec27081c3135229b4005827903ca2aac03f879313ea0b5c5588a051532023c41880c481ab35dc55940c584f2079455580870fd615844d840b3811e0b0c4d84099811e02644d682c3136102660e189a90cd205a4005808f04f2031404c868d03ca07840f1812d07aa02cc45684f7023e014403f875f03f601ac06a81e510da26d206ac9b3028609b413189d917110266005808f038626a43348a990132025c06a88db0e9220c40568cd481ab02640e189a90cd2002c04b808f17b62f643368671106225444ab88290ad226c204cc1c3135219a40b4800b04f2026404780c51319026608f85dd01aa13dc3c38b3d0131035606286f1115903160478111136a070c4d486690016025c062852712262a645588a8107b224542b089b0818b26d429381e5122613dc26683cb13661a3a04cc3c300a1023e0478099135d02ce0f2813513690266042800b04f226c4636868d03ca1f2a047c9b1135e021400589b3038626a413c808f0166031404c835f06ba02d404988208133070c4d489af01660314042800b136609e45588a5f14da0354636811f130613cc34681fb020e1b6c08b88b11486266443d88790b4a02741b581451621024e52f8a6d17b2288408f8093032207ec1ea899910f621e404c8cf3127103564d780b3038626a40628135010a002c13c8bdb17b219b4338886102b2041c4e381fd1286062c05a85690191031600581e5140902ce00589af136a)) (q (ReplayFast.packedGroup 6 0x210c0018553006a02dc0644003817226bc00984e5003e1a0460985bf165e11cc0548bff08a200244d68843140a079461f811f1b26209c66c80851aa6331430489a50046238c4708017175a2e2c55b8b871762317c0018a7511ee1df40bf4023904e02e400989af140a079461f84e50d02304c2df8b2f08e602a430489a517fe11442e38d5309d62f1c01180e3156e22845d88c5f0006125447f859107b5000e68a89b31b4a183c001401f801226b446d8105003d008e0f28c3f002617142df8b43165e03e438a812a803f26c453184228013008c04d8047136216fc05c8013135e02dc00f88db0b8e17240828b5f1722108c4d989a9000232d4004401f935e028c2a984e5050a021402c811f172a035400f81fa8167028c02c8a90808f026c0598046814f238c44f4047845a08c401a8387017226bc00984e5050a02145ff80b70b7e17141cf80d1165e2d0c66280f10ab211cc07c804702a61bfc22888a10aca2674053862f0c4a1bcc4d48bc716162ecc61f81c307fa312c0dc87430996036c4d88ac50e8219d454a80f681b7354c68a89b31b4632bc4d880030882364a053c085050a16fc05b80d10ab203c427284f1014d02ce01a8387013602e44d784e5050a02145f380b70b7e171c068898701e21564053cac5023e0b5455689b314d6180c48084390851026e01180b9135e034c04d8387006a004c14284e5010a029c07681190cb6230c12b8b2d03d6077406f80b3090e00840d2819b11c62d3424a877513660b9c4d88b2313521cd4066409b935e02e40698013010a13941428b2d03d60464053865b01da028c1ab809b0c5e18d41ed89a9036a0ab406d80b900260a144d784e5010a029c07681190cb6230c12b8b2d03ba1a344f885a51361036e4d9848501b5026e27280b3090e036c4808495169626a447186030135036e4d982e70811033638f80da8043004c2728085050a196c076811901be029c46182510042180c3f685bf13660f5423f80cd07320e6c41680dd10ca108a069c013010a13941428b2d0232196c07680a3000232d401a80df09e213b447480d3025a0a1405380ed0232196c461825504a2238c2338b4d092a26fc06684fd136504b60cd83dd0b9d037e31a86250349008e05c89af0026139414280850b92037c000812d01da2cb408c80ef196a18d43128022825b172406f8001017204b425984b7196a26c401a8001017226bc00984e5050a021405185bf11d2011c23f892b01a22a54425836d01ee0b5c3a089c106f504b605c89af0026281207bc0010026028c474822d04620a140bf89b3173e236c4e98bdd090e1272077cb2d0966129406640df816e02e44d7801309ca0a1404280a30b7e2f9c2e3898700b2281408f84b3094a12dc0fd80cd01aa007e00f837a81ab0a1416982d506ae0a3c1b640cd8cb6029c5598495142d01a64d780a30aa601a41ab407b9792030202fc07b00be108a05cc9af0172171c2e480ef01e902ce06a88d081630774442407d91c202ca03acb6b190501a60f58075016201f427280730ac501960e280df00ca01a42c981da80cb03dc06681ec8077244c28086bc800700ec0018064813303d4001809880df001c03740298c4a00a2095c13d0221049e1548226824b03d4372406d80da188a005c00b1241025e0058096823b002c2e941178016306a05dcbff0175045645083b70c0904465e289a90eae07da060c9c90182071c07bc0f70a29041e5e389a9000e0b2a081cbc71352001c5ff84aa81ef136400184e281eb04444da40bf800602fa06fc0030361002600180088063000c01840cd8006077a060c003036502f6001848281732b2c4da40b580060c52055c003158d029600188ec8143000c266409380061cc203dc879136901b643b89b480bf21ec4da400d801a26c202bc4f302f501364d981bb037e26c41618cdf135a0ea4242804b019e138451b40498ae227d4084813b16461b52020c9b11a5224dc0d08162805318bc026401f96d627d200acbff00be2adc609815700da2eca006cd291072326a001c01300b2004c00a8003135e0214270801f0d1a130426184af03d2044405b85c7001a17242df83eb13660a1408f8c5303f624ec014803501720d5c3d782d311b601c43cc4029850a314c08f89b3010a201c0648793156605c43e68bdd11aa26a43cb82c11359008e01a81a4803f004c0018a05135d000e00189b0803b00dc44f4003812600a400189a9003a008c012801f001a26cc1dd84e1090a012c66f82c30752033a014c2931359000e00689b3003a106400185c7002a17241f5868b077618bc50989ad05ca01044fc840902721c7c37e86c1059200a2020c48711990076001801313b200542e385c907d61a2c05b84e1003a010450989ad0092077466f828507522db40ec404987d618bc088871f0dfa337c01482c90d7a036c3fd8bc08083007400989d9002a171c2e483eb016e13844d48cdf05861fb414283a9135a012c020401d8b8e00542e483eb001a26cc1dd84e1003a008420d82c3156626b43e688cf0f5a18d41664041823e019c1b686d5006e18d421c89d48007003400189b28057074c6094003877626c416189ad19be0ea4009827b03ca138408f8aab04ce109c02488310026079450289b104f62aac0438237084e23ac08f83bb058626b466f83a913b202d42708003002a) (ReplayFast.packedGroup 6 0x1dc68983c1198a2eb4202802517560774609868d111a0a5c4d885c501f2364c2b28609099620e46948d9f138a0b0c66d80110002043c631811f09c21c7c2e48735101e03343168b2f18c2253c016802300a200342c284590b6e02fc049809916f60ffc094400b805200840528051006e112c0cd805b168900160028d13001633144d789b11a6a336c55b8d53000e26b401e89a91b2616fc597847300262ffc228856500a622844ce8669178a00ec4978089099620e400e89c5080a00945d5802f001a327c20583c1050a138408f80310032318c5a180f90162008400a81e5187d00be6c98585025e00ba01dc0310e29002e00589b10063211c0028cdf135d002e00289af10620a1400984e1168603e400383c1006226b401e89a90076079429380a11362244c632800b04ee2f2c55588e1055a09bc04386f101b21faa01dc005135e00f40098c3f022216fc5974031800a26bc69a89b0800b00c400289ad1a6a26c2002c031000e00f44d489b1025e0012018c013140a16fc05b8003002607a40f583c1010a0a142708c63052e2c7432d80d4805f16dc05f4025804a26c2016cbff02ea04ac55b827f033d001608b89b3000a0eec69a89ad150202cc14b402b89ca310a014c07f1a15009e0fd8a0b0409001e0138007000a26ca013c05f0249006e0ee801a800f000c00381011361001e2e38006804b20e4683401d880a0702003c007084601b44d84007804e040c4d4800717fe0f6c24a88e108be228408388db198a26740538035023e0a140e180251b4600745d988e3178e000c270805919d62e540598ab31a2605340108b8b016207945d68bb1182630fc27784bf04b2354c2e28b4301f235146548c670e86067c0c9828d006216fc2588bbe803b238c470801c804f2dec4394021805e35ca00fc4e50865005e0cc8c2d038100265e289a907fa03ec6334005808e001446d85bf0b8e17243e48b910fda00fc4d44005936200240128005002e33140228cdb18be180c6d28d930006011c0098bff1aa6183c02085bf0b8a279c5978b431082211423980f908a2054c29888a1133a132c00f80b7090a13841dd827b03ca1bc43768685187201bc07985a7058200ec4898abd0235007e61f812b0e2a2f1c046801f03ba035c609871114a635c200fc285000626c441c8d2909c22ffc5028d131b3e27140608c69175629f404a8d3d14a608d4205802a800b180c4708003008e004c2708bff077601042df85c50c4a23445978b43016e11cc07c845102a622845d88c4b187e001413d86f10d0a30e403780bb01e6169c38a82c1178e244c280802c802f00240228cdb008e13841dd860f023e004c1428cc518be2adc4d880250c0636944708d93000620c441c8d2917fe354c02085bf0b8a18945978b43016e11cc07c804b08a2054c0338531114200a44ce84cb047a27140608c69175629f429a89ab1a26102c37f8085004203bc06940099b26000c4188cc5136220e4694801317fe354c30789a9178a0a4413984ab11422674161890b19b62d0c07c85bf0c5e171c2e48b2f013e1d5c6d2801f0cd202ec2658c5f0012004c5ff89a90cd224bc5e284ab114202ec00189b1107234a42708d5310b609ec0f2811f140a2cf46898d9f138a03046348bab14fa022c69e8c1304161bfa004cab7002e08f44e280c118d22eac53e85351356344c11a840b010a1384142811f023a07ec61f8008803f03e45a18bc50eae26a40098bff1766010c024801f00ba009c030404997fe087a00fcab700260a145d98003136220e46948bff1aa6132c62f8017047a27140608c69175629f44d5801f046a08ec1348c1304e9011e00189ad058626c2022c003058626c200bc4cb097e2adc0c18195002d01061d48cde807f0f4c012800700b2236c01f815f0102177444688a30246181c4d7403f804a000c3a488db10621e441378105152620a43cd85c70b92274c02a8b9109ce225c18383210ace14bc33d4029806e04cc6584025804a017c0924025800e0a1408f84e107a6009403f875f03f6027403582850b7e012441f88310b96031c5e889ae804b001c1e9805909c20eec14280470046000c41888290b8e0ea4012800700b213841dd8023000620c441483a9016e242c2df8047050a047c5bd8041016e13841dd8047050a00746b78037005203cc01f8d1b08ce11a424480cb01d206141558299035220b407f840e80831e4c4fa82d717ba32c43c48041034a037c59188d102161e5c110402591aa233c3e68ae90c6a00a45f38aa3059a00043d0802506ae0114067404d935e01dc0014049921620a405b8146808306ec142890b16f601240dd81bf0072047c05b82850b9a201c4d98057135e06fc01c80b7000e0a142e6880713661e4c4ca81bb113e118c4c488e3023e171c489824b009a13dc0b8899913ea09bc689813b008230fc37986f10dda233c24483eb081a19544da813903ca276c1014041800e33145ff81c30b9a2cbc5d9847918c209ac23984511142312c20284bf037e26cc01c80b7050a201c0dd86ff0c1e36946c983b70996227c23180411a6a26c2020ccdb156e327c6a98040808f238c559801d0f25008e0af8050803f077429a89ab1a2608d42058082802f271403d400997fe2e2c36e857a800726bc0018285006e02143864003936200244d680b900260a144d780850146))) (q (q (ReplayFast.packedGroup 5 0x2a042a984e500c632d42d380b512261522007c9b1001226bc00585bf0b8e003442589ac801b004c4d780a3010a139414289b108fe1dcc01a855300d201cc000825b0b920332005c013014602142728285000e07743e18217043202d41a6855300c623a401a89ad10860322004c009000e26c469a89ad1502004c0518553010a20c41428005001626cc2df800d03d62bdc141881906de11fc01c87c4801b26c4004800b136616fc0078013000e34d44d68a8101460a14002800111d2314c46d800d0b0d003e0098009003e048400281670845002e5da8004801300140048bb51365002600389b10b8a34d44d685c9016e11d41e58013150200143a4828500120774093850102260044005807916a2228c1ab828309ee2d1400080a108462d6428d823f002a0fec10e400b8026001c0898501136234d44d685c5024e07742e385c90b7e02dc23a83cb050a001458e804f06da0b94317800b041e085c109829517121804209844110b22d7c0a8841f16b2176c5a285f10c7d002e2808007024e004c0ee83cb1362001401382010242137400a844110b22d7c5ac8bee801326c469a89ad000e344c54080050e9220c400982851826002c00482330476047c00b85c70b9226c400280130d1a32d431780010846033406280e7001d005e01480c2802b11d45798411044a08bc4158b8880230014009807f0486006c3b784f710262452007cb09004d002e0098bff0b7e2cbc2e280f91686001c69a89ad001e05d40058a53016e344c66d8831198a00140168c3f0dce004400287491062004c14281e50186236c03f80f10f65004664f88db156e28c44148587021a340c4228841015e1b4a007c0f91686150438a8091176500362a98007135a11d41e58013000232d42f280bd0056115c3c14009800e00140048c3f02d2236c09180811362001c4188829000a236c549871f0c820fe40b385c70de202b402a87f90ff60aec01940099aa626c469a8cdb198a004c5ff85bf165e11cc22885c5011e22846258c5f1a7a03ac5d58115002e150c2e385c9002226cc6d289ad1072304c0028d29001a2e744e68065126218bc0b68cdf0f9223bc4208be9185200242e280f9168616fc59780050e9220c4609800700262ffc01e807d0cde1dac6b34009802603e45a18b2f17fe2ecc01f8491001e08e40044011976a0012007cb2f16862f141fe80fd0c29002e29d80e501c100160028b430b8900160098005000e0f0414b8059050a003c44681090216043c026846318c6006408f84e113620b0c00580410411002e4d4800b1aa6004c0028059050a001c007804d012e30fc5ff8bb3164a114407088a11896) (ReplayFast.packedGroup 3 0x26bc502800308c600044d482850eca021427081fb014601640af83c1135a11f428588a3096e0ce45708557016601c2003c00113520014003800902be020441880390f89002600089a9000e00f44d68d351361000600489af0026028c1428007000a002c3e181eb0b92003400489af00260214142800b004e048400281670002108a006c34b135a171c452400b8e6a00244d780130146001c00789b11502154c0058285016e16fc2e48c53001a00444d780130146001c540855309ca0a140028001088232d42f289b3109600ac23a80ab06da115c19c4011819a0dac5ac825b0bf600441eb830d059d004600980a3000e)) (q (ReplayFast.packedGroup 2 0x17a003c00101e9001600088b0800716a4000c005006a001c00989af09c200041a68553196a2afa000c0070006118c009811f078226bc270800113520214142876501660e0403a81fa800b001c00180011352057c0408009023e26bc2318285034e1d940028b850b7e26cc4b380b7100d0026009811f000e) (ReplayFast.packedGroup 0 0xc00380050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080424000880000008000000000000200440100000202000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080424000880000008000000000000200440100000202000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080424000880000008000000000000200440100000202000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 45, 53, 76, 86, 90, 101, 155, 183, 187, 202, 205, 210, 219, 235, 250] 0x4000800080424000880000008000000000000200440100000202000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
    exact (j3.mp hpred)
